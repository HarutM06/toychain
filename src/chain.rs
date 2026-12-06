// Transactions, blocks, validation, mining. No scripts, no fees, fixed difficulty.
use crate::crypto::*;
use std::collections::{HashMap, HashSet};

pub type H = [u8; 32];
pub type Pk = [u8; 64]; // public key == address
pub type Set = HashMap<(H, u32), (Pk, u64)>; // unspent outputs: (txid, index) -> (owner, amount)
pub const REWARD: u64 = 50;
const DIFF: u32 = 20; // required leading zero bits of the block hash

pub struct R<'a>(pub &'a [u8]); // byte reader
impl R<'_> {
    pub fn take<const L: usize>(&mut self) -> Option<[u8; L]> {
        let (a, b) = self.0.split_at_checked(L)?;
        self.0 = b;
        a.try_into().ok()
    }
    fn u32(&mut self) -> Option<u32> { Some(u32::from_be_bytes(self.take()?)) }
    fn u64(&mut self) -> Option<u64> { Some(u64::from_be_bytes(self.take()?)) }
}
pub fn parse<T>(h: &str, f: fn(&mut R) -> Option<T>) -> Option<T> { f(&mut R(&unhex(h)?)) }

/// Inputs spend earlier outputs (txid, index, signature); outputs pay an address an amount.
#[derive(Clone)]
pub struct Tx { pub ins: Vec<(H, u32, [u8; 64])>, pub outs: Vec<(Pk, u64)> }
impl Tx {
    pub fn enc(&self, sigs: bool) -> Vec<u8> {
        let mut v = (self.ins.len() as u32).to_be_bytes().to_vec();
        for i in &self.ins { v.extend(i.0); v.extend(i.1.to_be_bytes()); if sigs { v.extend(i.2) } }
        v.extend((self.outs.len() as u32).to_be_bytes());
        for o in &self.outs { v.extend(o.0); v.extend(o.1.to_be_bytes()) }
        v
    }
    pub fn dec(r: &mut R) -> Option<Tx> {
        let (mut ins, mut outs) = (vec![], vec![]);
        for _ in 0..r.u32()? { ins.push((r.take()?, r.u32()?, r.take()?)) }
        for _ in 0..r.u32()? { outs.push((r.take()?, r.u64()?)) }
        Some(Tx { ins, outs })
    }
    pub fn id(&self) -> H { sha(&self.enc(true)) }
    fn sighash(&self) -> H { sha(&self.enc(false)) } // what the signatures cover
}

#[derive(Clone)]
pub struct Block { pub prev: H, pub root: H, pub nonce: u64, pub txs: Vec<Tx> }
impl Block {
    fn hdr(&self) -> Vec<u8> { [&self.prev[..], &self.root[..], &self.nonce.to_be_bytes()].concat() }
    pub fn hash(&self) -> H { sha(&self.hdr()) }
    fn pow(&self) -> bool { u128::from_be_bytes(self.hash()[..16].try_into().unwrap()).leading_zeros() >= DIFF }
    pub fn enc(&self) -> Vec<u8> {
        let mut v = self.hdr();
        v.extend((self.txs.len() as u32).to_be_bytes());
        for t in &self.txs { v.extend(t.enc(true)) }
        v
    }
    pub fn dec(r: &mut R) -> Option<Block> {
        let (prev, root, nonce) = (r.take()?, r.take()?, r.u64()?);
        let mut txs = vec![];
        for _ in 0..r.u32()? { txs.push(Tx::dec(r)?) }
        Some(Block { prev, root, nonce, txs })
    }
}
fn root(t: &[Tx]) -> H { sha(&t.iter().flat_map(|x| x.id()).collect::<Vec<u8>>()) }
fn genesis() -> Block { Block { prev: [0; 32], root: root(&[]), nonce: 0, txs: vec![] } }
pub fn enc_chain(c: &[Block]) -> Vec<u8> {
    let mut v = (c.len() as u32).to_be_bytes().to_vec();
    for b in c { v.extend(b.enc()) }
    v
}
pub fn dec_chain(r: &mut R) -> Option<Vec<Block>> {
    let mut c = vec![];
    for _ in 0..r.u32()? { c.push(Block::dec(r)?) }
    Some(c)
}

/// A normal tx is valid if every input exists, is unspent, is signed by its owner,
/// and the inputs add up exactly to the outputs.
fn check(u: &Set, t: &Tx) -> bool {
    let (h, mut seen, mut sum) = (t.sighash(), HashSet::new(), 0u64);
    for i in &t.ins {
        let Some(o) = u.get(&(i.0, i.1)) else { return false };
        if !seen.insert((i.0, i.1)) || !verify(&o.0, &h, &i.2) { return false }
        let Some(s) = sum.checked_add(o.1) else { return false };
        sum = s;
    }
    !t.ins.is_empty() && !t.outs.is_empty() && Some(sum) == t.outs.iter().try_fold(0u64, |a, o| a.checked_add(o.1))
}
fn apply(u: &mut Set, t: &Tx) {
    for i in &t.ins { u.remove(&(i.0, i.1)); }
    for (n, o) in t.outs.iter().enumerate() { u.insert((t.id(), n as u32), *o); }
}
/// Validate block `b` at height `h` on top of `prev`; on success apply it to `u`.
fn connect(u: &mut Set, b: &Block, prev: &H, h: u32) -> bool {
    if b.prev != *prev || !b.pow() || b.root != root(&b.txs) { return false }
    let Some((cb, rest)) = b.txs.split_first() else { return false };
    // coinbase: one fake input (zero txid, index = height keeps ids unique), one reward output
    if !(cb.ins.len() == 1 && cb.ins[0].0 == [0; 32] && cb.ins[0].1 == h && cb.outs.len() == 1 && cb.outs[0].1 == REWARD) { return false }
    let mut t = u.clone();
    for x in rest { if !check(&t, x) { return false } apply(&mut t, x) }
    apply(&mut t, cb);
    *u = t;
    true
}

/// Build a signed transaction paying `amt` to `to`; change goes back to the sender.
pub fn pay(d: &[u8; 32], coins: &[(H, u32, u64)], to: Pk, amt: u64) -> Option<Tx> {
    let (mut sum, mut ins) = (0u64, vec![]);
    for c in coins { if sum >= amt { break } sum = sum.saturating_add(c.2); ins.push((c.0, c.1, [0u8; 64])) }
    if amt == 0 || sum < amt { return None }
    let mut outs = vec![(to, amt)];
    if sum > amt { outs.push((pubkey(d), sum - amt)) }
    let mut t = Tx { ins, outs };
    let s = sign(d, &t.sighash());
    for i in &mut t.ins { i.2 = s }
    Some(t)
}

pub struct Ledger { pub chain: Vec<Block>, pub utxo: Set, pub pool: Vec<Tx> }
impl Ledger {
    pub fn new() -> Self { Ledger { chain: vec![genesis()], utxo: Set::new(), pool: vec![] } }
    fn tip(&self) -> H { self.chain.last().unwrap().hash() }
    fn clean(&mut self) { let u = &self.utxo; self.pool.retain(|t| check(u, t)) }
    pub fn utxos(&self, k: &Pk) -> Vec<(H, u32, u64)> {
        self.utxo.iter().filter(|(_, o)| o.0 == *k).map(|(i, o)| (i.0, i.1, o.1)).collect()
    }
    pub fn add_block(&mut self, b: Block) -> bool {
        let (t, h) = (self.tip(), self.chain.len() as u32);
        if !connect(&mut self.utxo, &b, &t, h) { return false }
        self.chain.push(b);
        self.clean();
        true
    }
    pub fn add_tx(&mut self, t: Tx) -> bool {
        let clash = self.pool.iter().any(|p| p.ins.iter().any(|i| t.ins.iter().any(|j| i.0 == j.0 && i.1 == j.1)));
        if clash || !check(&self.utxo, &t) { return false }
        self.pool.push(t);
        true
    }
    /// Longest chain wins: replace ours by `c` if it is longer and fully valid.
    pub fn adopt(&mut self, c: Vec<Block>) -> bool {
        if c.len() <= self.chain.len() || c[0].enc() != genesis().enc() { return false }
        let mut u = Set::new();
        for i in 1..c.len() { if !connect(&mut u, &c[i], &c[i - 1].hash(), i as u32) { return false } }
        (self.chain, self.utxo) = (c, u);
        self.clean();
        true
    }
    /// Try `tries` nonces on a block holding the pool; returns it if the proof of work is met.
    pub fn mine(&self, miner: Pk, nonce: &mut u64, tries: u64) -> Option<Block> {
        let mut txs = vec![Tx { ins: vec![([0; 32], self.chain.len() as u32, [0; 64])], outs: vec![(miner, REWARD)] }];
        txs.extend(self.pool.iter().cloned());
        let mut b = Block { prev: self.tip(), root: root(&txs), nonce: *nonce, txs };
        for _ in 0..tries { if b.pow() { return Some(b) } b.nonce += 1 }
        *nonce = b.nonce;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(i: u8) -> ([u8; 32], Pk) { let mut d = [0u8; 32]; d[31] = i; (d, pubkey(&d)) }
    fn mine(l: &mut Ledger, to: Pk) { let b = l.mine(to, &mut 0, u64::MAX).unwrap(); assert!(l.add_block(b)) }
    fn bal(l: &Ledger, k: &Pk) -> u64 { l.utxos(k).iter().map(|c| c.2).sum() }

    #[test]
    fn mining_pays_the_reward() {
        let (mut l, (_, a)) = (Ledger::new(), key(1));
        mine(&mut l, a);
        mine(&mut l, a);
        assert_eq!((l.chain.len(), bal(&l, &a)), (3, 2 * REWARD));
    }
    #[test]
    fn payment_with_change_and_multiple_inputs() {
        let (mut l, (da, a), (_, b)) = (Ledger::new(), key(1), key(2));
        mine(&mut l, a);
        mine(&mut l, a); // two coins -> a payment of 70 needs two inputs
        let t = pay(&da, &l.utxos(&a), b, 70).unwrap();
        assert_eq!((t.ins.len(), t.outs.len()), (2, 2));
        assert!(l.add_tx(t));
        mine(&mut l, a); // includes the tx
        assert_eq!((bal(&l, &a), bal(&l, &b)), (30 + REWARD, 70));
        assert!(l.pool.is_empty());
    }
    #[test]
    fn rejects_double_spend_theft_forgery_and_inflation() {
        let (mut l, (da, a), (db, b)) = (Ledger::new(), key(1), key(2));
        mine(&mut l, a);
        let coins = l.utxos(&a);
        let t = pay(&da, &coins, b, 10).unwrap();
        assert!(l.add_tx(t.clone()));
        assert!(!l.add_tx(t)); // same coins again
        assert!(!l.add_tx(pay(&da, &coins, a, 20).unwrap())); // conflicting spend of the same coin
        assert!(!l.add_tx(pay(&db, &coins, b, 10).unwrap())); // b signs a's coin
        let mut f = pay(&da, &coins, b, 10).unwrap();
        f.outs[0].1 = 11; // changed after signing
        assert!(!check(&l.utxo, &f));
        let mut inflate = Tx { ins: vec![(coins[0].0, coins[0].1, [0; 64])], outs: vec![(b, REWARD + 1)] };
        let s = sign(&da, &inflate.sighash());
        inflate.ins[0].2 = s; // validly signed but outputs > inputs
        assert!(!check(&l.utxo, &inflate));
        assert!(pay(&da, &coins, b, REWARD + 1).is_none()); // wallet refuses to overspend
    }
    #[test]
    fn longest_valid_chain_wins() {
        let (mut x, mut y, (_, a)) = (Ledger::new(), Ledger::new(), key(1));
        mine(&mut x, a);
        mine(&mut x, a);
        mine(&mut y, a);
        assert!(y.adopt(x.chain.clone())); // longer -> adopted
        assert_eq!(y.tip(), x.tip());
        assert!(!y.adopt(x.chain[..2].to_vec())); // shorter -> ignored
        let mut bad = x.chain.clone();
        bad.push(bad[2].clone()); // block that does not extend the tip
        assert!(!y.adopt(bad));
    }
    #[test]
    fn block_encoding_roundtrip() {
        let (mut l, (_, a)) = (Ledger::new(), key(1));
        mine(&mut l, a);
        let c = parse(&hex(&enc_chain(&l.chain)), dec_chain).unwrap();
        assert_eq!(c.last().unwrap().hash(), l.tip());
    }
}
