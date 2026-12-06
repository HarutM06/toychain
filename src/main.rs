// Toy Bitcoin: `node` = gossip + mining (single thread), `ui` = wallet menu talking to a node.
mod chain;
mod crypto;
use chain::*;
use crypto::*;
use std::io::{self, BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::{env, fs, time::Duration};

// ---------- networking: one text line per TCP connection ----------
fn conn(to: &str) -> Option<TcpStream> {
    let s = TcpStream::connect_timeout(&to.parse().ok()?, Duration::from_millis(500)).ok()?;
    s.set_read_timeout(Some(Duration::from_secs(2))).ok()?;
    s.set_write_timeout(Some(Duration::from_secs(2))).ok()?;
    Some(s)
}
fn send(to: &str, m: &str) { if let Some(mut s) = conn(to) { let _ = writeln!(s, "{m}"); } }
fn ask(to: &str, m: &str) -> Option<String> {
    let mut s = conn(to)?;
    writeln!(s, "{m}").ok()?;
    let mut r = String::new();
    BufReader::new(s).read_line(&mut r).ok()?;
    Some(r.trim().into())
}

fn load_key(f: &str) -> [u8; 32] {
    if let Some(k) = fs::read_to_string(f).ok().and_then(|s| unhex(s.trim())).and_then(|v| <[u8; 32]>::try_from(v).ok()) { return k }
    let k = newkey();
    fs::write(f, hex(&k)).expect("cannot write key file");
    k
}

// ---------- node: gossip (TX / BLOCK flooded to peers) + mining ----------
struct Node { l: Ledger, me: String, peers: Vec<String>, nonce: u64 }
impl Node {
    fn gossip(&self, m: &str) { for p in &self.peers { send(p, m) } }
    fn handle(&mut self, mut s: TcpStream) {
        s.set_nonblocking(false).ok();
        s.set_read_timeout(Some(Duration::from_secs(1))).ok();
        s.set_write_timeout(Some(Duration::from_secs(1))).ok();
        let mut line = String::new();
        if BufReader::new(&s).read_line(&mut line).is_err() { return }
        let line = line.trim().to_string();
        let w: Vec<&str> = line.split(' ').collect();
        let reply = match w[..] {
            ["HELLO", a] => { // a peer introduces itself
                if a != self.me && !self.peers.iter().any(|p| p == a) { self.peers.push(a.into()) }
                String::new()
            }
            ["TX", h] => { // new transactions are forwarded only once (when they enter the pool)
                let ok = parse(h, Tx::dec).map_or(false, |t| self.l.add_tx(t));
                if ok { self.gossip(&line) }
                (if ok { "ok" } else { "no" }).into()
            }
            ["BLOCK", from, h] => {
                if let Some(b) = parse(h, Block::dec) {
                    if self.l.chain.iter().all(|x| x.hash() != b.hash()) {
                        let hx = hex(&b.enc());
                        if self.l.add_block(b) { self.gossip(&format!("BLOCK {} {hx}", self.me)) }
                        else { send(from, &format!("GETCHAIN {}", self.me)) } // maybe we are behind
                    }
                }
                String::new()
            }
            ["GETCHAIN", a] => { send(a, &format!("CHAIN {}", hex(&enc_chain(&self.l.chain)))); String::new() }
            ["CHAIN", h] => {
                if parse(h, dec_chain).map_or(false, |c| self.l.adopt(c)) { println!("adopted chain, height {}", self.l.chain.len() - 1) }
                String::new()
            }
            ["UTXOS", p] => unhex(p).and_then(|v| Pk::try_from(v).ok()).map_or(String::new(), |k| {
                self.l.utxos(&k).iter().map(|c| format!("{}:{}:{}", hex(&c.0), c.1, c.2)).collect::<Vec<_>>().join(" ")
            }),
            _ => String::new(),
        };
        let _ = writeln!(s, "{reply}");
    }
}

fn node(addr: &str, key: &str, peers: &[&str]) {
    let miner = pubkey(&load_key(key));
    let l = TcpListener::bind(addr).expect("cannot listen on that address");
    l.set_nonblocking(true).unwrap();
    let mut n = Node { l: Ledger::new(), me: addr.into(), peers: peers.iter().map(|p| p.to_string()).collect(), nonce: 0 };
    for p in peers { send(p, &format!("HELLO {addr}")); send(p, &format!("GETCHAIN {addr}")) }
    println!("node {addr} mining to {}", hex(&miner));
    loop {
        while let Ok((s, _)) = l.accept() { n.handle(s) }
        if let Some(b) = n.l.mine(miner, &mut n.nonce, 5000) { // one CPU thread, small slices between network checks
            let hx = hex(&b.enc());
            if n.l.add_block(b) {
                println!("mined block {}", n.l.chain.len() - 1);
                n.gossip(&format!("BLOCK {addr} {hx}"));
            }
        }
    }
}

// ---------- wallet UI ----------
fn prompt(p: &str) -> String {
    print!("{p}");
    io::stdout().flush().ok();
    let mut s = String::new();
    io::stdin().read_line(&mut s).ok();
    s.trim().into()
}
fn utxos(node: &str, k: &Pk) -> Option<Vec<(H, u32, u64)>> {
    ask(node, &format!("UTXOS {}", hex(k)))?.split_whitespace().map(|c| {
        let f: Vec<_> = c.split(':').collect();
        Some((H::try_from(unhex(f.first()?)?).ok()?, f.get(1)?.parse().ok()?, f.get(2)?.parse().ok()?))
    }).collect()
}
fn ui(addr: &str, key: &str) {
    let d = load_key(key);
    let me = pubkey(&d);
    loop {
        match prompt("\n1) my address  2) balance  3) send  4) quit > ").as_str() {
            "1" => println!("{}", hex(&me)),
            "2" => match utxos(addr, &me) {
                Some(c) => println!("balance: {}", c.iter().map(|x| x.2).sum::<u64>()),
                None => println!("node unreachable"),
            },
            "3" => {
                let to = unhex(&prompt("recipient address: ")).and_then(|v| Pk::try_from(v).ok());
                let amt = prompt("amount: ").parse::<u64>().ok();
                let tx = match (to, amt, utxos(addr, &me)) { (Some(t), Some(a), Some(c)) => pay(&d, &c, t, a), _ => None };
                match tx {
                    Some(t) => println!("{}", ask(addr, &format!("TX {}", hex(&t.enc(true))))
                        .map_or("node unreachable", |r| if r == "ok" { "transaction accepted" } else { "transaction rejected" })),
                    None => println!("invalid input or not enough funds"),
                }
            }
            "4" => return,
            _ => {}
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a.iter().map(|s| s.as_str()).collect::<Vec<_>>()[1..] {
        ["node", addr, key, ref peers @ ..] => node(addr, key, peers),
        ["ui", addr, key] => ui(addr, key),
        _ => println!("usage:\n  node <ip:port> <keyfile> [peer ip:port ...]\n  ui <node ip:port> <keyfile>"),
    }
}
