// SHA-256 and secp256k1 ECDSA, written from scratch (no crypto library).
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};

pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
pub fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 || !s.is_ascii() { return None }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).ok()).collect()
}

// ---------- SHA-256 ----------
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha(m: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut d = m.to_vec();
    d.push(0x80);
    while d.len() % 64 != 56 { d.push(0) }
    d.extend((m.len() as u64 * 8).to_be_bytes());
    for c in d.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 { w[i] = u32::from_be_bytes(c[4 * i..4 * i + 4].try_into().unwrap()) }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let t2 = s0.wrapping_add((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for i in 0..8 { h[i] = h[i].wrapping_add(v[i]) }
    }
    let mut o = [0u8; 32];
    for i in 0..8 { o[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes()) }
    o
}

// ---------- 256-bit integers: 4 big-endian u64 limbs (derived Ord is numeric order) ----------
type U = [u64; 4];
type J = (U, U, U); // Jacobian point; z == 0 means "infinity"
const ZERO: U = [0; 4];
const P: U = [u64::MAX, u64::MAX, u64::MAX, 0xFFFFFFFEFFFFFC2F];
const N: U = [u64::MAX, 0xFFFFFFFFFFFFFFFE, 0xBAAEDCE6AF48A03B, 0xBFD25E8CD0364141];
const G: (U, U) = (
    [0x79BE667EF9DCBBAC, 0x55A06295CE870B07, 0x029BFCDB2DCE28D9, 0x59F2815B16F81798],
    [0x483ADA7726A3C465, 0x5DA4FBFC0E1108A8, 0xFD17B448A6855419, 0x9C47D08FFB10D4B8],
);
const INF: J = ([0, 0, 0, 1], [0, 0, 0, 1], ZERO);

fn tou(b: &[u8]) -> U {
    let mut r = ZERO;
    for i in 0..4 { r[i] = u64::from_be_bytes(b[8 * i..8 * i + 8].try_into().unwrap()) }
    r
}
fn tob(u: U) -> [u8; 32] {
    let mut r = [0; 32];
    for i in 0..4 { r[8 * i..8 * i + 8].copy_from_slice(&u[i].to_be_bytes()) }
    r
}
fn add(a: U, b: U) -> (U, bool) {
    let (mut r, mut c) = (ZERO, false);
    for i in (0..4).rev() {
        let (s, c1) = a[i].overflowing_add(b[i]);
        let (s, c2) = s.overflowing_add(c as u64);
        r[i] = s;
        c = c1 | c2;
    }
    (r, c)
}
fn sub(a: U, b: U) -> U {
    let (mut r, mut c) = (ZERO, false);
    for i in (0..4).rev() {
        let (s, c1) = a[i].overflowing_sub(b[i]);
        let (s, c2) = s.overflowing_sub(c as u64);
        r[i] = s;
        c = c1 | c2;
    }
    r
}
fn addm(a: U, b: U, m: U) -> U { let (s, c) = add(a, b); if c || s >= m { sub(s, m) } else { s } }
fn subm(a: U, b: U, m: U) -> U { if a >= b { sub(a, b) } else { sub(m, sub(b, a)) } }
fn mulm(a: U, b: U, m: U) -> U { // double-and-add
    let mut r = ZERO;
    for i in 0..4 { for j in (0..64).rev() { r = addm(r, r, m); if b[i] >> j & 1 == 1 { r = addm(r, a, m) } } }
    r
}
fn invm(a: U, m: U) -> U { // Fermat: a^(m-2), m is prime
    let (e, mut r) = (sub(m, [0, 0, 0, 2]), [0, 0, 0, 1]);
    for i in 0..4 { for j in (0..64).rev() { r = mulm(r, r, m); if e[i] >> j & 1 == 1 { r = mulm(r, a, m) } } }
    r
}
fn red(a: U) -> U { if a >= N { sub(a, N) } else { a } } // reduce a 256-bit value mod n
fn ml(a: U, b: U) -> U { mulm(a, b, P) }
fn ad(a: U, b: U) -> U { addm(a, b, P) }
fn sb(a: U, b: U) -> U { subm(a, b, P) }

// ---------- curve y^2 = x^3 + 7 ----------
fn dbl((x, y, z): J) -> J {
    let (a, b) = (ml(x, x), ml(y, y));
    let c = ml(b, b);
    let t = ad(x, b);
    let d = sb(sb(ml(t, t), a), c);
    let d = ad(d, d);
    let e = ad(ad(a, a), a);
    let x3 = sb(ml(e, e), ad(d, d));
    let c2 = ad(c, c);
    let c4 = ad(c2, c2);
    let yz = ml(y, z);
    (x3, sb(ml(e, sb(d, x3)), ad(c4, c4)), ad(yz, yz))
}
fn madd((x1, y1, z1): J, (x2, y2): (U, U)) -> J { // Jacobian + affine
    if z1 == ZERO { return (x2, y2, [0, 0, 0, 1]) }
    let z2 = ml(z1, z1);
    let (h, r) = (sb(ml(x2, z2), x1), sb(ml(y2, ml(z2, z1)), y1));
    if h == ZERO { return if r == ZERO { dbl((x1, y1, z1)) } else { INF } }
    let h2 = ml(h, h);
    let (h3, v) = (ml(h2, h), ml(x1, h2));
    let x3 = sb(sb(ml(r, r), h3), ad(v, v));
    (x3, sb(ml(r, sb(v, x3)), ml(y1, h3)), ml(z1, h))
}
fn mul(k: U, p: (U, U)) -> J {
    let mut r = INF;
    for i in 0..4 { for j in (0..64).rev() { r = dbl(r); if k[i] >> j & 1 == 1 { r = madd(r, p) } } }
    r
}
fn aff((x, y, z): J) -> Option<(U, U)> {
    if z == ZERO { return None }
    let i = invm(z, P);
    let i2 = ml(i, i);
    Some((ml(x, i2), ml(y, ml(i2, i))))
}

// ---------- keys and ECDSA ----------
/// New random private key (entropy comes from the OS-seeded std hasher keys).
pub fn newkey() -> [u8; 32] {
    loop {
        let mut k = [0u8; 32];
        for i in 0..4 {
            let mut h = RandomState::new().build_hasher();
            h.write_u8(i as u8);
            k[8 * i..8 * i + 8].copy_from_slice(&h.finish().to_be_bytes());
        }
        let d = tou(&k);
        if d != ZERO && d < N { return k }
    }
}
/// Public key = uncompressed point x||y (64 bytes); it is also the wallet address.
pub fn pubkey(d: &[u8; 32]) -> [u8; 64] {
    let (x, y) = aff(mul(tou(d), G)).unwrap();
    [tob(x), tob(y)].concat().try_into().unwrap()
}
/// Sign a 32-byte hash. The nonce k is derived deterministically from key and message.
pub fn sign(d: &[u8; 32], z: &[u8; 32]) -> [u8; 64] {
    let (dn, zn) = (tou(d), red(tou(z)));
    for c in 0u8.. {
        let k = red(tou(&sha(&[&d[..], &z[..], &[c]].concat())));
        if k == ZERO { continue }
        let Some((rx, _)) = aff(mul(k, G)) else { continue };
        let r = red(rx);
        let s = mulm(invm(k, N), addm(zn, mulm(r, dn, N), N), N);
        if r == ZERO || s == ZERO { continue }
        return [tob(r), tob(s)].concat().try_into().unwrap();
    }
    unreachable!()
}
pub fn verify(q: &[u8; 64], z: &[u8; 32], sig: &[u8; 64]) -> bool {
    let (x, y, r, s) = (tou(&q[..32]), tou(&q[32..]), tou(&sig[..32]), tou(&sig[32..]));
    if x >= P || y >= P || r == ZERO || r >= N || s == ZERO || s >= N { return false }
    if ml(y, y) != ad(ml(ml(x, x), x), [0, 0, 0, 7]) { return false } // point must be on the curve
    let w = invm(s, N);
    let j = mul(mulm(r, w, N), (x, y));
    let Some((px, _)) = aff(match aff(mul(mulm(red(tou(z)), w, N), G)) { Some(a) => madd(j, a), None => j }) else { return false };
    red(px) == r
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_vectors() {
        assert_eq!(hex(&sha(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&sha(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(&sha(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    }
    #[test]
    fn known_public_keys() {
        let mut d = [0u8; 32];
        d[31] = 1; // 1*G = G
        assert_eq!(hex(&pubkey(&d)), "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
        d[31] = 2; // 2*G
        assert_eq!(hex(&pubkey(&d))[..64], *"c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5");
    }
    #[test]
    fn ecdsa_sign_verify() {
        let d = newkey();
        let (q, z) = (pubkey(&d), sha(b"hello"));
        let sig = sign(&d, &z);
        assert!(verify(&q, &z, &sig));
        assert!(!verify(&q, &sha(b"hellp"), &sig)); // other message
        let mut bad = sig;
        bad[40] ^= 1;
        assert!(!verify(&q, &z, &bad)); // damaged signature
        assert!(!verify(&pubkey(&newkey()), &z, &sig)); // other key
    }
}
