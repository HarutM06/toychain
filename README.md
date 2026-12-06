# toychain – toy Bitcoin in Rust (std only, no crates)

    cargo test --release                                   # unit tests
    cargo run --release -- node 127.0.0.1:9001 alice.key   # node + CPU miner (creates alice.key)
    cargo run --release -- node 127.0.0.1:9002 bob.key 127.0.0.1:9001   # 2nd node, peer = first
    cargo run --release -- ui 127.0.0.1:9001 alice.key     # wallet menu: address / balance / send

Rules followed: transactions have only inputs and outputs (no scripts); sha256 and secp256k1 ECDSA are hand-written;
mining is single-threaded CPU; no threads anywhere; gossip = flooding of TX/BLOCK messages over TCP; longest chain wins.
Left out on purpose: fees, halving, difficulty adjustment, merkle trees, timestamps, segwit, persistence.
