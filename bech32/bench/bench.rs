// Bech32 benchmark in Rust: N decode-then-encode rounds with the bech32 crate (see README.md).
use std::time::Instant;

const N: usize = 10000;

fn main() {
    let mut s = String::from("bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0");
    let t0 = Instant::now();
    for _ in 0..N {
        let (hrp, data, variant) = bech32::decode(&s).unwrap();
        s = bech32::encode(&hrp, data, variant).unwrap();
    }
    println!("roundtrip\t{:.3}\t{}", t0.elapsed().as_secs_f64() * 1e3, s);
}
