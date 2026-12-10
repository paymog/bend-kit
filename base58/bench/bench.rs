// Base58 benchmark in Rust: N encode-then-decode rounds with the bs58 crate (see README.md).
use std::time::Instant;

const N: usize = 10000;

fn main() {
    let mut b = vec![0u8; 25];
    for (i, x) in b.iter_mut().enumerate() {
        *x = u8::from_str_radix(&"00eb15231dfceb60925886b67d065299925915aeb172c06647"[2 * i..2 * i + 2], 16).unwrap();
    }
    let t0 = Instant::now();
    for _ in 0..N {
        b = bs58::decode(bs58::encode(&b).into_string()).into_vec().unwrap();
    }
    println!("roundtrip\t{:.3}\t{}", t0.elapsed().as_secs_f64() * 1e3, bs58::encode(&b).into_string());
}
