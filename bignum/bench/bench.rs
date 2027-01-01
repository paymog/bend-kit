use num_bigint::BigUint;
use num_integer::Integer;
use std::hint::black_box;
use std::time::Instant;

fn low(x: BigUint) -> u32 {
    u32::try_from(x % 10000u32).unwrap()
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let op = args[1].as_str();
    let n: usize = args[2].parse().unwrap();
    let x: BigUint = args[3].parse().unwrap();
    let y: BigUint = args[4].parse().unwrap();
    let t0 = Instant::now();
    let mut chk = 0;
    for _ in 0..n {
        chk += match op {
            "mul" => low(black_box(&x) * &y),
            "div" => {
                let (q, r) = black_box(&x).div_rem(&y);
                low(q) + low(r)
            }
            "read" => low(black_box(&args[3]).parse().unwrap()),
            "show" => black_box(&x).to_string().as_bytes()[0] as u32,
            _ => unreachable!(),
        };
    }
    println!("{op}\t{:.3}\t{chk}", t0.elapsed().as_secs_f64() * 1e3);
}
