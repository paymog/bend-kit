use std::time::Instant;

fn f(hi: u32, lo: u32) -> f64 {
    f64::from_bits(((hi as u64) << 32) | lo as u64)
}

fn hi(x: f64) -> u32 {
    (x.to_bits() >> 32) as u32
}

fn mix(x: f64) -> u32 {
    let b = x.to_bits();
    (b >> 32) as u32 ^ b as u32
}

fn xs(mut x: u32) -> u32 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    x
}

fn main() {
    let op = std::env::args().nth(1).unwrap();
    if op == "fold" {
        let v = [
            f(1072693248, 0),
            f(1073217536, 0),
            f(1074266112, 0),
            f(1017118720, 0),
            f(0, 1),
            f(3220176896, 0),
        ];
        let t0 = Instant::now();
        let mut h = 0u32;
        for a in v {
            for b in v {
                h ^= hi(a + b) ^ hi(a * b) ^ hi(a / b);
            }
        }
        let ms = t0.elapsed().as_secs_f64() * 1e3;
        println!("fold\t{ms:.6}\t{h}");
        return;
    }

    let mut nums = Vec::new();
    let mut x = 611u32;
    for _ in 0..1000 {
        let a = xs(x);
        let b = xs(a);
        x = b;
        if (a >> 20) & 2047 != 2047 {
            nums.push(f(a, b));
        }
    }
    let mut t0 = Instant::now();
    let mut ms = None;
    let h = match op.as_str() {
        "show" | "read" => {
            let text: Vec<String> = nums.iter().map(|x| format!("{x:?}")).collect();
            if op == "show" {
                ms = Some(t0.elapsed().as_secs_f64() * 1e3);
            } else {
                t0 = Instant::now();
            }
            let h = text.iter().fold(0, |h, s| h ^ mix(s.parse().unwrap()));
            if op == "read" {
                ms = Some(t0.elapsed().as_secs_f64() * 1e3);
            }
            h
        }
        "sqrt" => nums.iter().fold(0, |h, x| h ^ mix(x.abs().sqrt())),
        "add" => nums.chunks_exact(2).fold(0, |h, p| h ^ mix(p[0] + p[1])),
        "mul" => nums.chunks_exact(2).fold(0, |h, p| h ^ mix(p[0] * p[1])),
        "div" => nums.chunks_exact(2).fold(0, |h, p| h ^ mix(p[0] / p[1])),
        _ => panic!("unknown operation"),
    };
    let ms = ms.unwrap_or_else(|| t0.elapsed().as_secs_f64() * 1e3);
    println!("{op}\t{ms:.6}\t{h}");
}
