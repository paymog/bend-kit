use regex::Regex;
use std::{env, time::Instant};

fn main() {
    let mut args = env::args().skip(1);
    let n: usize = args.next().unwrap().parse().unwrap();
    let op = args.next().unwrap();
    let pattern = match op.as_str() {
        "is_match" => r"hello\w+",
        "is_match_early" => "x",
        "is_match_live" => "xy",
        "find_captures" => r"(\w+)@(\w+)\.com",
        "find_early" => "(x)x",
        "sparse" => r"x@host\.org",
        "sparse_hit" => r"x.{0,4}@host\.org",
        "redos" => "(a*)*b",
        "large" => "(?:x?){1000}y",
        _ => panic!("unknown operation: {op}"),
    };
    let text = match op.as_str() {
        "redos" => "a".repeat(100_000),
        "large" => "x".repeat(1000) + "y",
        "sparse_hit" => "x".repeat(n - 9) + "@host.org",
        _ => {
            let mut s = "x".repeat(n);
            s.replace_range(n - 50..n - 37, "user@host.com");
            s.replace_range(n - 20..n - 8, "helloworld12");
            s
        }
    };
    let re = Regex::new(pattern).unwrap();
    let start = Instant::now();
    let hash = if op.starts_with("is_match") {
        u32::from(re.is_match(&text))
    } else if let Some(caps) = re.captures(&text) {
        caps.iter().fold(0u32, |h, group| match group {
            None => h.wrapping_mul(31),
            Some(m) => h.wrapping_mul(31).wrapping_add(m.start() as u32)
                .wrapping_mul(31).wrapping_add(m.end() as u32),
        })
    } else {
        0
    };
    println!("{op}\t{:.6}\t{hash}", start.elapsed().as_secs_f64() * 1000.0);
}
