// Time benchmark: Rust with chrono (see README.md). Rust's std has no calendar.
use chrono::{DateTime, SecondsFormat};
use std::time::Instant;

const N: i64 = 4096;
const T0: i64 = -2208988800;
const STEP: i64 = 3155761;

fn stamp(i: i64) -> String {
    DateTime::from_timestamp(T0 + i * STEP, 0).unwrap().to_rfc3339_opts(SecondsFormat::Secs, true)
}

fn main() {
    let start;
    let mut chk: u32 = 0;
    if std::env::args().nth(1).as_deref() == Some("parse") {
        let inputs: Vec<_> = (0..N).map(stamp).collect();
        start = Instant::now();
        for s in &inputs {
            chk = chk.wrapping_add(DateTime::parse_from_rfc3339(s).unwrap().timestamp() as u32);
        }
    } else {
        start = Instant::now();
        for i in 0..N {
            chk += stamp(i).bytes().map(u32::from).sum::<u32>();
        }
    }
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    println!("{:.3}\t{}", ms, chk);
}
