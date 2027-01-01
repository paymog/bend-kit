use std::time::Instant;

fn main() {
    let op = std::env::args().nth(1).unwrap();
    let (elapsed, out) = if op == "parse" {
        let data = std::fs::read("out/doc.csv").unwrap();
        let start = Instant::now();
        let rows: Vec<csv::ByteRecord> = csv::ReaderBuilder::new()
            .has_headers(false)
            .flexible(true)
            .from_reader(&data[..])
            .byte_records()
            .map(|r| r.unwrap())
            .collect();
        let elapsed = start.elapsed();
        let mut out = Vec::new();
        for row in rows {
            for field in &row {
                out.extend_from_slice(field);
                out.push(31);
            }
            out.push(30);
        }
        (elapsed, out)
    } else {
        let data = std::fs::read("out/rows").unwrap();
        let rows: Vec<csv::ByteRecord> = data.split(|&c| c == 30)
            .map(|r| r.split(|&c| c == 31).collect())
            .collect();
        let start = Instant::now();
        let mut w = csv::WriterBuilder::new()
            .terminator(csv::Terminator::CRLF)
            .flexible(true)
            .from_writer(Vec::new());
        for r in &rows {
            w.write_byte_record(r).unwrap();
        }
        let out = w.into_inner().unwrap();
        (start.elapsed(), out)
    };
    let h = out.iter().fold(0u32, |h, &c| h.wrapping_mul(31).wrapping_add(c as u32));
    println!("{op}\t{:.3}\t{h}", elapsed.as_secs_f64() * 1000.0);
}
