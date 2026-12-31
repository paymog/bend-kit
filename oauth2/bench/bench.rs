// OAuth2 benchmark in Rust: sha2 + base64 for PKCE, serde_json for the token response (see README.md).
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use sha2::{Digest, Sha256};
use std::time::Instant;

fn main() {
    const N: usize = 10_000;
    if std::env::args().nth(1).as_deref() == Some("pkce") {
        let mut v = String::from("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk");
        let t0 = Instant::now();
        for _ in 0..N {
            v = URL_SAFE_NO_PAD.encode(Sha256::digest(v.as_bytes()));
        }
        println!("pkce\t{:.3}\t{}", t0.elapsed().as_secs_f64() * 1e3, v);
        return;
    }

    let body = format!(
        "{{\"access_token\":\"{}\",\"token_type\":\"Bearer\",\"expires_in\":3600,\"refresh_token\":\"tGzv3JOkF0XG5Qx2TlKWIA\",\"scope\":\"openid profile email\"}}",
        "A".repeat(1024)
    );
    if std::env::args().nth(1).as_deref() == Some("token") {
        let (mut good, mut last) = (0, None);
        let t0 = Instant::now();
        for _ in 0..N {
            let mut t: serde_json::Value = serde_json::from_slice(body.as_bytes()).unwrap();
            if t["access_token"].as_str().unwrap_or("").is_empty()
                || !t["token_type"].as_str().unwrap_or("").eq_ignore_ascii_case("bearer")
            {
                continue;
            }
            let expires = u32::try_from(t["expires_in"].as_u64().unwrap()).unwrap();
            last = Some((t["access_token"].take(), t["token_type"].take(),
                t["refresh_token"].take(), t["scope"].take(), expires));
            good += 1;
        }
        let ms = t0.elapsed().as_secs_f64() * 1e3;
        let (access, _, refresh, scope, expires) = last.unwrap();
        println!("token\t{ms:.3}\t{good} {} {} {} {expires}",
            access.as_str().unwrap().len(), refresh.as_str().unwrap_or(""), scope.as_str().unwrap_or(""));
        return;
    }
    let (mut good, mut last) = (0, serde_json::Value::Null);
    let t0 = Instant::now();
    for _ in 0..N {
        let t: serde_json::Value = serde_json::from_slice(body.as_bytes()).unwrap();
        if t["access_token"].as_str().map_or(false, |s| !s.is_empty()) {
            good += 1;
            last = t;
        }
    }
    let ms = t0.elapsed().as_secs_f64() * 1e3;
    println!(
        "parse\t{:.3}\t{} {} {} {} {}",
        ms,
        good,
        last["access_token"].as_str().unwrap().len(),
        last["refresh_token"].as_str().unwrap(),
        last["scope"].as_str().unwrap(),
        last["expires_in"]
    );
}
