// secp256k1 benchmark in Rust: N chained ECDSA and BIP340 sign-and-verify rounds with the secp256k1 crate (see README.md).
use secp256k1::{Keypair, Message, Secp256k1, SecretKey};
use std::time::Instant;

const N: usize = 1000;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let c = Secp256k1::new();
    let key = SecretKey::from_slice(&[1u8; 32]).unwrap();
    let pub_key = key.public_key(&c);
    let mut h = [0u8; 32];
    let mut sig = [0u8; 64];
    let t0 = Instant::now();
    for _ in 0..N {
        let m = Message::from_digest(h);
        let s = c.sign_ecdsa(m, &key);
        c.verify_ecdsa(m, &s, &pub_key).expect("ecdsa verify failed");
        sig = s.serialize_compact();
        h.copy_from_slice(&sig[..32]);
    }
    println!("ecdsa\t{:.3}\t{}", t0.elapsed().as_secs_f64() * 1e3, hex(&sig));

    let kp = Keypair::from_secret_key(&c, &key);
    let (xonly, _) = kp.x_only_public_key();
    let mut h = [0u8; 32];
    let t0 = Instant::now();
    for _ in 0..N {
        let s = c.sign_schnorr_with_aux_rand(&h, &kp, &[0u8; 32]);
        c.verify_schnorr(&s, &h, &xonly).expect("schnorr verify failed");
        sig = *s.as_ref();
        h.copy_from_slice(&sig[..32]);
    }
    println!("schnorr\t{:.3}\t{}", t0.elapsed().as_secs_f64() * 1e3, hex(&sig));
}
