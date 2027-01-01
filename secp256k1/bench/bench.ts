// secp256k1 benchmark in JS: N chained ECDSA and BIP340 sign-and-verify rounds with @noble/curves (see README.md).
import { schnorr, secp256k1 } from "@noble/curves/secp256k1";

const N = 1000;
const key = new Uint8Array(32).fill(1);
const pub = secp256k1.getPublicKey(key, true);
let h = new Uint8Array(32);
let sig = new Uint8Array(64);
let t0 = performance.now();
for (let i = 0; i < N; i += 1) {
  const s = secp256k1.sign(h, key);
  if (!secp256k1.verify(s, h, pub)) {
    throw new Error("ecdsa verify failed");
  }
  sig = s.toCompactRawBytes();
  h = sig.slice(0, 32);
}
console.log(`ecdsa\t${(performance.now() - t0).toFixed(3)}\t${Buffer.from(sig).toString("hex")}`);

const xonly = schnorr.getPublicKey(key);
const aux = new Uint8Array(32);
h = new Uint8Array(32);
t0 = performance.now();
for (let i = 0; i < N; i += 1) {
  sig = schnorr.sign(h, key, aux);
  if (!schnorr.verify(sig, h, xonly)) {
    throw new Error("schnorr verify failed");
  }
  h = sig.slice(0, 32);
}
console.log(`schnorr\t${(performance.now() - t0).toFixed(3)}\t${Buffer.from(sig).toString("hex")}`);
