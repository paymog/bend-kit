// Base58 benchmark in JS: N encode-then-decode rounds with bs58 (see README.md).
import bs58 from "bs58";

const N = 10000;
let b = Uint8Array.from(Buffer.from("00eb15231dfceb60925886b67d065299925915aeb172c06647", "hex"));
const t0 = performance.now();
for (let i = 0; i < N; i += 1) {
  b = bs58.decode(bs58.encode(b));
}
console.log(`roundtrip\t${(performance.now() - t0).toFixed(3)}\t${bs58.encode(b)}`);
