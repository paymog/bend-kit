// Bech32 benchmark in JS: N decode-then-encode rounds with the bech32 npm package (see README.md).
import { bech32m } from "bech32";

const N = 10000;
let s = "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0";
const t0 = performance.now();
for (let i = 0; i < N; i += 1) {
  const { prefix, words } = bech32m.decode(s);
  s = bech32m.encode(prefix, words);
}
console.log(`roundtrip\t${(performance.now() - t0).toFixed(3)}\t${s}`);
