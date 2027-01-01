// Integer benchmark: the JavaScript side (see README.md). Arguments: N, N2, op.
// JavaScript has no u64, so this uses BigInt with BigInt.asUintN(64).
const n = Number(process.argv[2] ?? 16384);
const a = 6364136223846793005n, c = 1442695040888963407n, m = 1000003n;

const op = process.argv[4];
let t0: number;

if (op === "lcg") {
  t0 = performance.now();
  let x = 1n;
  for (let i = 0; i < n; i++) x = BigInt.asUintN(64, x * a + c);
  console.log(`lcg\t${(performance.now() - t0).toFixed(3)}\t${x}`);
}
const n2 = Number(process.argv[3] ?? 10000000);

if (op === "rem" || op === "rem32") {
  const small = op === "rem32";
  const xs: bigint[] = [];
  let s = 1;
  for (let i = 0; i < n; i++) {
    const hi = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    const lo = (Math.imul(hi, 1664525) + 1013904223) >>> 0;
    s = lo;
    xs.push(small ? BigInt(lo) : (BigInt(hi) << 32n) | BigInt(lo));
  }
  t0 = performance.now();
  let acc = 0n;
  for (const v of xs) acc = BigInt.asUintN(64, acc + (v % m));
  console.log(`${op}\t${(performance.now() - t0).toFixed(3)}\t${acc}`);
}

if (op === "i32") {
  t0 = performance.now();
  let xi = 1, ai = 0;
  for (let i = 0; i < n2; i++) {
    xi = (Math.imul(xi, 1664525) + 1013904223) | 0;
    ai = (ai + Math.trunc(xi / 1000)) | 0;
  }
  console.log(`i32\t${(performance.now() - t0).toFixed(3)}\t${ai}`);
}

if (op === "u16") {
  t0 = performance.now();
  let x16 = 1;
  for (let i = 0; i < n2; i++) x16 = (x16 * 25173 + 13849) & 0xffff;
  console.log(`u16\t${(performance.now() - t0).toFixed(3)}\t${x16}`);
}

if (op === "u8") {
  t0 = performance.now();
  let x8 = 1;
  for (let i = 0; i < n2; i++) x8 = (x8 * 77 + 13) & 0xff;
  console.log(`u8\t${(performance.now() - t0).toFixed(3)}\t${x8}`);
}
