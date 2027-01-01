const buf = new ArrayBuffer(8);
const u32 = new Uint32Array(buf);
const f64 = new Float64Array(buf);

function f(hi, lo) {
  u32[0] = lo;
  u32[1] = hi;
  return f64[0];
}

function hi(x) {
  f64[0] = x;
  return u32[1] >>> 0;
}

function mix(x) {
  f64[0] = x;
  return (u32[0] ^ u32[1]) >>> 0;
}

function xs(x) {
  x = (x ^ (x << 13)) >>> 0;
  x = (x ^ (x >>> 17)) >>> 0;
  return (x ^ (x << 5)) >>> 0;
}

const v = [
  f(1072693248, 0),
  f(1073217536, 0),
  f(1074266112, 0),
  f(1017118720, 0),
  f(0, 1),
  f(3220176896, 0),
];

const op = process.argv[2];
if (op === "fold") {
  let t0 = performance.now();
  let h = 0;
  for (const a of v) {
    for (const b of v) {
      h = (h ^ hi(a + b) ^ hi(a * b) ^ hi(a / b)) >>> 0;
    }
  }
  console.log(`fold\t${(performance.now() - t0).toFixed(3)}\t${h}`);
  process.exit(0);
}

const nums = [];
let x = 611;
for (let i = 0; i < 1000; i++) {
  const a = xs(x);
  const b = xs(a);
  x = b;
  if (((a >>> 20) & 2047) !== 2047) nums.push(f(a, b));
}

function checksum(text) {
  let h = 0;
  for (const s of text) h = (h ^ mix(Number(s))) >>> 0;
  return h;
}

let t0 = performance.now();
let h = 0;
if (op === "show" || op === "read") {
  const text = nums.map((x) => String(x));
  if (op === "show") {
    console.log(`show\t${(performance.now() - t0).toFixed(3)}\t${checksum(text)}`);
    process.exit(0);
  }
  t0 = performance.now();
  h = checksum(text);
} else if (op === "sqrt") {
  for (const x of nums) h = (h ^ mix(Math.sqrt(Math.abs(x)))) >>> 0;
} else {
  const fn = {add: (a,b) => a+b, mul: (a,b) => a*b, div: (a,b) => a/b}[op];
  for (let i = 1; i < nums.length; i += 2) h = (h ^ mix(fn(nums[i-1], nums[i]))) >>> 0;
}
console.log(`${op}\t${(performance.now() - t0).toFixed(3)}\t${h}`);
