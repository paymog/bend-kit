// Time benchmark: JavaScript (Bun and Node, see README.md).
const N = 4096;
const T0 = -2208988800;
const STEP = 3155761;

function stamp(t: number) {
  return new Date(t * 1000).toISOString().replace(".000Z", "Z");
}

let start: number;
let chk = 0;
if (process.argv[2] === "parse") {
  const inputs = Array.from({ length: N }, (_, i) => stamp(T0 + i * STEP));
  start = performance.now();
  for (const s of inputs) chk = (chk + Date.parse(s) / 1000) >>> 0;
} else {
  start = performance.now();
  for (let i = 0; i < N; i++) {
    const s = stamp(T0 + i * STEP);
    for (let j = 0; j < s.length; j++) chk = (chk + s.charCodeAt(j)) >>> 0;
  }
}
const ms = performance.now() - start;
console.log(`${ms.toFixed(3)}\t${chk}`);
