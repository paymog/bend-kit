const [, , op, count, s, t] = process.argv;
const n = Number(count), x = BigInt(s), y = BigInt(t);
let chk = 0;
const t0 = performance.now();
switch (op) {
  case "mul":
    for (let i = 0; i < n; i++) chk += Number(x * y % 10000n);
    break;
  case "div":
    for (let i = 0; i < n; i++) chk += Number((x / y) % 10000n + (x % y) % 10000n);
    break;
  case "read":
    for (let i = 0; i < n; i++) chk += Number(BigInt(s) % 10000n);
    break;
  case "show":
    for (let i = 0; i < n; i++) chk += x.toString().charCodeAt(0);
}
console.log(`${op}\t${(performance.now() - t0).toFixed(3)}\t${chk}`);
