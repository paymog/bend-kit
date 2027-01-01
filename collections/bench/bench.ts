// Collections benchmark: JavaScript (see README.md). Ordered map, deque, and heap use js-sdsl.
import { Deque, OrderedMap, PriorityQueue } from "js-sdsl";
const L = Number(process.argv[2] ?? 20);
const N = 1 << L;

const lcg = (x: number) => (Math.imul(x, 1664525) + 1013904223) >>> 0;

function lap(name: string, t0: number, chk: number) {
  console.log(`${name}\t${(performance.now() - t0).toFixed(3)}\t${chk >>> 0}`);
}

const op = process.argv[3];
let x = 1;
let acc = 0;

if (op === "hmap_put" || op === "hmap_get") {
  let t0 = performance.now();
  const m = new Map<number, number>();
  for (let i = 0; i < N; i++) {
    x = lcg(x);
    m.set(x, i);
  }
  if (op === "hmap_put") {
    lap("hmap_put", t0, m.size);
  } else {
    t0 = performance.now();
    x = 1;
    acc = 0;
    for (let i = 0; i < N; i++) {
      x = lcg(x);
      acc = (acc + (m.get(x) ?? 0)) >>> 0;
    }
    lap("hmap_get", t0, acc);
  }
}

if (op === "vec_push" || op === "vec_get") {
  let t0 = performance.now();
  const v: number[] = [];
  for (let i = 0; i < N; i++) v.push(i);
  if (op === "vec_push") {
    lap("vec_push", t0, v.length);
  } else {
    t0 = performance.now();
    x = 1;
    acc = 0;
    for (let i = 0; i < N; i++) {
      x = lcg(x);
      acc = (acc + v[x >>> (32 - L)]) >>> 0;
    }
    lap("vec_get", t0, acc);
  }
}

if (op === "deque_push" || op === "deque_pop") {
  let t0 = performance.now();
  const deque = new Deque<number>();
  for (let i = 0; i < N; i++) deque.pushBack(i);
  if (op === "deque_push") {
    lap("deque_push", t0, deque.size());
  } else {
    t0 = performance.now();
    acc = 0;
    for (let i = 0; i < N / 2; i++) acc = (Math.imul(acc, 31) + deque.popFront()!) >>> 0;
    for (let i = 0; i < N / 2; i++) acc = (Math.imul(acc, 31) + deque.popBack()!) >>> 0;
    lap("deque_pop", t0, acc);
  }
}

if (op === "heap_push" || op === "heap_pop") {
  let t0 = performance.now();
  const heap = new PriorityQueue<number>([], (a, b) => a - b);
  x = 1;
  for (let i = 0; i < N; i++) {
    x = lcg(x);
    heap.push(x);
  }
  if (op === "heap_push") {
    lap("heap_push", t0, heap.size());
  } else {
    t0 = performance.now();
    acc = 0;
    for (let i = 0; i < N; i++) acc = (Math.imul(acc, 31) + heap.pop()!) >>> 0;
    lap("heap_pop", t0, acc);
  }
}

if (op === "omap_put" || op === "omap_get") {
  let t0 = performance.now();
  const ordered = new OrderedMap<number, number>();
  x = 1;
  for (let i = 0; i < N; i++) {
    x = lcg(x);
    ordered.setElement(x, i);
  }
  if (op === "omap_put") {
    lap("omap_put", t0, ordered.size());
  } else {
    t0 = performance.now();
    x = 1;
    acc = 0;
    for (let i = 0; i < N; i++) {
      x = lcg(x);
      acc = (acc + (ordered.getElementByKey(x) ?? 0)) >>> 0;
    }
    lap("omap_get", t0, acc);
  }
}
