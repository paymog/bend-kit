import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as C
import ./dfa-learn-proof.bend as Learn
import ./dfa-column-proof.bend as Col
import ../lemmas/array.bend as T
import ../bits/array-proof.bend as Bounds
import ./dfa-count-proof.bend as Count
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Edge is Data:
  Cold{}
  Accept{}
  Step{dst: U32}

def word(edge: Edge) -> U32:
  match edge:
    case Cold{}:
      0
    case Accept{}:
      1
    case Step{+dst}:
      (dst + 2 : U32)

# Only populated rows can contain cached entries; a step additionally names a
# populated destination with the key of the uncached transition.
def Means(edge: Edge, +a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32) -> Data:
  match edge:
    case Cold{}:
      Unit
    case Accept{}:
      +Sigma<N.lt(U32.to_nat(row), U32.to_nat(n)), _ => {R.dt.hit(step) == True{} : Bool}>
    case Step{+dst}:
      +Sigma<N.lt(U32.to_nat(row), U32.to_nat(n)), _ =>
      +Sigma<{R.dt.hit(step) == False{} : Bool}, _ => C.Cell(a, U32.to_nat(n), Learn.target(step, wb, c), dst)>>

def Entry(+a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32, +e: U32) -> Data:
  +Sigma<Edge, edge => +Sigma<{word(edge) == e : U32}, _ => Means(edge, a, n, row, step, wb, c)>>

def Table(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Type:
  @+row:U32 -> @+c:U32 -> N.lt(U32.to_nat(row), L.pow2(d)) -> N.lt(U32.to_nat(c), 128n) ->
    Entry(a, n, row, R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}}), wb, c, T.read(U32, tab, Col.offset(row, c)))

def initial(+a: T.Tree<R.Sk>, +d: Nat, +dt: Nat, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) ->
    Table(a, A.fill(U32, dt, 0), d, n, prog, fuel, wb):
  row => c => hr => hc =>
    (Cold{}, (Equal.sym(U32, T.read(U32, A.fill(U32, dt, 0), Col.offset(row, c)), 0, A.fill.read(U32, dt, 0, Col.offset(row, c))), Unit{}))

# Read the real affine array at the same address covered by the invariant.
def read(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +row: U32, +c: U32, hr: N.lt(U32.to_nat(row), L.pow2(d)), hc: N.lt(U32.to_nat(c), 128n),
    table: Table(a, tab, d, n, prog, fuel, wb)) ->
    &e: U32 ->
    {Array.get(U32, T.reify(U32, tab), Col.offset(row, c)) == (T.reify(U32, tab), e) : Array<U32> & U32} &
    Entry(a, n, row, R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}}), wb, c, e):
  +idx = Col.offset(row, c)
  (T.read(U32, tab, idx),
    (Equal.sym(Array<U32> & U32, (T.reify(U32, tab), T.read(U32, tab, idx)), Array.get(U32, T.reify(U32, tab), idx), T.tree_get(U32, tab, idx)),
     table(row, c, hr, hc)))


def push.cell(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +k: R.Sk, +dst: U32,
    +grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: C.ReadFrame(a, b, n), old: C.Cell(a, U32.to_nat(n), k, dst)) ->
    C.Cell(b, U32.to_nat(m), k, dst):
  (below, key) = old
  +bound = C.slot.old(dst, n, below)
  (C.slot.next(dst, U32.to_nat(m), L.u32_to_nat_lt(m), N.lt_of_lt_of_le(U32.to_nat(dst), U32.to_nat(n), U32.to_nat(m), bound, grow)),
    Equal.trans(R.Sk, T.read(R.Sk, b, dst), T.read(R.Sk, a, dst), k, C.frame.read(a, b, n, dst, bound, frame), key))

def advance.meaning(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +row: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +c: U32, +wb: Bool, edge: Edge, +grow: N.le(U32.to_nat(n), U32.to_nat(m)), +frame: C.ReadFrame(a, b, n),
    old: Means(edge, a, n, row, R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}}), wb, c)) ->
    Means(edge, b, m, row, R.dfa.go(prog, fuel, T.read(R.Sk, b, row), Some{Chr{c}}), wb, c):
  match edge:
    case Cold{}:
      Unit{}
    case Accept{}:
      (+hr, yes) = old
      +read = C.frame.read(a, b, n, row, hr, frame)
      (N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), U32.to_nat(m), hr, grow),
        (%Equal.sym(R.Sk, T.read(R.Sk, b, row), T.read(R.Sk, a, row), read) : {R.dt.hit(R.dfa.go(prog, fuel, _, Some{Chr{c}})) == True{} : Bool}; yes))
    case Step{+dst}:
      (+hr, (no, next)) = old
      +read = C.frame.read(a, b, n, row, hr, frame)
      +step = R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}})
      (N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), U32.to_nat(m), hr, grow),
        ((%Equal.sym(R.Sk, T.read(R.Sk, b, row), T.read(R.Sk, a, row), read) : {R.dt.hit(R.dfa.go(prog, fuel, _, Some{Chr{c}})) == False{} : Bool}; no),
         (%Equal.sym(R.Sk, T.read(R.Sk, b, row), T.read(R.Sk, a, row), read) : C.Cell(b, U32.to_nat(m), Learn.target(R.dfa.go(prog, fuel, _, Some{Chr{c}}), wb, c), dst);
           push.cell(a, b, n, m, Learn.target(step, wb, c), dst, grow, frame, next))))

def advance.entry(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +row: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +c: U32, +wb: Bool, +e: U32, grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: C.ReadFrame(a, b, n),
    old: Entry(a, n, row, R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}}), wb, c, e)) ->
    Entry(b, m, row, R.dfa.go(prog, fuel, T.read(R.Sk, b, row), Some{Chr{c}}), wb, c, e):
  (+edge, (same, meaning)) = old
  (edge, (same, advance.meaning(a, b, n, m, row, prog, fuel, c, wb, edge, grow, frame, meaning)))

def fresh.entry(+hit: Bool, none: Bool, +a: T.Tree<R.Sk>, +n: U32, +row: U32, +dst: U32, +step: R.Dt, +wb: Bool, +c: U32,
    hr: N.lt(U32.to_nat(row), U32.to_nat(n)), actual: {R.dt.hit(step) == hit : Bool},
    live: Learn.LiveCell(Bool.not(none), a, U32.to_nat(n), Learn.target(step, wb, c), dst)) ->
    Entry(a, n, row, step, wb, c, Bool.pick(U32, hit, 1, Bool.pick(U32, none, 0, (dst + 2 : U32)))):
  match hit none:
    case True{} _:
      (Accept{}, ({==}, (hr, actual)))
    case False{} True{}:
      (Cold{}, ({==}, Unit{}))
    case False{} False{}:
      (Step{dst}, ({==}, (hr, (actual, live))))

def learned.entry(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +row: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +c: U32, +wb: Bool, +dst: U32, +hr: N.lt(U32.to_nat(row), U32.to_nat(n)), grow: N.le(U32.to_nat(n), U32.to_nat(m)),
    frame: C.ReadFrame(a, b, n),
    live: Learn.LiveCell(U32.is_ne(dst, R.seed.id()), b, U32.to_nat(m),
      Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}}), wb, c), dst)) ->
    Entry(b, m, row, R.dfa.go(prog, fuel, T.read(R.Sk, b, row), Some{Chr{c}}), wb, c,
      R.dfa.entry(R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}})), dst)):
  +step = R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}})
  +eq = C.frame.read(a, b, n, row, hr, frame)
  %Equal.sym(R.Sk, T.read(R.Sk, b, row), T.read(R.Sk, a, row), eq) :
    Entry(b, m, row, R.dfa.go(prog, fuel, _, Some{Chr{c}}), wb, c, R.dfa.entry(R.dt.hit(step), dst))
  fresh.entry(R.dt.hit(step), U32.is_eq(dst, R.seed.id()), b, m, row, dst, step, wb, c,
    N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), U32.to_nat(m), hr, grow), {==}, live)

def entry.value(+a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32, +got: U32, +expected: U32,
    eq: {got == expected : U32}, entry: Entry(a, n, row, step, wb, c, expected)) -> Entry(a, n, row, step, wb, c, got):
  %Equal.sym(U32, got, expected, eq) : Entry(a, n, row, step, wb, c, _)
  entry

def entry.position(+a: T.Tree<R.Sk>, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +i: U32, +x: U32, +j: U32, +y: U32, +e: U32,
    same: {i == j : U32} & {x == y : U32},
    entry: Entry(a, n, i, R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x, e)) ->
    Entry(a, n, j, R.dfa.go(prog, fuel, T.read(R.Sk, a, j), Some{Chr{y}}), wb, y, e):
  (er, ec) = same
  %er : Entry(a, n, _, R.dfa.go(prog, fuel, T.read(R.Sk, a, _), Some{Chr{y}}), wb, y, e)
  %ec : Entry(a, n, i, R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{_}}), wb, _, e)
  entry

def update.ascii.at(same: Bool, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +j: U32, +y: U32, +e: U32,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), +dep: N.lt(Nat.add(d, 7n), 32n),
    +hi: N.lt(U32.to_nat(i), L.pow2(d)), +hx: N.lt(U32.to_nat(x), 128n),
    +hj: N.lt(U32.to_nat(j), L.pow2(d)), +hy: N.lt(U32.to_nat(y), 128n),
    eq: {U32.is_eq(Col.offset(i, x), Col.offset(j, y)) == same : Bool},
    grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: C.ReadFrame(a, b, n),
    old: Table(a, tab, d, n, prog, fuel, wb),
    fresh: Entry(b, m, i, R.dfa.go(prog, fuel, T.read(R.Sk, b, i), Some{Chr{x}}), wb, x, e)) ->
    Entry(b, m, j, R.dfa.go(prog, fuel, T.read(R.Sk, b, j), Some{Chr{y}}), wb, y,
      T.read(U32, A.put(U32, tab, Col.offset(i, x), e), Col.offset(j, y))):
  match same:
    case False{}:
      +u = Col.offset(i, x)
      +v = Col.offset(j, y)
      +next = A.put(U32, tab, u, e)
      +step = R.dfa.go(prog, fuel, T.read(R.Sk, b, j), Some{Chr{y}})
      entry.value(b, m, j, step, wb, y, T.read(U32, next, v), T.read(U32, tab, v),
        A.put.other(U32, Nat.add(d, 7n), tab, u, v, e, shape, dep,
          Col.offset.fit(i, x, d, dep, hi, hx), Col.offset.fit(j, y, d, dep, hj, hy), eq),
        advance.entry(a, b, n, m, j, prog, fuel, y, wb, T.read(U32, tab, v), grow, frame, old(j, y, hj, hy)))
    case True{}:
      +u = Col.offset(i, x)
      +v = Col.offset(j, y)
      +next = A.put(U32, tab, u, e)
      +step = R.dfa.go(prog, fuel, T.read(R.Sk, b, j), Some{Chr{y}})
      +address = U.eq.word(u, v, eq)
      entry.value(b, m, j, step, wb, y, T.read(U32, next, v), e,
        (%address : {T.read(U32, next, _) == e : U32}; A.put.same(U32, tab, u, e)),
        entry.position(b, m, prog, fuel, wb, i, x, j, y, e, Col.offset.split(i, x, j, y, d, dep, hi, hj, hx, hy, address), fresh))

def update.ascii(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +e: U32,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), dep: N.lt(Nat.add(d, 7n), 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hx: N.lt(U32.to_nat(x), 128n),
    grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: C.ReadFrame(a, b, n),
    old: Table(a, tab, d, n, prog, fuel, wb),
    fresh: Entry(b, m, i, R.dfa.go(prog, fuel, T.read(R.Sk, b, i), Some{Chr{x}}), wb, x, e)) ->
    Table(b, A.put(U32, tab, Col.offset(i, x), e), d, m, prog, fuel, wb):
  j => y => hj => hy =>
    update.ascii.at(U32.is_eq(Col.offset(i, x), Col.offset(j, y)), a, b, tab, d, n, m, prog, fuel, wb, i, x, j, y, e,
      shape, dep, hi, hx, hj, hy, {==}, grow, frame, old, fresh)

def update.wide(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: C.ReadFrame(a, b, n),
    old: Table(a, tab, d, n, prog, fuel, wb)) -> Table(b, tab, d, m, prog, fuel, wb):
  j => y => hj => hy =>
    advance.entry(a, b, n, m, j, prog, fuel, y, wb, T.read(U32, tab, Col.offset(j, y)), grow, frame, old(j, y, hj, hy))

def update.at(ascii: Bool, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +dst: U32, +hit: Bool,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), dep: N.lt(Nat.add(d, 7n), 32n),
    fit: N.lt(U32.to_nat(i), L.pow2(d)), +live: N.lt(U32.to_nat(i), U32.to_nat(n)),
    +grow: N.le(U32.to_nat(n), U32.to_nat(m)), +frame: C.ReadFrame(a, b, n), encoding: {U32.is_lt(x, 128) == ascii : Bool},
    old: Table(a, tab, d, n, prog, fuel, wb),
    fresh: Entry(b, m, i, R.dfa.go(prog, fuel, T.read(R.Sk, b, i), Some{Chr{x}}), wb, x, R.dfa.entry(hit, dst))) ->
    Table(b, Learn.table.set(ascii, tab, Col.offset(i, x), R.dfa.entry(hit, dst)), d, m, prog, fuel, wb):
  match ascii:
    case True{}:
      update.ascii(a, b, tab, d, n, m, prog, fuel, wb, i, x, R.dfa.entry(hit, dst), shape, dep,
        fit, Bounds.u32_lt_bound(x, 128, encoding), grow, frame, old, fresh)
    case False{}:
      update.wide(a, b, tab, d, n, m, prog, fuel, wb, grow, frame, old)

def PackedLearn(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +ik: R.Ik, +hit: Bool, -got: R.Dl) -> Type:
  &b: T.Tree<R.Sk> ->
  {Learn.observed(ik, hit, Col.offset(i, x), U32.is_lt(x, 128), tab, b) == got : R.Dl} &
  A.Shape(U32, Nat.add(d, 7n), Learn.table.set(U32.is_lt(x, 128), tab, Col.offset(i, x), R.dfa.entry(hit, R.ik.id(ik)))) &
  A.Shape(R.Sk, d, b) &
  C.Keys(b, U32.to_nat(R.ik.n(ik)), R.ik.keys(ik)) &
  Learn.LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)),
    Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x), R.ik.id(ik)) &
  C.ReadFrame(a, b, n) &
  Count.Count(n, R.ik.n(ik), cap) &
  Table(b, Learn.table.set(U32.is_lt(x, 128), tab, Col.offset(i, x), R.dfa.entry(hit, R.ik.id(ik))), d, R.ik.n(ik), prog, fuel, wb)

def preserve.table(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +dst: U32,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), dep: N.lt(Nat.add(d, 7n), 32n),
    fit: N.lt(U32.to_nat(i), L.pow2(d)), +live: N.lt(U32.to_nat(i), U32.to_nat(n)),
    +grow: N.le(U32.to_nat(n), U32.to_nat(m)), +frame: C.ReadFrame(a, b, n),
    old: Table(a, tab, d, n, prog, fuel, wb),
    at: Learn.LiveCell(U32.is_ne(dst, R.seed.id()), b, U32.to_nat(m),
      Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x), dst)) ->
    Table(b, Learn.table.set(U32.is_lt(x, 128), tab, Col.offset(i, x),
      R.dfa.entry(R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})), dst)), d, m, prog, fuel, wb):
  +step = R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})
  update.at(U32.is_lt(x, 128), a, b, tab, d, n, m, prog, fuel, wb, i, x, dst, R.dt.hit(step),
    shape, dep, fit, live, grow, frame, {==}, old,
    learned.entry(a, b, n, m, i, prog, fuel, x, wb, dst, live, grow, frame, at))

def preserve.pack(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +ik: R.Ik, -got: R.Dl,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), dep: N.lt(Nat.add(d, 7n), 32n),
    fit: N.lt(U32.to_nat(i), L.pow2(d)), +live: N.lt(U32.to_nat(i), U32.to_nat(n)), +counts: Count.Count(n, R.ik.n(ik), cap),
    old: Table(a, tab, d, n, prog, fuel, wb),
    learnt: Learn.Learned(a, d, tab, Nat.add(d, 7n), n, Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x), ik,
      R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})), U32.is_lt(x, 128), Col.offset(i, x), got)) ->
    PackedLearn(a, tab, d, n, cap, prog, fuel, wb, i, x, ik, R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})), got):
  (+grow, top) = counts
  (+b, rest) = learnt
  (eq, tsh, ssh, keys, +at, rawframe) = rest
  +frame : C.ReadFrame(a, b, n) = rawframe
  (b, eq, tsh, ssh, keys, at, frame, ({(grow, top) : Count.Count(n, R.ik.n(ik), cap)},
    preserve.table(a, b, tab, d, n, R.ik.n(ik), prog, fuel, wb, i, x, R.ik.id(ik), shape, dep, fit, live, grow, frame, old, at)))

# The production learn round preserves every ASCII entry, including on a
# cache hit, a full cache, or a wide character that does not write the table.
def preserve(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +i: U32, +x: U32, +keys: R.Trie<List<&2, R.Ix>>,
    +ta: A.Shape(U32, Nat.add(d, 7n), tab), sa: A.Shape(R.Sk, d, a),
    dep: N.lt(d, 32n), tdep: N.lt(Nat.add(d, 7n), 32n), +cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    +count: N.le(U32.to_nat(n), U32.to_nat(cap)), +live: N.lt(U32.to_nat(i), U32.to_nat(n)),
    index: C.Keys(a, U32.to_nat(n), keys), old: Table(a, tab, d, n, prog, fuel, wb)) ->
    PackedLearn(a, tab, d, n, cap, prog, fuel, wb, i, x,
      R.dfa.ik(R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})), keys, n, cap,
        Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x)),
      R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})),
      R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), i), T.reify(U32, tab), keys, n, i, x, prog, fuel, wb, cap)):
  +step = R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})
  +hit = R.dt.hit(step)
  +k = Learn.target(step, wb, x)
  +ik = R.dfa.ik(hit, keys, n, cap, k)
  +fit = N.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n), L.pow2(d), live,
    N.le_trans(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), count, cap.fit))
  -got = R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), i), T.reify(U32, tab), keys, n, i, x, prog, fuel, wb, cap)
  preserve.pack(a, tab, d, n, cap, prog, fuel, wb, i, x, ik, got, ta, tdep, fit, live, Count.count(hit, keys, n, k, cap, count), old,
    Learn.learn(a, d, tab, Nat.add(d, 7n), keys, n, i, x, prog, fuel, wb, cap, ta, sa, dep, cap.fit, index))
