import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-learn-proof.bend as Capture
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as Keys
import ./dfa-column-proof.bend as Col
import ./dfa-learn-proof.bend as Learn
import ./dfa-table-proof.bend as Table
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Machine is Data:
  Machine{prog: R.Trie<R.Inst>, fuel: Nat, slots: Nat, any: Bool}

def learned(env: Machine, +key: R.Sk, +c: U32) -> R.Lr:
  Machine{prog, fuel, slots, any} = env
  Capture.from.key(key, c, prog, fuel, slots, any)

def value(+env: Machine, +key: R.Sk, +row: U32, +c: U32, +dst: U32) -> R.Tr:
  Cell.entry.of(learned(env, key, c), key, row, dst)

def Target(+rows: T.Tree<R.Sk>, +n: U32, +env: Machine, +key: R.Sk, +c: U32, +dst: U32) -> Data:
  Learn.LiveCell(U32.is_ne(dst, R.seed.id()), rows, U32.to_nat(n), Capture.key(learned(env, key, c)), dst)

def Hot(+tr: R.Tr, +rows: T.Tree<R.Sk>, +n: U32, +env: Machine, +row: U32, +c: U32) -> Data:
  +key = T.read(R.Sk, rows, row)
  +Sigma<N.lt(U32.to_nat(row), U32.to_nat(n)), _ => +Sigma<U32, dst =>
    +Sigma<{value(env, key, row, c, dst) == tr : R.Tr}, _ => Target(rows, n, env, key, c, dst)>>>

def Entry(tr: R.Tr, +rows: T.Tree<R.Sk>, +n: U32, +env: Machine, +row: U32, +c: U32) -> Data:
  match tr:
    case R.TrNo{}:
      Unit
    case R.TrSame{}:
      Hot(R.TrSame{}, rows, n, env, row, c)
    case R.Tr{dst, hit, outs, fresh}:
      Hot(R.Tr{dst, hit, outs, fresh}, rows, n, env, row, c)

def read(+rows: T.Tree<R.Sk>, +n: U32, +tab: T.Tree<R.Tr>, +env: Machine, +row: U32, +c: U32) -> Data:
  Entry(T.read(R.Tr, tab, Col.offset(row, c)), rows, n, env, row, c)

def Cells(+rows: T.Tree<R.Sk>, +n: U32, +tab: T.Tree<R.Tr>, +d: Nat, +env: Machine) -> Type:
  @+row:U32 -> @+c:U32 -> N.lt(U32.to_nat(row), L.pow2(d)) -> N.lt(U32.to_nat(c), 128n) -> read(rows, n, tab, env, row, c)

def initial(+rows: T.Tree<R.Sk>, +n: U32, +d: Nat, +env: Machine) -> Cells(rows, n, A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), d, env):
  row => c => _ => _ =>
    (%Equal.sym(R.Tr, T.read(R.Tr, A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), Col.offset(row, c)), R.TrNo{},
      A.fill.read(R.Tr, Nat.add(d, 7n), R.TrNo{}, Col.offset(row, c))) : Entry(_, rows, n, env, row, c); Unit{})

def target.frame(live: Bool, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +k: R.Sk, +dst: U32,
    grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: Keys.ReadFrame(a, b, n), before: Learn.LiveCell(live, a, U32.to_nat(n), k, dst)) ->
    Learn.LiveCell(live, b, U32.to_nat(m), k, dst):
  match live:
    case False{}:
      Unit{}
    case True{}:
      Table.push.cell(a, b, n, m, k, dst, grow, frame, before)

def hot.frame(+tr: R.Tr, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +env: Machine, +row: U32, +c: U32,
    +grow: N.le(U32.to_nat(n), U32.to_nat(m)), +frame: Keys.ReadFrame(a, b, n), old: Hot(tr, a, n, env, row, c)) -> Hot(tr, b, m, env, row, c):
  (+from, (+dst, (exact, live))) = old
  +key = T.read(R.Sk, a, row)
  +z = T.read(R.Sk, b, row)
  %Equal.sym(R.Sk, z, key, Keys.frame.read(a, b, n, row, from, frame)) :
    +Sigma<N.lt(U32.to_nat(row), U32.to_nat(m)), _ => +Sigma<U32, dst0 =>
      +Sigma<{value(env, _, row, c, dst0) == tr : R.Tr}, _ => Target(b, m, env, _, c, dst0)>>>
  (N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), U32.to_nat(m), from, grow), (dst, (exact,
    target.frame(U32.is_ne(dst, R.seed.id()), a, b, n, m, Capture.key(learned(env, key, c)), dst, grow, frame, live))))

def entry.frame(tr: R.Tr, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +env: Machine, +row: U32, +c: U32,
    grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: Keys.ReadFrame(a, b, n), old: Entry(tr, a, n, env, row, c)) -> Entry(tr, b, m, env, row, c):
  match tr:
    case R.TrNo{}:
      Unit{}
    case R.TrSame{}:
      hot.frame(R.TrSame{}, a, b, n, m, env, row, c, grow, frame, old)
    case R.Tr{dst, hit, ops, fresh}:
      hot.frame(R.Tr{dst, hit, ops, fresh}, a, b, n, m, env, row, c, grow, frame, old)

def known(tr: R.Tr, +rows: T.Tree<R.Sk>, +n: U32, +env: Machine, +row: U32, +c: U32, hot: Hot(tr, rows, n, env, row, c)) ->
    Entry(tr, rows, n, env, row, c):
  match tr:
    case R.TrNo{}:
      Unit{}
    case R.TrSame{}:
      hot
    case R.Tr{_, _, _, _}:
      hot

def fresh(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +env: Machine, +row: U32, +c: U32, +dst: U32,
    +source: N.lt(U32.to_nat(row), U32.to_nat(n)), grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: Keys.ReadFrame(a, b, n),
    live: Target(b, m, env, T.read(R.Sk, a, row), c, dst)) -> Entry(value(env, T.read(R.Sk, a, row), row, c, dst), b, m, env, row, c):
  +k = T.read(R.Sk, a, row)
  +tr = value(env, k, row, c, dst)
  +z = T.read(R.Sk, b, row)
  known(tr, b, m, env, row, c,
    (%Equal.sym(R.Sk, z, k, Keys.frame.read(a, b, n, row, source, frame)) :
      +Sigma<N.lt(U32.to_nat(row), U32.to_nat(m)), _ => +Sigma<U32, dst0 =>
        +Sigma<{value(env, _, row, c, dst0) == tr : R.Tr}, _ => Target(b, m, env, _, c, dst0)>>>
      (N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), U32.to_nat(m), source, grow), (dst, ({==}, live)))))

def position(+rows: T.Tree<R.Sk>, +n: U32, +env: Machine, +i: U32, +c: U32, +j: U32, +y: U32, +tr: R.Tr,
    exact: {i == j : U32} & {c == y : U32}, e: Entry(tr, rows, n, env, i, c)) -> Entry(tr, rows, n, env, j, y):
  (row, col) = exact
  %row : Entry(tr, rows, n, env, _, y)
  %col : Entry(tr, rows, n, env, i, _)
  e

def replaced(+tab: T.Tree<R.Tr>, +a: T.Tree<R.Sk>, +env: Machine, +i: U32, +c: U32, +dst: U32) -> T.Tree<R.Tr>:
  A.put(R.Tr, tab, Col.offset(i, c), value(env, T.read(R.Sk, a, i), i, c, dst))

def store.at(same: Bool, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +tab: T.Tree<R.Tr>, +d: Nat,
    +env: Machine, +i: U32, +c: U32, +dst: U32, +j: U32, +y: U32, shape: A.Shape(R.Tr, Nat.add(d, 7n), tab),
    +dep: N.lt(Nat.add(d, 7n), 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d)), +hc: N.lt(U32.to_nat(c), 128n),
    +hj: N.lt(U32.to_nat(j), L.pow2(d)), +hy: N.lt(U32.to_nat(y), 128n), e: {U32.is_eq(Col.offset(i, c), Col.offset(j, y)) == same : Bool},
    grow: N.le(U32.to_nat(n), U32.to_nat(m)), frame: Keys.ReadFrame(a, b, n), old: read(a, n, tab, env, j, y),
    new: Entry(value(env, T.read(R.Sk, a, i), i, c, dst), b, m, env, i, c)) ->
    read(b, m, replaced(tab, a, env, i, c, dst), env, j, y):
  match same:
    case True{}:
      +u = Col.offset(i, c)
      +v = Col.offset(j, y)
      +tr = value(env, T.read(R.Sk, a, i), i, c, dst)
      +next = A.put(R.Tr, tab, u, tr)
      +address = Word.eq.word(u, v, e)
      %address : Entry(T.read(R.Tr, next, _), b, m, env, j, y)
      %Equal.sym(R.Tr, T.read(R.Tr, next, u), tr, A.put.same(R.Tr, tab, u, tr)) : Entry(_, b, m, env, j, y)
      position(b, m, env, i, c, j, y, tr, Col.offset.split(i, c, j, y, d, dep, hi, hj, hc, hy, address), new)
    case False{}:
      +u = Col.offset(i, c)
      +v = Col.offset(j, y)
      +tr = value(env, T.read(R.Sk, a, i), i, c, dst)
      +r = T.read(R.Tr, replaced(tab, a, env, i, c, dst), v)
      +q = T.read(R.Tr, tab, v)
      %Equal.sym(R.Tr, r, q, A.put.other(R.Tr, Nat.add(d, 7n), tab, u, v, tr, shape, dep,
        Col.offset.fit(i, c, d, dep, hi, hc), Col.offset.fit(j, y, d, dep, hj, hy), e)) : Entry(_, b, m, env, j, y)
      entry.frame(q, a, b, n, m, env, j, y, grow, frame, old)

def store(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +tab: T.Tree<R.Tr>, +d: Nat, +env: Machine,
    +i: U32, +c: U32, +dst: U32, shape: A.Shape(R.Tr, Nat.add(d, 7n), tab), dep: N.lt(Nat.add(d, 7n), 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hc: N.lt(U32.to_nat(c), 128n), source: N.lt(U32.to_nat(i), U32.to_nat(n)),
    +grow: N.le(U32.to_nat(n), U32.to_nat(m)), +frame: Keys.ReadFrame(a, b, n), old: Cells(a, n, tab, d, env),
    live: Target(b, m, env, T.read(R.Sk, a, i), c, dst)) ->
    Cells(b, m, replaced(tab, a, env, i, c, dst), d, env):
  +new = fresh(a, b, n, m, env, i, c, dst, source, grow, frame, live)
  j => y => +hj => +hy =>
    store.at(U32.is_eq(Col.offset(i, c), Col.offset(j, y)), a, b, n, m, tab, d, env, i, c, dst, j, y, shape, dep,
      hi, hc, hj, hy, {==}, grow, frame, old(j, y, hj, hy), new)

def grow(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +m: U32, +tab: T.Tree<R.Tr>, +d: Nat, +env: Machine,
    count: N.le(U32.to_nat(n), U32.to_nat(m)), frame: Keys.ReadFrame(a, b, n), old: Cells(a, n, tab, d, env)) ->
    Cells(b, m, tab, d, env):
  row => c => hr => hc =>
    entry.frame(T.read(R.Tr, tab, Col.offset(row, c)), a, b, n, m, env, row, c, count, frame, old(row, c, hr, hc))

type Snapshot is Data:
  Snapshot{rows: T.Tree<R.Sk>, tab: T.Tree<R.Tr>, n: U32}

type History is Data:
  Cold{}
  Grew{prev: History, old: Snapshot}
  Wrote{prev: History, old: Snapshot, row: U32, c: U32, dst: U32}

def Points(s: Snapshot, +d: Nat, +env: Machine) -> Type:
  Snapshot{rows, tab, n} = s
  Cells(rows, n, tab, d, env)

def Frame(old: Snapshot, next: Snapshot) -> Data:
  Snapshot{a, _, +n} = old
  Snapshot{b, _, +m} = next
  +Sigma<N.le(U32.to_nat(n), U32.to_nat(m)), _ => Keys.ReadFrame(a, b, n)>

def Kept(old: Snapshot, next: Snapshot) -> Data:
  Snapshot{_, tab, _} = old
  Snapshot{_, new, _} = next
  {new == tab : T.Tree<R.Tr>}

def Written(old: Snapshot, next: Snapshot, +d: Nat, +env: Machine, +row: U32, +c: U32, +dst: U32) -> Data:
  Snapshot{+a, +tab, +n} = old
  Snapshot{b, t, m} = next
  +Sigma<{t == replaced(tab, a, env, row, c, dst) : T.Tree<R.Tr>}, _ =>
    +Sigma<A.Shape(R.Tr, Nat.add(d, 7n), tab), _ =>
    +Sigma<N.lt(U32.to_nat(row), L.pow2(d)), _ => +Sigma<N.lt(U32.to_nat(c), 128n), _ =>
    +Sigma<N.lt(U32.to_nat(row), U32.to_nat(n)), _ => Target(b, m, env, T.read(R.Sk, a, row), c, dst)>>>>>

def Sound(hist: History, +s: Snapshot, +d: Nat, +env: Machine) -> Data:
  match hist:
    case Cold{}:
      Snapshot{_, t, _} = s
      {t == A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}) : T.Tree<R.Tr>}
    case Grew{+prev, +old}:
      +Sigma<Sound(prev, old, d, env), _ => +Sigma<Frame(old, s), _ => Kept(old, s)>>
    case Wrote{+prev, +old, row, c, dst}:
      +Sigma<Sound(prev, old, d, env), _ => +Sigma<Frame(old, s), _ => Written(old, s, d, env, row, c, dst)>>

def preserve(old: Snapshot, next: Snapshot, +d: Nat, +env: Machine, fr: Frame(old, next), keep: Kept(old, next), points: Points(old, d, env)) ->
    Points(next, d, env):
  Snapshot{+a, +t, +n} = old
  Snapshot{+b, +t2, +m} = next
  (count, frame) = fr
  %Equal.sym(T.Tree<R.Tr>, t2, t, keep) : Cells(b, m, _, d, env)
  grow(a, b, n, m, t, d, env, count, frame, points)

def written(old: Snapshot, next: Snapshot, +d: Nat, +env: Machine, +row: U32, +c: U32, +dst: U32, dep: N.lt(Nat.add(d, 7n), 32n),
    fr: Frame(old, next), proof: Written(old, next, d, env, row, c, dst), points: Points(old, d, env)) -> Points(next, d, env):
  Snapshot{+a, +t, +n} = old
  Snapshot{+b, +t2, +m} = next
  (count, frame) = fr
  (exact, (shape, (r, (byte, (source, live))))) = proof
  %Equal.sym(T.Tree<R.Tr>, t2, replaced(t, a, env, row, c, dst), exact) : Cells(b, m, _, d, env)
  store(a, b, n, m, t, d, env, row, c, dst, shape, dep, r, byte, source, count, frame, points, live)

# Keep the history as copyable evidence, so a lookup and the next cached
# round can both use it without copying the affine production table.
def points(hist: History, +s: Snapshot, +d: Nat, +env: Machine, +dep: N.lt(Nat.add(d, 7n), 32n), proof: Sound(hist, s, d, env)) ->
    Points(s, d, env):
  match hist:
    case Cold{}:
      Snapshot{+a, +t, +n} = s
      %Equal.sym(T.Tree<R.Tr>, t, A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), proof) : Cells(a, n, _, d, env)
      initial(a, n, d, env)
    case Grew{prev, +old}:
      (earlier, (frame, kept)) = proof
      preserve(old, s, d, env, frame, kept, points(prev, old, d, env, dep, earlier))
    case Wrote{prev, +old, row, c, dst}:
      (earlier, (frame, write)) = proof
      written(old, s, d, env, row, c, dst, dep, frame, write, points(prev, old, d, env, dep, earlier))

def lookup(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +d: Nat, +env: Machine, +row: U32, +c: U32,
    fit: N.lt(U32.to_nat(row), L.pow2(d)), ascii: N.lt(U32.to_nat(c), 128n), cells: Cells(rows, n, tab, d, env)) ->
    &tr: R.Tr -> {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), tr) : Array<R.Tr> & R.Tr} &
      Entry(tr, rows, n, env, row, c):
  +i = Col.offset(row, c)
  +tr = T.read(R.Tr, tab, i)
  (tr, (Equal.sym(Array<R.Tr> & R.Tr, (T.reify(R.Tr, tab), tr), Array.get(R.Tr, T.reify(R.Tr, tab), i), T.tree_get(R.Tr, tab, i)),
    cells(row, c, fit, ascii)))
