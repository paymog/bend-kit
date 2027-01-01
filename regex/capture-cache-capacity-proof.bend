import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-origin-proof.bend as Origin
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Fits(tr: R.Tr, +cap: Nat) -> Data:
  match tr:
    case R.TrNo{}:
      Unit
    case R.TrSame{}:
      Unit
    case R.Tr{_, _, outs, _}:
      N.le(List.length(&2, R.Op, outs), cap)

def output(same: Bool, +dst: U32, +hit: U32, +outs: List<&2, R.Op>, +fresh: Bool, +cap: Nat,
    fit: N.le(List.length(&2, R.Op, outs), cap)) -> Fits(R.tr.of(same, dst, hit, outs, fresh), cap):
  match same:
    case True{}:
      Unit{}
    case False{}:
      fit

def learned(lr: R.Lr, +key: R.Sk, +row: U32, +dst: U32, +cap: Nat,
    fit: N.le(List.length(&2, R.Op, Origin.ops(lr)), cap)) -> Fits(Cell.entry.of(lr, key, row, dst), cap):
  R.Lr{+hit, +ops, +next, +fresh} = lr
  output(Cell.flag(R.Lr{hit, ops, next, fresh}, key, row, dst), dst, hit, ops, fresh, cap, fit)

def normal(lr: R.Lr, +dst: U32, +cap: Nat, fit: Fits(Hit.normal(lr, dst), cap)) ->
    N.le(List.length(&2, R.Op, Origin.ops(lr)), cap):
  R.Lr{_, _, _, _} = lr
  fit

def replay(+env: Cache.Machine, +st: R.Vm, +sk: R.Sk, +row: U32, +c: U32, +dst: U32,
    +j: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, +cap: Nat, name: {R.vm.key(st) == sk : R.Sk},
    eq: {Cache.value(env, sk, row, c, dst) == R.Tr{j, hit, ops, fresh} : R.Tr}, room: Fits(R.Tr{j, hit, ops, fresh}, cap)) ->
    N.le(List.length(&2, R.Op, Origin.ops(Round.real.learn(env, st, c))), cap):
  +lr = Round.real.learn(env, st, c)
  fit : Fits(Hit.normal(lr, dst), cap) =
    (%Equal.sym(R.Tr, Hit.normal(lr, dst), R.Tr{j, hit, ops, fresh},
      Hit.real.normal(env, st, sk, row, c, dst, j, hit, ops, fresh, name, eq)) : Fits(_, cap); room)
  normal(lr, dst, cap, fit)

def wider(tr: R.Tr, +min: Nat, +cap: Nat, order: N.le(min, cap), fit: Fits(tr, min)) -> Fits(tr, cap):
  match tr:
    case R.TrNo{}:
      Unit{}
    case R.TrSame{}:
      Unit{}
    case R.Tr{_, _, +outs, _}:
      N.le_trans(List.length(&2, R.Op, outs), min, cap, fit, order)

def written(s: Cache.Snapshot, +env: Cache.Machine, +row: U32, +c: U32, +dst: U32) -> R.Tr:
  Cache.Snapshot{rows, _, _} = s
  Cache.value(env, T.read(R.Sk, rows, row), row, c, dst)

# Every potentially replayable table cell was stored with sufficient room.
# Capacity only grows, so past writes need no new bound on their outputs.
def Reserves(hist: Cache.History, +env: Cache.Machine, +cap: Nat) -> Data:
  match hist:
    case Cache.Cold{}:
      Unit
    case Cache.Grew{prev, _}:
      Reserves(prev, env, cap)
    case Cache.Wrote{prev, old, row, c, dst}:
      +Sigma<Reserves(prev, env, cap), _ => Fits(written(old, env, row, c, dst), cap)>

def widen(hist: Cache.History, +env: Cache.Machine, +min: Nat, +cap: Nat, +order: N.le(min, cap), fit: Reserves(hist, env, min)) ->
    Reserves(hist, env, cap):
  match hist:
    case Cache.Cold{}:
      Unit{}
    case Cache.Grew{prev, _}:
      widen(prev, env, min, cap, order, fit)
    case Cache.Wrote{prev, old, row, c, dst}:
      (earlier, recent) = fit
      (widen(prev, env, min, cap, order, earlier), wider(written(old, env, row, c, dst), min, cap, order, recent))

def stored(same: Bool, +tab: T.Tree<R.Tr>, +d: Nat, +i: U32, +j: U32, +v: R.Tr, +cap: Nat,
    flag: {U32.is_eq(i, j) == same : Bool}, shape: A.Shape(R.Tr, d, tab), dep: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), before: Fits(T.read(R.Tr, tab, j), cap), after: Fits(v, cap)) ->
    Fits(T.read(R.Tr, A.put(R.Tr, tab, i, v), j), cap):
  match same:
    case True{}:
      %Word.eq.word(i, j, flag) : Fits(T.read(R.Tr, A.put(R.Tr, tab, i, v), _), cap)
      %Equal.sym(R.Tr, T.read(R.Tr, A.put(R.Tr, tab, i, v), i), v, A.put.same(R.Tr, tab, i, v)) : Fits(_, cap)
      after
    case False{}:
      %Equal.sym(R.Tr, T.read(R.Tr, A.put(R.Tr, tab, i, v), j), T.read(R.Tr, tab, j),
        A.put.other(R.Tr, d, tab, i, j, v, shape, dep, hi, hj, flag)) : Fits(_, cap)
      before

def table(s: Cache.Snapshot) -> T.Tree<R.Tr>:
  Cache.Snapshot{_, tab, _} = s
  tab

def cold(s: Cache.Snapshot, +d: Nat, +env: Cache.Machine, sound: Cache.Sound(Cache.Cold{}, s, d, env)) ->
    {table(s) == A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}) : T.Tree<R.Tr>}:
  Cache.Snapshot{_, _, _} = s
  sound

def kept(old: Cache.Snapshot, next: Cache.Snapshot, stay: Cache.Kept(old, next)) ->
    {table(next) == table(old) : T.Tree<R.Tr>}:
  Cache.Snapshot{_, _, _} = old
  Cache.Snapshot{_, _, _} = next
  stay

def look.wrote(old: Cache.Snapshot, next: Cache.Snapshot, +d: Nat, +env: Cache.Machine, +row: U32, +c: U32, +dst: U32,
    +j: U32, +cap: Nat, +dep: N.lt(Nat.add(d, 7n), 32n), hj: N.lt(U32.to_nat(j), L.pow2(Nat.add(d, 7n))),
    proof: Cache.Written(old, next, d, env, row, c, dst), before: Fits(T.read(R.Tr, table(old), j), cap),
    after: Fits(written(old, env, row, c, dst), cap)) -> Fits(T.read(R.Tr, table(next), j), cap):
  Cache.Snapshot{+a, +tab, _} = old
  Cache.Snapshot{_, +new, _} = next
  (exact, (shape, (r, (byte, _)))) = proof
  +i = Col.offset(row, c)
  +v = Cache.value(env, T.read(R.Sk, a, row), row, c, dst)
  %Equal.sym(T.Tree<R.Tr>, new, Cache.replaced(tab, a, env, row, c, dst), exact) : Fits(T.read(R.Tr, _, j), cap)
  stored(U32.is_eq(i, j), tab, Nat.add(d, 7n), i, j, v, cap, {==}, shape, dep, Col.offset.fit(row, c, d, dep, r, byte), hj, before, after)

def lookup(hist: Cache.History, +s: Cache.Snapshot, +d: Nat, +env: Cache.Machine, +j: U32, +cap: Nat,
    +dep: N.lt(Nat.add(d, 7n), 32n), +hj: N.lt(U32.to_nat(j), L.pow2(Nat.add(d, 7n))),
    sound: Cache.Sound(hist, s, d, env), fit: Reserves(hist, env, cap)) -> Fits(T.read(R.Tr, table(s), j), cap):
  match hist:
    case Cache.Cold{}:
      +buf = A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{})
      %Equal.sym(T.Tree<R.Tr>, table(s), buf, cold(s, d, env, sound)) : Fits(T.read(R.Tr, _, j), cap)
      %Equal.sym(R.Tr, T.read(R.Tr, buf, j), R.TrNo{}, A.fill.read(R.Tr, Nat.add(d, 7n), R.TrNo{}, j)) : Fits(_, cap)
      Unit{}
    case Cache.Grew{prev, +old}:
      (earlier, (_, exact)) = sound
      %Equal.sym(T.Tree<R.Tr>, table(s), table(old), kept(old, s, exact)) : Fits(T.read(R.Tr, _, j), cap)
      lookup(prev, old, d, env, j, cap, dep, hj, earlier, fit)
    case Cache.Wrote{prev, +old, +row, +c, +dst}:
      (earlier, (_, update)) = sound
      (reserve, new) = fit
      look.wrote(old, s, d, env, row, c, dst, j, cap, dep, hj, update,
        lookup(prev, old, d, env, j, cap, dep, hj, earlier, reserve), new)
