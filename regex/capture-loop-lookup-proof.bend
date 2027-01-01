import Base
import ./regex.bend as R
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-qa-dispatch-proof.bend as Pick
import ./dfa-column-proof.bend as Col
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def both(a: Bool, b: Bool, on: {(a && b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool}, B.false_ne_true()(on))
    case True{}:
      ({==}, on)

def first(+a: Bool, +b: Bool, pair: {a == True{} : Bool} & {b == True{} : Bool}) -> {a == True{} : Bool}:
  (left, _) = pair
  left

def apply.columns(+a: Bool, +b: Bool, -A: Type, pair: {a == True{} : Bool} & {b == True{} : Bool},
    use: ({a == True{} : Bool} -> {b == True{} : Bool} -> A)) -> A:
  (left, right) = pair
  use(left, right)

def columns(+c: U32, +row: U32, +cap: U32, +d: U32, +w: U32, -A: Type,
    on: {Pick.test(c, row, cap, R.Dc{d, w}) == True{} : Bool},
    use: ({U32.is_lt(c, 128) == True{} : Bool} -> {U32.is_lt(row, cap) == True{} : Bool} -> A)) -> A:
  +byte = U32.is_lt(c, 128)
  +inside = U32.is_lt(row, cap)
  apply.columns(byte, inside, A, both(byte, inside, first(byte && inside, True{}, both(byte && inside, True{}, on))), use)

def Read(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32, +room: Nat) -> Type:
  &tr:R.Tr -> {T.read(R.Tr, tab, Col.offset(row, c)) == tr : R.Tr} &
    {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), tr) : Array<R.Tr> & R.Tr} &
    Cache.Entry(tr, rows, n, env, row, c) & Capacity.Fits(tr, room)

def read(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +env: Cache.Machine, +row: U32, +c: U32,
    +d: Nat, +cap: U32, +room: Nat, +dep: N.lt(Nat.add(d, 7n), 32n), capFit: N.le(U32.to_nat(cap), L.pow2(d)),
    inside: {U32.is_lt(row, cap) == True{} : Bool}, byte: {U32.is_lt(c, 128) == True{} : Bool},
    +sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, d, env), reserve: Capacity.Reserves(hist, env, room)) ->
    Read(rows, tab, n, env, row, c, room):
  +snap = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +j = Col.offset(row, c)
  +rowFit = N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(cap), L.pow2(d), Word.lt.nat(row, cap, inside), capFit)
  +ascii = Word.lt.nat(c, 128, byte)
  +tr = T.read(R.Tr, tab, j)
  (tr, ({==}, (Equal.sym(Array<R.Tr> & R.Tr, (T.reify(R.Tr, tab), tr), Array.get(R.Tr, T.reify(R.Tr, tab), j), T.tree_get(R.Tr, tab, j)),
    (Cache.points(hist, snap, d, env, dep, sound)(row, c, rowFit, ascii),
      Capacity.lookup(hist, snap, d, env, j, room, dep, Col.offset.fit(row, c, d, dep, rowFit, ascii), sound, reserve)))))

def apply(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32, +room: Nat, -Answer: Type,
    result: Read(rows, tab, n, env, row, c, room),
    use: (@+tr:R.Tr -> {T.read(R.Tr, tab, Col.offset(row, c)) == tr : R.Tr} ->
      {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), tr) : Array<R.Tr> & R.Tr} ->
      Cache.Entry(tr, rows, n, env, row, c) -> Capacity.Fits(tr, room) -> Answer)) -> Answer:
  (+tr, (eq, (array, (entry, fits)))) = result
  use(tr, eq, array, entry, fits)
