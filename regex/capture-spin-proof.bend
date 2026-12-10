import Base
import ./regex.bend as R
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

# One spin lookup reads the current byte and its transition without changing
# either array. The terminal byte and wide bytes cannot return TrSame.
def table.cell(ok: Bool, +table: T.Tree<R.Tr>, +id: U32, +c: U32) -> R.Tr:
  match ok:
    case False{}:
      R.TrNo{}
    case True{}:
      T.read(R.Tr, table, ((id * 128) + c : U32))

def table.read(ok: Bool, +table: T.Tree<R.Tr>, +id: U32, +c: U32) ->
    {R.spin.tr(ok, T.reify(R.Tr, table), id, c) == (T.reify(R.Tr, table), table.cell(ok, table, id, c)) : Array<R.Tr> & R.Tr}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +i = ((id * 128) + c : U32)
      Equal.sym(Array<R.Tr> & R.Tr, (T.reify(R.Tr, table), T.read(R.Tr, table, i)),
        Array.get(R.Tr, T.reify(R.Tr, table), i), T.tree_get(R.Tr, table, i))

def data.byte(last: Bool, +data: T.Tree<U32>, +i: U32) -> U32:
  match last:
    case False{}:
      Packed.peek(data, i)
    case True{}:
      128

def data.read(last: Bool, +data: T.Tree<U32>, +i: U32) ->
    {R.spin.byte(last, T.reify(U32, data), i) == (T.reify(U32, data), data.byte(last, data, i)) : Array<U32> & U32}:
  match last:
    case False{}:
      Hub.peek(data, i)
    case True{}:
      {==}

type Env is Data:
  Env{data: T.Tree<U32>, table: T.Tree<R.Tr>, len: U32, id: U32, cap: U32}

def cell(e: Env, +i: U32) -> R.Tr:
  Env{data, table, len, +id, cap} = e
  +c = data.byte(Bool.not(U32.is_lt((i + 1 : U32), len)), data, i)
  table.cell(U32.is_lt(c, 128) && U32.is_lt(id, cap), table, id, c)

def in.cell(e: Env, i: U32, tr: R.Tr) -> R.SpinStep:
  Env{data, table, _, _, _} = e
  R.SpinStep{T.reify(U32, data), T.reify(R.Tr, table), i, tr}

def cursor(+e: Env, +i: U32) -> R.SpinStep:
  in.cell(e, i, cell(e, i))

def read(e: Env, +i: U32) -> R.SpinStep:
  Env{data, table, len, id, cap} = e
  R.spin.state(R.spin.byte(Bool.not(U32.is_lt((i + 1 : U32), len)), T.reify(U32, data), i), T.reify(R.Tr, table), i, id, cap)

def read.at(e: Env, +i: U32) -> {read(e, i) == cursor(e, i) : R.SpinStep}:
  Env{+data, +table, +len, +id, +cap} = e
  +last = Bool.not(U32.is_lt((i + 1 : U32), len))
  +c = data.byte(last, data, i)
  +ok = U32.is_lt(c, 128) && U32.is_lt(id, cap)
  %Equal.sym(Array<U32> & U32, R.spin.byte(last, T.reify(U32, data), i), (T.reify(U32, data), c), data.read(last, data, i)) :
    {R.spin.state(_, T.reify(R.Tr, table), i, id, cap) == R.SpinStep{T.reify(U32, data), T.reify(R.Tr, table), i, table.cell(ok, table, id, c)} : R.SpinStep}
  %Equal.sym(Array<R.Tr> & R.Tr, R.spin.tr(ok, T.reify(R.Tr, table), id, c), (T.reify(R.Tr, table), table.cell(ok, table, id, c)), table.read(ok, table, id, c)) :
    {R.spin.state.tr(_, T.reify(U32, data), i) == R.SpinStep{T.reify(U32, data), T.reify(R.Tr, table), i, table.cell(ok, table, id, c)} : R.SpinStep}
  {==}

def run(+fuel: Nat, e: Env, start: R.SpinStep) -> R.Spin:
  Env{_, _, len, id, cap} = e
  R.spin(fuel, start, len, id, cap)

def finish(e: Env, i: U32) -> R.Spin:
  Env{data, table, _, _, _} = e
  R.Spin{T.reify(U32, data), T.reify(R.Tr, table), i}

def Prefix(n: Nat, +e: Env, +i: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+k:
      +Sigma<{cell(e, i) == R.TrSame{} : R.Tr}, _ => Prefix(k, e, (i + 1 : U32))>

def Passage(+fuel: Nat, +e: Env, +i: U32, -out: R.Spin) -> Type:
  &n:Nat -> +Sigma<N.le(n, fuel), _ => +Sigma<Prefix(n, e, i), _ =>
    {out == finish(e, Packed.advance(n, i)) : R.Spin}>>

def stay(+fuel: Nat, +e: Env, +i: U32) -> Passage(fuel, e, i, finish(e, i)):
  (0n, (N.zero_le(fuel), (Unit{}, {==})))

def more(+fuel: Nat, +e: Env, +i: U32, -out: R.Spin, same: {cell(e, i) == R.TrSame{} : R.Tr},
    tail: Passage(fuel, e, (i + 1 : U32), out)) -> Passage(1n+fuel, e, i, out):
  (+n, (fit, (rest, got))) = tail
  (1n+n, (N.succ_le_succ(n, fuel, fit), ((same, rest), got)))

def spin(fuel: Nat, +e: Env, +i: U32, tr: R.Tr, exact: {cell(e, i) == tr : R.Tr}) -> Passage(fuel, e, i, run(fuel, e, in.cell(e, i, tr))):
  match fuel e tr:
    case 0n Env{a, table, len, id, cap} _:
      stay(0n, Env{a, table, len, id, cap}, i)
    case 1n+f Env{a, table, len, id, cap} R.TrNo{}:
      stay(1n+f, Env{a, table, len, id, cap}, i)
    case 1n+f Env{a, table, len, id, cap} R.Tr{_, _, _, _}:
      stay(1n+f, Env{a, table, len, id, cap}, i)
    case 1n+ +f Env{a, table, len, id, cap} R.TrSame{}:
      +e = {Env{a, table, len, id, cap} : Env}
      +j = (i + 1 : U32)
      %Equal.sym(R.SpinStep, read(e, j), cursor(e, j), read.at(e, j)) : Passage(1n+f, e, i, run(f, e, _))
      more(f, e, i, run(f, e, cursor(e, j)), exact, spin(f, e, j, cell(e, j), {==}))

def initial(+fuel: Nat, +e: Env, +i: U32) -> Passage(fuel, e, i, run(fuel, e, read(e, i))):
  %Equal.sym(R.SpinStep, read(e, i), cursor(e, i), read.at(e, i)) : Passage(fuel, e, i, run(fuel, e, _))
  spin(fuel, e, i, cell(e, i), {==})

def IsSame(tr: R.Tr) -> Data:
  match tr:
    case R.TrSame{}:
      Unit
    case R.TrNo{}:
      Empty
    case R.Tr{_, _, _, _}:
      Empty

def same.impossible(e: {R.TrNo{} == R.TrSame{} : R.Tr}) -> Empty:
  %Equal.sym(R.Tr, R.TrNo{}, R.TrSame{}, e) : IsSame(_)
  Unit{}

def CellHit(+table: T.Tree<R.Tr>, +id: U32, +cap: U32, +b: U32) -> Data:
  +Sigma<{U32.is_lt(b, 128) == True{} : Bool}, _ => +Sigma<{U32.is_lt(id, cap) == True{} : Bool}, _ =>
    {T.read(R.Tr, table, ((id * 128) + b : U32)) == R.TrSame{} : R.Tr}>>

def Yes(e: Env, +i: U32) -> Data:
  Env{data, table, len, id, cap} = e
  +Sigma<{U32.is_lt((i + 1 : U32), len) == True{} : Bool}, _ => CellHit(table, id, cap, Packed.peek(data, i))>

def yes.lookup(ascii: Bool, within: Bool, +table: T.Tree<R.Tr>, +id: U32, +cap: U32, +b: U32,
    byte: {U32.is_lt(b, 128) == ascii : Bool}, row: {U32.is_lt(id, cap) == within : Bool},
    same: {table.cell(ascii && within, table, id, b) == R.TrSame{} : R.Tr}) -> CellHit(table, id, cap, b):
  match ascii within:
    case True{} True{}:
      (byte, (row, same))
    case True{} False{}:
      Empty.absurd(CellHit(table, id, cap, b), same.impossible(same))
    case False{} _:
      Empty.absurd(CellHit(table, id, cap, b), same.impossible(same))

def yes.prefix(more: Bool, +data: T.Tree<U32>, +table: T.Tree<R.Tr>, +len: U32, +id: U32, +cap: U32, +i: U32,
    bound: {U32.is_lt((i + 1 : U32), len) == more : Bool},
    same: {table.cell(U32.is_lt(data.byte(Bool.not(more), data, i), 128) && U32.is_lt(id, cap), table, id,
      data.byte(Bool.not(more), data, i)) == R.TrSame{} : R.Tr}) -> Yes(Env{data, table, len, id, cap}, i):
  match more:
    case False{}:
      Empty.absurd(Yes(Env{data, table, len, id, cap}, i), same.impossible(same))
    case True{}:
      +c = Packed.peek(data, i)
      (bound, yes.lookup(U32.is_lt(c, 128), U32.is_lt(id, cap), table, id, cap, c, {==}, {==}, same))

def consumed(e: Env, +i: U32, same: {cell(e, i) == R.TrSame{} : R.Tr}) -> Yes(e, i):
  Env{+data, table, +len, id, cap} = e
  yes.prefix(U32.is_lt((i + 1 : U32), len), data, table, len, id, cap, i, {==}, same)
