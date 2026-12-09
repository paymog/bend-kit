import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The receiver's minimum applies to the first size only. The final update
# is checked against its allowed limit after the first update clears it.
def Allows(+sizes: List<&2, U32>, +allowed: U32, +minimum: Maybe<&2, U32>, +ready: Bool) -> Type:
  match sizes:
    case Nil{}: {ready == True{} : Bool}
    case Con{+n, tail}:
      {Bool.and(U32.is_le(n, allowed), Hp.decode.min(minimum, n)) == True{} : Bool} & Allows(tail, allowed, None{}, True{})

def sizes.emit(smaller: Bool, +smallest: U32, +final: U32) -> List<&2, U32>:
  match smaller:
    case True{}: [smallest, final]
    case False{}: [final]

def sizes(pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>) -> List<&2, U32>:
  match pending:
    case None{}: Nil{}
    case Some{+final}:
      +smallest = Hp.limit.min(minimum, final)
      sizes.emit(U32.is_lt(smallest, final), smallest, final)

def pieces(xs: List<&2, U32>) -> List<&1, Bytes.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{n, tail}: Con{Hp.integer.encode(32, 31, n), pieces(tail)}

def after(xs: List<&2, U32>, st: Hp.State) -> Hp.State:
  match xs:
    case Nil{}: st
    case Con{+n, tail}: after(tail, Hp.table.resize(n, st))

def result(+sizes: List<&2, U32>, st: Hp.State) -> Hp.State & List<&1, Bytes.Bytes>:
  match sizes:
    case Nil{}: (st, Nil{})
    case Con{+n, +tail}:
      Hp.encode.cleared(after(tail, Hp.table.resize(n, st)), pieces(Con{n, tail}))

def emitted(smaller: Bool, +smallest: U32, +final: U32, +st: Hp.State) ->
    {Hp.encode.emit(smaller, smallest, final, st) ==
      result(sizes.emit(smaller, smallest, final), st) : Hp.State & List<&1, Bytes.Bytes>}:
  match smaller:
    case True{}: {==}
    case False{}: {==}

def prepared(+xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +allowed: U32, pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>) ->
    {Hp.encode.prepare(Hp.State{xs, used, cap, allowed, pending, minimum}) ==
      result(sizes(pending, minimum), Hp.State{xs, used, cap, allowed, pending, minimum}) : Hp.State & List<&1, Bytes.Bytes>}:
  match pending:
    case None{}: {==}
    case Some{+final}:
      +smallest = Hp.limit.min(minimum, final)
      emitted(U32.is_lt(smallest, final), smallest, final, Hp.State{xs, used, cap, allowed, Some{final}, minimum})
