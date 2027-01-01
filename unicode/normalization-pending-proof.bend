import Base
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-replay-proof.bend as R
import ./normalization-order-swap-proof.bend as Swap

def mark(+c: U32) -> Data:
  {U32.is_eq(T.ccc(c), 0) == False{} : Bool}

def Lower(s: String, +k: U32) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, t}: mark(c) & ({U32.is_lt(T.ccc(c), k) == True{} : Bool} & Lower(t, k))

def swap_put(+acc: String, +c: U32, +d: U32, cm: mark(c), dm: mark(d), order: {U32.is_lt(T.ccc(c), T.ccc(d)) == True{} : Bool}) ->
    {R.put(c, R.put(d, acc)) == R.put(d, R.put(c, acc)) : String}:
  %Equal.sym(Bool, U32.is_eq(T.ccc(c), 0), False{}, cm) :
    {U.nfd.put(_, R.put(d, acc), c, T.ccc(c)) == R.put(d, U.nfd.put(_, acc, c, T.ccc(c))) : String}
  %Equal.sym(Bool, U32.is_eq(T.ccc(d), 0), False{}, dm) :
    {Swap.insert(c, U.nfd.put(_, acc, d, T.ccc(d))) == U.nfd.put(_, Swap.insert(c, acc), d, T.ccc(d)) : String}
  Swap.swap(acc, c, d, order)
