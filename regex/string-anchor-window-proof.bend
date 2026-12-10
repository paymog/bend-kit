import Base
import ./regex.bend as R
import ./literal-skip-proof.bend as Skip
import ./byte-literal-route-proof.bend as Route
import ../encoding/utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The running window is indexed by code points, not by UTF-8 bytes.
def At(+whole: String, +i: U32, suffix: String) -> Data:
  {suffix == R.str.drop(U32.to_nat(i), whole) : String}

def cut(+big: U32, +p: U32) -> U32:
  Route.restart(Some{big}, p)

def cut.nat(test: Bool, +big: U32, +p: U32, e: {U32.is_le(big, p) == test : Bool}) ->
    {U32.to_nat(Bool.pick(U32, test, (p - big : U32), 0)) == Nat.sub(U32.to_nat(p), U32.to_nat(big)) : Nat}:
  match test:
    case True{}:
      L.u32_sub_nat(p, big, A.le.nat(big, p, e))
    case False{}:
      +i = U32.to_nat(p)
      +j = U32.to_nat(big)
      +not : {Nat.is_le(j, i) == False{} : Bool} = (%L.u32_is_le_nat(big, p) : {_ == False{} : Bool}; e)
      Equal.sym(Nat, Nat.sub(i, j), 0n,
        N.sub_eq_zero_of_le(i, j, N.le_of_lt(i, j, N.lt_of_not_le(j, i, not))))

def cut.monotone(+big: U32, +p: U32, +q: U32, h: N.le(U32.to_nat(p), U32.to_nat(q))) ->
    N.le(U32.to_nat(cut(big, p)), U32.to_nat(cut(big, q))):
  %Equal.sym(Nat, U32.to_nat(cut(big, p)), Nat.sub(U32.to_nat(p), U32.to_nat(big)), cut.nat(U32.is_le(big, p), big, p, {==})) : N.le(_, U32.to_nat(cut(big, q)))
  %Equal.sym(Nat, U32.to_nat(cut(big, q)), Nat.sub(U32.to_nat(q), U32.to_nat(big)), cut.nat(U32.is_le(big, q), big, q, {==})) : N.le(Nat.sub(U32.to_nat(p), U32.to_nat(big)), _)
  N.sub_le_sub_right(U32.to_nat(p), U32.to_nat(q), h, U32.to_nat(big))

def drop(n: Nat, +s: String) -> {String.drop(s, n) == R.str.drop(n, s) : String}:
  match n:
    case 0n:
      match s:
        case SNil{}:
          {==}
        case SCon{_, _}:
          {==}
    case 1n+j:
      match s:
        case SNil{}:
          {==}
        case SCon{_, t}:
          drop(j, t)

# Advancing a window already at bp to the next rewind boundary tp preserves
# the exact suffix, including when both positions are zero.
def move(+whole: String, +b: String, +bp: U32, +tp: U32, exact: At(whole, bp, b),
    +forward: N.le(U32.to_nat(bp), U32.to_nat(tp))) -> At(whole, tp, String.drop(b, U32.to_nat((tp - bp : U32)))):
  +i = U32.to_nat(bp)
  +j = U32.to_nat(tp)
  +d = Nat.sub(j, i)
  +sum = Equal.trans(Nat, Nat.add(i, d), Nat.add(d, i), j, N.add_comm(i, d), N.sub_add_cancel(j, i, forward))
  +n = U32.to_nat((tp - bp : U32))
  %Equal.sym(String, String.drop(b, n), R.str.drop(n, b), drop(n, b)) : {_ == R.str.drop(j, whole) : String}
  %Equal.sym(Nat, U32.to_nat((tp - bp : U32)), d, L.u32_sub_nat(tp, bp, forward)) : {R.str.drop(_, b) == R.str.drop(j, whole) : String}
  %Equal.sym(String, b, R.str.drop(i, whole), exact) : {R.str.drop(d, _) == R.str.drop(j, whole) : String}
  %Skip.drop.add(i, d, whole) : {_ == R.str.drop(j, whole) : String}
  Equal.cong(Nat, String, k => R.str.drop(k, whole), Nat.add(i, d), j, sum)
