import Base
import ./regex.bend as R
import ../encoding/utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# Exhaust the shipped ASCII rank table without any claims about a copied table.
def audit(f: Nat, +i: Nat) -> Bool:
  match f:
    case 0n:
      True{}
    case 1n+n:
      U32.is_lt(R.rank(True{}, U32.from_nat(i)), 10) && audit(n, 1n+i)

def audited() -> {audit(128n, 0n) == True{} : Bool}:
  {==}

def audit.at(f: Nat, j: Nat, +i: Nat, within: N.lt(j, f), h: {audit(f, i) == True{} : Bool}) ->
    {U32.is_lt(R.rank(True{}, U32.from_nat(Nat.add(j, i))), 10) == True{} : Bool}:
  match f j:
    case 0n _:
      Empty.absurd({U32.is_lt(R.rank(True{}, U32.from_nat(Nat.add(j, i))), 10) == True{} : Bool}, N.lt_zero(j)(within))
    case 1n+n 0n:
      B.eq_true_of_and_left(U32.is_lt(R.rank(True{}, U32.from_nat(i)), 10), audit(n, 1n+i), h)
    case 1n+ +n 1n+ +k:
      %N.add_succ(k, i) :
        {U32.is_lt(R.rank(True{}, U32.from_nat(_)), 10) == True{} : Bool}
      audit.at(n, k, 1n+i, within, B.eq_true_of_and_right(U32.is_lt(R.rank(True{}, U32.from_nat(i)), 10), audit(n, 1n+i), h))

def rank.ascii(+c: U32, small: {U32.is_lt(c, 128) == True{} : Bool}) -> {U32.is_lt(R.rank(True{}, c), 10) == True{} : Bool}:
  +n = U32.to_nat(c)
  %L.u32_from_to_nat(c) : {U32.is_lt(R.rank(True{}, _), 10) == True{} : Bool}
  %N.add_zero(n) : {U32.is_lt(R.rank(True{}, U32.from_nat(_)), 10) == True{} : Bool}
  audit.at(128n, n, 0n, A.lt.nat(c, 128, small), audited())

def rank.high(first: Bool, second: Bool) ->
    {U32.is_lt(Bool.pick(U32, first, 5, Bool.pick(U32, second, 4, 0)), 10) == True{} : Bool}:
  match first second:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def rank.word(+small: Bool, +c: U32, e: {U32.is_lt(c, 128) == small : Bool}) -> {U32.is_lt(R.rank(True{}, c), 10) == True{} : Bool}:
  match small:
    case True{}:
      rank.ascii(c, e)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), False{}, e) :
        {U32.is_lt(Bool.pick(U32, _, (U32.shrn(R.rank.word((c >> 3n : U32)), U32.to_nat(((c .&. 7) * 4 : U32))) .&. 15 : U32), R.rank.hi(True{}, c)), 10) == True{} : Bool}
      rank.high(U32.is_lt(c, 192), U32.is_le(194, c) && U32.is_le(c, 244))

def max(+a: U32, +b: U32, ha: {U32.is_lt(a, 10) == True{} : Bool}, hb: {U32.is_lt(b, 10) == True{} : Bool}) ->
    {U32.is_lt(U32.max(a, b), 10) == True{} : Bool}:
  +le = L.u32_max_le(a, b, 9, A.lt.prev(a, 10, 9, {==}, {==}, ha), A.lt.prev(b, 10, 9, {==}, {==}, hb))
  A.le.succ(U32.max(a, b), 10, 9, {==}, {==}, le)

def set(+xs: List<&2, U32>, +acc: U32, bound: {U32.is_lt(acc, 10) == True{} : Bool}) ->
    {U32.is_lt(R.set.rank(xs, True{}, acc), 10) == True{} : Bool}:
  match xs:
    case Nil{}:
      bound
    case Con{+c, +tail}:
      set(tail, U32.max(acc, R.rank(True{}, c)), max(acc, R.rank(True{}, c), bound, rank.word(U32.is_lt(c, 128), c, {==})))
