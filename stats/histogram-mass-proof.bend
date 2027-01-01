import Base
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def len(xs: List<&2, U32>) -> Nat: P.len(U32, 0, xs)
def at(+xs: List<&2, U32>, +i: Nat) -> U32: P.nth(U32, 0, xs, i)
def set(+xs: List<&2, U32>, +i: Nat, +v: U32) -> List<&2, U32>: P.upd(U32, 0, xs, i, v)
def inc(+xs: List<&2, U32>, +i: Nat) -> List<&2, U32>: set(xs, i, U32.add(at(xs, i), 1))

def mass(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{x, t}: Nat.add(U32.to_nat(x), mass(t))

def prefix(n: Nat, xs: List<&2, U32>) -> Nat:
  match n xs:
    case 0n _: 0n
    case 1n+p Nil{}: 0n
    case 1n+p Con{x, t}: Nat.add(U32.to_nat(x), prefix(p, t))

def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %N.add_assoc(a, b, c) : {_ == Nat.add(b, Nat.add(a, c)) : Nat}
  %N.add_assoc(b, a, c) : {Nat.add(Nat.add(a, b), c) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.add(n, c), Nat.add(a, b), Nat.add(b, a), N.add_comm(a, b))

def prefix_last(+k: Nat, +xs: List<&2, U32>) -> {prefix(1n+k, xs) == Nat.add(U32.to_nat(at(xs, k)), prefix(k, xs)) : Nat}:
  match k xs:
    case 0n Nil{}: {==}
    case 0n Con{x, t}: {==}
    case 1n+p Nil{}: {==}
    case 1n+p Con{+x, +t}:
      +a = U32.to_nat(x)
      +b = U32.to_nat(at(t, p))
      +c = prefix(p, t)
      %Equal.sym(Nat, prefix(1n+p, t), Nat.add(b, c), prefix_last(p, t)) :
        {Nat.add(a, _) == Nat.add(b, Nat.add(a, c)) : Nat}
      add_swap(a, b, c)

def inc_word(+n: U32, h: N.lt(1n+U32.to_nat(n), L.pow2(32n))) -> {U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat}:
  Equal.trans(Nat,U32.to_nat(U32.add(n,1)),U32.to_nat(U32.inc(n)),1n+U32.to_nat(n),
    Equal.cong(U32,Nat,U32.to_nat,U32.add(n,1),U32.inc(n),L.u32_add_one(n)),L.u32_inc_nat(n,h))

def inc_prefix(+k: Nat, +i: Nat, +xs: List<&2, U32>, +limit: Nat, +word_limit: {limit == L.pow2(32n) : Nat},
  +hi: N.lt(i, k), +hk: N.le(k, len(xs)), room: N.lt(1n+prefix(k, xs), limit)) ->
  {prefix(k, inc(xs, i)) == 1n+prefix(k, xs) : Nat}:
  match k i xs:
    case 0n _ _: Empty.absurd({prefix(0n, inc(xs, i)) == 1n+prefix(0n, xs) : Nat}, N.lt_zero(i)(hi))
    case 1n+p _ Nil{}: Empty.absurd({prefix(1n+p, inc(Nil{}, i)) == 1n+prefix(1n+p, Nil{}) : Nat}, P.ft(hk))
    case 1n+p 0n Con{+x, +t}:
      +a = U32.to_nat(x)
      +n = prefix(p, t)
      +fits = N.lt_of_le_of_lt(1n+a, 1n+Nat.add(a, n), limit, N.succ_le_succ(a, Nat.add(a, n), N.le_add_right(a, n)), room)
      +grown = inc_word(x, (%word_limit : N.lt(1n+a, _); fits))
      %Equal.sym(Nat, U32.to_nat(U32.add(x, 1)), 1n+a, grown) : {Nat.add(_, n) == 1n+Nat.add(a, n) : Nat}
      {==}
    case 1n+p 1n+j Con{+x, +t}:
      +a = U32.to_nat(x)
      +n = prefix(p, t)
      fits = N.lt_of_le_of_lt(1n+n, 1n+Nat.add(a, n), limit, N.succ_le_succ(n, Nat.add(a, n), N.le_add_left(n, a)), room)
      +e = inc_prefix(p, j, t, limit, word_limit, hi, hk, fits)
      %Equal.sym(Nat, prefix(p, inc(t, j)), 1n+n, e) : {Nat.add(a, _) == 1n+Nat.add(a, n) : Nat}
      N.add_succ(a, n)
