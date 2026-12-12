import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-jamo-proof.bend as J
import ./normalization-pending-proof.bend as P
import ./normalization-fixed-proof.bend as F

def positive(n: Nat, no: {Nat.is_eq(n, 0n) == False{} : Bool}) -> N.lt(0n, n):
  match n:
    case 0n: Equal.sym(Bool, True{}, False{}, no)
    case 1n+p: {==}

def not_zero(+c: U32, h: P.mark(c)) -> N.lt(0n, U32.to_nat(T.ccc(c))):
  +k = T.ccc(c)
  positive(U32.to_nat(k), (%L.u32_is_eq_nat(k, 0) : {_ == False{} : Bool}; h))

def no_le(test: Bool, +a: Nat, +b: Nat, e: {Nat.is_le(a, b) == test : Bool}, h: N.lt(b, a)) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(b)(N.lt_of_lt_of_le(b, a, b, h, e)))

def mark(+c: U32, h: N.lt(0n, U32.to_nat(T.ccc(c)))) -> P.mark(c):
  +k = T.ccc(c)
  %Equal.sym(Bool, U32.is_eq(k, 0), U32.is_le(k, 0), L.u32_eq0_le(k)) : {_ == False{} : Bool}
  %Equal.sym(Bool, U32.is_le(k, 0), Nat.is_le(U32.to_nat(k), 0n), L.u32_is_le_nat(k, 0)) : {_ == False{} : Bool}
  no_le(Nat.is_le(U32.to_nat(k), 0n), U32.to_nat(k), 0n, {==}, h)

def Bounded(pend: String, +k: Nat) -> Data:
  match pend:
    case SNil{}: Unit
    case SCon{Chr{+c}, t}: +Sigma<P.mark(c), _ => +Sigma<N.le(U32.to_nat(T.ccc(c)), k), _ => Bounded(t, k)>>

def widen(pend: String, +a: Nat, +b: Nat, +bound: N.le(a, b), h: Bounded(pend, a)) -> Bounded(pend, b):
  match pend:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}:
      (r, rest) = h
      (le, tail) = rest
      (r, N.le_trans(U32.to_nat(T.ccc(c)), a, b, le, bound), widen(t, a, b, bound, tail))

def lower(pend: String, +a: Nat, +c: U32, +hi: N.lt(a, U32.to_nat(T.ccc(c))), h: Bounded(pend, a)) -> P.Lower(pend, T.ccc(c)):
  match pend:
    case SNil{}: Unit{}
    case SCon{Chr{+x}, +t}:
      (r, rest) = h
      (le, tail) = rest
      +kx = T.ccc(x)
      +k = T.ccc(c)
      (r, (J.lt_word(kx, k, N.lt_of_le_of_lt(U32.to_nat(kx), a, U32.to_nat(k), le, hi)), lower(t, a, c, hi, tail)))

def none_before_zero(pend: String, h: Bounded(pend, 0n)) -> {pend == "" : String}:
  match pend:
    case SNil{}: {==}
    case SCon{Chr{+x}, +t}:
      (r, rest) = h
      (le, more) = rest
      Empty.absurd({SCon{Chr{x}, t} == "" : String}, N.lt_zero(0n)(N.lt_of_lt_of_le(0n, U32.to_nat(T.ccc(x)), 0n, not_zero(x, r), le)))

type Allowed<-last: U32, -k: U32> is Data:
  AtStart{zero: {U32.to_nat(last) == 0n : Nat}}
  Unblocked{order: N.lt(U32.to_nat(last), U32.to_nat(k))}

def not_not(t: Bool, e: {Bool.not(t) == False{} : Bool}) -> {t == True{} : Bool}:
  match t:
    case True{}: {==}
    case False{}: Equal.sym(Bool, True{}, False{}, e)

def unblock(nonzero: Bool, blocks: Bool, +last: U32, +k: U32, nz: {Bool.not(U32.is_eq(last, 0)) == nonzero : Bool},
    le: {U32.is_le(k, last) == blocks : Bool}, ok: {Bool.not(Bool.and(nonzero, blocks)) == True{} : Bool}) -> Allowed<last, k>:
  match nonzero blocks:
    case False{} _:
      AtStart{N.eq_of_is_eq(U32.to_nat(last), 0n, (%L.u32_is_eq_nat(last, 0) : {_ == True{} : Bool}; not_not(U32.is_eq(last, 0), nz)))}
    case True{} False{}:
      Unblocked{N.lt_of_not_le(U32.to_nat(k), U32.to_nat(last), (%L.u32_is_le_nat(k, last) : {_ == False{} : Bool}; le))}
    case True{} True{}:
      Empty.absurd(Allowed<last, k>, N.internal_false_ne_true(ok))

def admissible(+last: U32, +k: U32, ok: {Bool.not(Bool.and(U32.is_ne(last, 0), U32.is_le(k, last))) == True{} : Bool}) -> Allowed<last, k>:
  unblock(U32.is_ne(last, 0), U32.is_le(k, last), last, k, {==}, {==}, ok)

def stays(+last: U32, +k: U32, h: Allowed<last, k>) -> N.le(U32.to_nat(last), U32.to_nat(k)):
  match h:
    case AtStart{zero}: %Equal.sym(Nat, U32.to_nat(last), 0n, zero) : N.le(_, U32.to_nat(k)); N.zero_le(U32.to_nat(k))
    case Unblocked{order}: N.le_of_lt(U32.to_nat(last), U32.to_nat(k), order)

def copy_cons(+c: U32, +t: String, +first: {U.decomp(c) == F.one(c) : String}, rest: F.fixed(t) & F.fixed(t)) -> F.fixed(SCon{Chr{c}, t}) & F.fixed(SCon{Chr{c}, t}):
  (a, b) = rest
  ((first, a), (first, b))

def copy_fixed(pend: String, h: F.fixed(pend)) -> F.fixed(pend) & F.fixed(pend):
  match pend:
    case SNil{}: (Unit{}, Unit{})
    case SCon{Chr{+c}, +t}:
      (+first, rest) = h
      copy_cons(c, t, first, copy_fixed(t, rest))
