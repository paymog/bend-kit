import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as Member

def max_left(+a: U32, +b: U32) -> N.le(U32.to_nat(a), U32.to_nat(U32.max(a, b))):
  %L.u32_max_nat_sym(a, b) : N.le(U32.to_nat(a), _)
  N.le_max_left(U32.to_nat(a), U32.to_nat(b))

def max_right(+a: U32, +b: U32) -> N.le(U32.to_nat(b), U32.to_nat(U32.max(a, b))):
  %L.u32_max_nat_sym(a, b) : N.le(U32.to_nat(b), _)
  N.le_max_right(U32.to_nat(a), U32.to_nat(b))

def lower(xs: List<&2, B.Code>, +a: U32) -> N.le(U32.to_nat(a), U32.to_nat(B.lens.max(xs, a))):
  match xs:
    case Nil{}: N.le_refl(U32.to_nat(a))
    case Con{B.Code{s, +len}, +tail}:
      +next = U32.max(a, len)
      N.le_trans(U32.to_nat(a), U32.to_nat(next), U32.to_nat(B.lens.max(tail, next)), max_left(a, len), lower(tail, next))

def positive(n: Nat, no: {Nat.is_eq(n, 0n) == False{} : Bool}) -> N.lt(0n, n):
  match n:
    case 0n: Equal.sym(Bool, True{}, False{}, no)
    case 1n+p: {==}

def nz_length(+len: U32, nonzero: {U32.is_eq(len, 0) == False{} : Bool}) -> N.lt(0n, U32.to_nat(len)):
  +n = U32.to_nat(len)
  +no : {Nat.is_eq(n, 0n) == False{} : Bool} = (%L.u32_is_eq_nat(len, 0) : {_ == False{} : Bool}; nonzero)
  positive(n, no)

def Active(es: List<&2, B.Encoding>, +max: U32) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{sym, +len, value}, tail}:
      (N.lt(0n, U32.to_nat(len)) & N.le(U32.to_nat(len), U32.to_nat(max))) & Active(tail, max)

def emit(zero: Bool, +n: A.Tree, +s: U32, +l: U32, +tail: List<&2, B.Code>, +max: U32,
    eq: {U32.is_eq(l, 0) == zero : Bool}, fit: N.le(U32.to_nat(l), U32.to_nat(max)), more: @a:A.Tree -> Active(C.ordered(tail, a), max)) ->
    Active(C.pick(List<&2, B.Encoding>, zero, u => C.ordered(tail, n), u => Con{C.stamp(n, s, l), C.ordered(tail, C.bump(n, l))}), max):
  match zero:
    case True{}: more(n)
    case False{}: ((nz_length(l, eq), fit), more(C.bump(n, l)))

def active(xs: List<&2, B.Code>, +n: A.Tree, +a: U32) -> Active(C.ordered(xs, n), B.lens.max(xs, a)):
  match xs:
    case Nil{}: Unit{}
    case Con{B.Code{+s, +l}, +tail}:
      +next = U32.max(a, l)
      +max = B.lens.max(tail, next)
      emit(U32.is_eq(l, 0), n, s, l, tail, max, {==},
        N.le_trans(U32.to_nat(l), U32.to_nat(next), U32.to_nat(max), max_right(a, l), lower(tail, next)), a0 => active(tail, a0, next))

def length(e: B.Encoding) -> U32:
  B.Encoding{s, l, c} = e
  l

def at(es: List<&2, B.Encoding>, +i: Nat, +s: U32, +l: U32, +c: U32, +max: U32,
    member: Member.At(~B.Encoding, es, i, B.Encoding{s, l, c}), active: Active(es, max)) -> N.lt(0n, U32.to_nat(l)) & N.le(U32.to_nat(l), U32.to_nat(max)):
  match es i active:
    case Nil{} _ Unit{}:
      Empty.absurd(N.lt(0n, U32.to_nat(l)) & N.le(U32.to_nat(l), U32.to_nat(max)), member)
    case Con{B.Encoding{+sy, +le, +co}, tail} 0n Tuple{fit, _}:
      +old : B.Encoding = B.Encoding{sy, le, co}
      +new : B.Encoding = B.Encoding{s, l, c}
      +same = Equal.cong(B.Encoding, U32, e => length(e), old, new, member)
      %same : N.lt(0n, U32.to_nat(_)) & N.le(U32.to_nat(_), U32.to_nat(max))
      fit
    case Con{B.Encoding{sy, le, co}, tail} 1n+p Tuple{_, next}:
      at(tail, p, s, l, c, max, member, next)
