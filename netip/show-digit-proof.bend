import Base
import ./netip.bend as Netip
import ./show-decimal-proof.bend as D
import ./show-string-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def lt.nonmatch.case(c: Bool, +a: Nat, +b: Nat, h: N.lt(a, b), e: {Nat.is_eq(a, b) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +same = N.eq_of_is_eq(a, b, e)
      Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(a)((%Equal.sym(Nat, a, b, same) : N.lt(a, _); h)))

def lt.nonmatch(+a: Nat, +b: Nat, h: N.lt(a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  lt.nonmatch.case(Nat.is_eq(a, b), a, b, h, {==})

def neq.lower(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), False{}, L.u32_is_eq_nat(a, b), lt.nonmatch(U32.to_nat(a), U32.to_nat(b), h))

def neq.upper(+a: U32, +b: U32, h: N.lt(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)), False{},
    Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)),
      L.u32_is_eq_nat(a, b), N.is_eq_comm(U32.to_nat(a), U32.to_nat(b))), lt.nonmatch(U32.to_nat(b), U32.to_nat(a), h))

def digit.lower(+d: U32, h: N.lt(U32.to_nat(d), 10n)) -> N.le(48n, U32.to_nat(D.char.code(d))):
  %Equal.sym(Nat, U32.to_nat(D.char.code(d)), Nat.add(48n, U32.to_nat(d)), D.char.nat(d, h)) : N.le(48n, _)
  N.le_add_right(48n, U32.to_nat(d))

def digit.upper(+d: U32, +h: N.lt(U32.to_nat(d), 10n)) -> N.lt(U32.to_nat(D.char.code(d)), 58n):
  %Equal.sym(Nat, U32.to_nat(D.char.code(d)), Nat.add(48n, U32.to_nat(d)), D.char.nat(d, h)) : N.lt(_, 58n)
  N.add_lt_add_left(U32.to_nat(d), 10n, 48n, h)


def DigitOther(+sep: U32) -> Data:
  Either<&2, &2, N.lt(U32.to_nat(sep), 48n), N.le(58n, U32.to_nat(sep))>

def other.lower(+sep: U32, +less: N.lt(U32.to_nat(sep), 48n), +d: U32, h: N.lt(U32.to_nat(d), 10n)) ->
  {U32.is_eq(D.char.code(d), sep) == False{} : Bool}:
  neq.upper(D.char.code(d), sep, N.lt_of_lt_of_le(U32.to_nat(sep), 48n, U32.to_nat(D.char.code(d)), less, digit.lower(d, h)))

def other.upper(+sep: U32, +greater: N.le(58n, U32.to_nat(sep)), +d: U32, h: N.lt(U32.to_nat(d), 10n)) ->
  {U32.is_eq(D.char.code(d), sep) == False{} : Bool}:
  neq.lower(D.char.code(d), sep, N.lt_of_lt_of_le(U32.to_nat(D.char.code(d)), 58n, U32.to_nat(sep), digit.upper(d, h), greater))

def other.char(+sep: U32, +d: U32, proof: DigitOther(sep), hd: N.lt(U32.to_nat(d), 10n)) ->
  {U32.is_eq(D.char.code(d), sep) == False{} : Bool}:
  match proof:
    case Inl{h}:
      other.lower(sep, h, d, hd)
    case Inr{h}:
      other.upper(sep, h, d, hd)

def show.clean.fin(+p: Nat, +n: U32, +tail: String, +sep: U32, z: Bool,
  left: S.Clean(Chr{sep}, tail), right: S.Clean(Chr{sep}, U32.show.go(p, U32.div(n, 10), D.text.cons(n, tail)))) ->
  S.Clean(Chr{sep}, U32.show.fin(p, tail, n, z)):
  match z:
    case True{}:
      left
    case False{}:
      right

def show.clean.go(+sep: U32, +other: DigitOther(sep), +f: Nat, +n: U32, +tail: String, +ok: S.Clean(Chr{sep}, tail)) ->
  S.Clean(Chr{sep}, U32.show.go(f, n, tail)):
  match f:
    case 0n:
      ok
    case 1n+ +p:
      +digit = U32.mod(n, 10)
      show.clean.fin(p, n, tail, sep, U32.is_zero(n), ok,
        show.clean.go(sep, other, p, U32.div(n, 10), D.text.cons(n, tail), (other.char(sep, digit, other, D.digit.lt(n)), ok)))

def show.clean.at(+sep: U32, +other: DigitOther(sep), +n: U32, z: Bool) -> S.Clean(Chr{sep}, U32.show.if(n, z)):
  match z:
    case True{}:
      (other.char(sep, 0, other, {==}), Unit{})
    case False{}:
      show.clean.go(sep, other, 10n, n, SNil{}, Unit{})

def clean(+n: U32, +sep: U32, h: DigitOther(sep)) -> S.Clean(Chr{sep}, U32.show(n)):
  show.clean.at(sep, h, n, U32.is_zero(n))
