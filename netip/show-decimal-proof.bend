import Base
import ./netip.bend as Netip
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def dec.go(s: String, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{c}, t}:
      dec.go(t, Netip.dec.step((c - 48 : U32), acc))

def char.code(+d: U32) -> U32:
  U32.add(48, d)

def char.room(+a: Nat, +v: Nat, +k: Nat, ea: {a == 48n : Nat}, ek: {k == 58n : Nat}, hd: N.lt(v, 10n)) ->
  N.lt(Nat.add(a, v), k):
  %Equal.sym(Nat, a, 48n, ea) : N.lt(Nat.add(_, v), k)
  %Equal.sym(Nat, k, 58n, ek) : N.lt(Nat.add(48n, v), _)
  N.add_lt_add_left(v, 10n, 48n, hd)

def char.nat.at(+base: U32, +d: U32, +k: U32, +ea: {U32.to_nat(base) == 48n : Nat}, ek: {U32.to_nat(k) == 58n : Nat},
  hd: N.lt(U32.to_nat(d), 10n)) -> {U32.to_nat(U32.add(base, d)) == Nat.add(48n, U32.to_nat(d)) : Nat}:
  +a = U32.to_nat(base)
  +v = U32.to_nat(d)
  %ea : {U32.to_nat(U32.add(base, d)) == Nat.add(_, v) : Nat}
  L.u32_add_nat(base, d, N.lt_trans(Nat.add(a, v), U32.to_nat(k), L.pow2(32n),
    char.room(a, v, U32.to_nat(k), ea, ek, hd), L.u32_to_nat_lt(k)))

def char.nat(+d: U32, hd: N.lt(U32.to_nat(d), 10n)) -> {U32.to_nat(char.code(d)) == Nat.add(48n, U32.to_nat(d)) : Nat}:
  char.nat.at(48, d, 58, {==}, {==}, hd)

def char.sub(+d: U32, h: N.lt(U32.to_nat(d), 10n)) -> {U32.sub(char.code(d), 48) == d : U32}:
  +v = U32.to_nat(d)
  +a = char.code(d)
  +e = char.nat(d, h)
  +lower : N.le(48n, U32.to_nat(a)) = (%Equal.sym(Nat, U32.to_nat(a), Nat.add(48n, v), e) : N.le(48n, _); N.le_add_right(48n, v))
  L.u32_to_nat_inj(U32.sub(a, 48), d,
    Equal.trans(Nat, U32.to_nat(U32.sub(a, 48)), Nat.sub(U32.to_nat(a), 48n), v, L.u32_sub_nat(a, 48, lower),
      (%Equal.sym(Nat, U32.to_nat(a), Nat.add(48n, v), e) : {Nat.sub(_, 48n) == v : Nat}; N.add_sub_cancel_left(48n, v))))

def digit.bound(+n: U32, p: {Nat.add(Nat.mul(U32.to_nat(U32.div(n, 10)), 10n), U32.to_nat(U32.mod(n, 10))) == U32.to_nat(n) : Nat} & N.lt(U32.to_nat(U32.mod(n, 10)), 10n)) ->
  N.lt(U32.to_nat(U32.mod(n, 10)), 10n):
  (rest, h) = p
  h

def digit.lt(+n: U32) -> N.lt(U32.to_nat(U32.mod(n, 10)), 10n):
  digit.bound(n, L.u32_divmod_nat(n, 10, {==}))

def text.cons(+n: U32, tail: String) -> String:
  SCon{Chr{char.code(U32.mod(n, 10))}, tail}

def zero.le.case(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def zero.le(+n: U32, h: {U32.is_zero(n) == True{} : Bool}) -> N.le(U32.to_nat(n), 0n):
  %L.u32_is_le_nat(n, 0) : {_ == True{} : Bool}
  zero.le.case(U32.cmp(n, 0), h)

def zero.eq(+n: U32, h: {U32.is_zero(n) == True{} : Bool}) -> {n == 0 : U32}:
  L.u32_to_nat_inj(n, 0, N.le_zero_eq(U32.to_nat(n), zero.le(n, h)))



def octet.step(+n: U32, +tail: String) ->
  {dec.go(text.cons(n, tail), Some{U32.div(n, 10)}) == dec.go(tail, Some{n}) : Maybe<&2, U32>}:
  +d = U32.mod(n, 10)
  +q = U32.div(n, 10)
  +hd = Equal.trans(Bool, U32.is_lt(d, 10), Nat.is_lt(U32.to_nat(d), 10n), True{}, L.u32_is_lt_nat(d, 10), digit.lt(n))
  %Equal.sym(U32, U32.sub(char.code(d), 48), d, char.sub(d, digit.lt(n))) :
    {dec.go(tail, Netip.dec.step(_, Some{q})) == dec.go(tail, Some{n}) : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(d, 10), True{}, hd) :
    {dec.go(tail, Bool.pick(Maybe<&2, U32>, _, Some{U32.add(U32.mul(q, 10), d)}, None{})) == dec.go(tail, Some{n}) : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => dec.go(tail, Some{x}), U32.add(U32.mul(q, 10), d), n, L.u32_div_mul_add_mod(n, 10, {==}))

def octet.read(text: String, acc: U32) -> Maybe<&2, U32>:
  dec.go(text, Some{acc})

def Prints(+n: U32, +s: String) -> Type:
  {octet.read(s, 0) == Some{n} : Maybe<&2, U32>}

def read.zero(+n: U32, +tail: String, h: {n == 0 : U32}) ->
  {octet.read(tail, 0) == octet.read(tail, n) : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, k => octet.read(tail, k), 0, n, Equal.sym(U32, n, 0, h))

def round.fin(+p: Nat, +n: U32, +tail: String, z: Bool, e: {z == U32.is_zero(n) : Bool},
  rest: {octet.read(U32.show.go(p, U32.div(n, 10), text.cons(n, tail)), 0) == octet.read(text.cons(n, tail), U32.div(n, 10)) : Maybe<&2, U32>}) ->
  {octet.read(U32.show.fin(p, tail, n, z), 0) == octet.read(tail, n) : Maybe<&2, U32>}:
  match z:
    case True{}:
      read.zero(n, tail, zero.eq(n, Equal.sym(Bool, True{}, U32.is_zero(n), e)))
    case False{}:
      Equal.trans(Maybe<&2, U32>, octet.read(U32.show.go(p, U32.div(n, 10), text.cons(n, tail)), 0), octet.read(text.cons(n, tail), U32.div(n, 10)), octet.read(tail, n), rest, octet.step(n, tail))

def round.go(+f: Nat, +n: U32, +tail: String, h: {D.divide(f, n) == 0 : U32}) ->
  {octet.read(U32.show.go(f, n, tail), 0) == octet.read(tail, n) : Maybe<&2, U32>}:
  match f:
    case 0n:
      read.zero(n, tail, h)
    case 1n+ +p:
      round.fin(p, n, tail, U32.is_zero(n), {==}, round.go(p, U32.div(n, 10), text.cons(n, tail), h))

def round.show(+n: U32, z: Bool, e: {z == U32.is_zero(n) : Bool},
  tail: @v:U32 -> {octet.read(SNil{}, v) == Some{v} : Maybe<&2, U32>}) -> Prints(n, U32.show.if(n, z)):
  match z:
    case True{}:
      +h = zero.eq(n, Equal.sym(Bool, True{}, U32.is_zero(n), e))
      Equal.trans(Maybe<&2, U32>, octet.read(text.cons(0, SNil{}), U32.div(0, 10)), octet.read(SNil{}, 0), Some{n}, octet.step(0, SNil{}),
        Equal.trans(Maybe<&2, U32>, octet.read(SNil{}, 0), Some{0}, Some{n}, tail(0),
          Equal.cong(U32, Maybe<&2, U32>, v => Some{v}, 0, n, Equal.sym(U32, n, 0, h))))
    case False{}:
      Equal.trans(Maybe<&2, U32>, octet.read(U32.show.go(10n, n, SNil{}), 0), octet.read(SNil{}, n), Some{n},
        round.go(10n, n, SNil{}, D.zero_of_le(D.divide(10n, n), D.divide_zero(n))), tail(n))

def octet(+n: U32) -> Prints(n, U32.show(n)):
  round.show(n, U32.is_zero(n), {==}, v => {==})
