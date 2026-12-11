import Base
import ./json-line-model.bend as Model
import ../bytes/decimal-proof.bend as Dec
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../json/json.bend as Json
import ../json/number-proof.bend as Num
import ../json/value-model.bend as V
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Digit(+n: U32) -> U32:
  U32.add(48, U32.mod(n, 10))

def rem_lt(+n: U32, p: {Nat.add(Nat.mul(U32.to_nat(U32.div(n, 10)), 10n), U32.to_nat(U32.mod(n, 10))) == U32.to_nat(n) : Nat} & N.lt(U32.to_nat(U32.mod(n, 10)), 10n)) ->
    {U32.is_le(U32.mod(n, 10), 9) == True{} : Bool}:
  (e, h) = p
  A.u32.le(U32.mod(n, 10), 9, N.le_of_lt_succ(U32.to_nat(U32.mod(n, 10)), 9n, h))

def digit_nat(+n: U32) -> {U32.to_nat(Digit(n)) == Nat.add(48n, U32.to_nat(U32.mod(n, 10))) : Nat}:
  A.tag.nat(48, U32.mod(n, 10), 9, rem_lt(n, L.u32_divmod_nat(n, 10, {==})), {==})

def digit_hi(+n: U32) -> {U32.is_le(Digit(n), 57) == True{} : Bool}:
  A.tag.le(48, U32.mod(n, 10), 9, 57, rem_lt(n, L.u32_divmod_nat(n, 10, {==})), {==}, digit_nat(n))

def digit_ok(+n: U32) -> {Json.digit(Digit(n)) == True{} : Bool}:
  +r = U32.mod(n, 10)
  +lo = A.le.tag(48, r, 0, 48, A.u32.le(0, r, N.zero_le(U32.to_nat(r))), {==}, digit_nat(n))
  A.le.and(48, Digit(n), 57, lo, digit_hi(n))

def prepend(+n: U32, +tail: String) -> {Model.utf8(SCon{Chr{Digit(n)}, tail}) == Digit(n) <> Model.utf8(tail) : List<&2, U32>}:
  +d = Digit(n)
  %Equal.sym(Bool, U32.is_lt(d, 128), True{}, A.le.under(d, 57, 128, digit_hi(n), {==})) :
    {Model.octets(S.point(_, d, S.encode(tail))) == d <> Model.utf8(tail) : List<&2, U32>}
  {==}

def int_digit(+n: U32) -> {Json.num.trans(3, Digit(n)) == 3 : U32}:
  %Equal.sym(Bool, Json.digit(Digit(n)), True{}, digit_ok(n)) : {Bool.pick(U32, Bool.and(_, True{}), 3, Bool.pick(U32, U32.is_eq(Digit(n), 46), 4, Bool.pick(U32, Bool.or(U32.is_eq(Digit(n), 101), U32.is_eq(Digit(n), 69)), 6, 99))) == 3 : U32}
  {==}

def int_lead(+n: U32, pos: {U32.is_lt(0, U32.mod(n, 10)) == True{} : Bool}) -> {Json.num.trans(0, Digit(n)) == 3 : U32}:
  +d = Digit(n)
  +r = U32.to_nat(U32.mod(n, 10))
  +ge = A.le.tag(48, U32.mod(n, 10), 1, 49,
    A.u32.le(1, U32.mod(n, 10), N.succ_le_of_lt(0n, r, A.lt.nat(0, U32.mod(n, 10), pos))), {==}, digit_nat(n))
  +gt = A.le.over(48, 49, d, {==}, ge)
  +g45 = A.le.over(45, 49, d, {==}, ge)
  %Equal.sym(Bool, U32.is_eq(d, 45), False{}, A.ne.gt(d, 45, g45)) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_eq(d, 48), 2, Bool.pick(U32, Json.digit(d), 3, 99))) == 3 : U32}
  %Equal.sym(Bool, U32.is_eq(d, 48), False{}, A.ne.gt(d, 48, gt)) :
    {Bool.pick(U32, _, 2, Bool.pick(U32, Json.digit(d), 3, 99)) == 3 : U32}
  %Equal.sym(Bool, Json.digit(d), True{}, digit_ok(n)) : {Bool.pick(U32, _, 3, 99) == 3 : U32}
  {==}

def extend(+st: U32, +n: U32, +tail: String, step: {Json.num.trans(st, Digit(n)) == 3 : U32}, rest: Num.valid(Model.utf8(tail), 3)) ->
    Num.valid(Model.utf8(SCon{Chr{Digit(n)}, tail}), st):
  %Equal.sym(List<&2, U32>, Model.utf8(SCon{Chr{Digit(n)}, tail}), Digit(n) <> Model.utf8(tail), prepend(n, tail)) : Num.valid(_, st)
  %Equal.sym(U32, Json.num.trans(st, Digit(n)), 3, step) : Sigma<&2, &2, {U32.is_eq(_, 99) == False{} : Bool}, h => Num.valid(Model.utf8(tail), _)>
  ({==}, rest)

def extend_octets(+n: U32, +acc: String, p: V.octets(Model.utf8(acc))) -> V.octets(Model.utf8(SCon{Chr{Digit(n)}, acc})):
  +d = Digit(n)
  %Equal.sym(List<&2, U32>, Model.utf8(SCon{Chr{d}, acc}), d <> Model.utf8(acc), prepend(n, acc)) : V.octets(_)
  (F.and_mask_small(d, 8, {==}, A.lt.nat(d, 256, A.le.under(d, 57, 256, digit_hi(n), {==}))), p)

def octets_step(z: Bool, +g: Nat, +n: U32, +acc: String, p: V.octets(Model.utf8(acc)), next: V.octets(Model.utf8(U32.show.go(g, U32.div(n, 10), SCon{Chr{Digit(n)}, acc})))) ->
    V.octets(Model.utf8(U32.show.fin(g, acc, n, z))):
  match z:
    case True{}: p
    case False{}: next

def octets_go(f: Nat, +n: U32, +acc: String, +p: V.octets(Model.utf8(acc))) -> V.octets(Model.utf8(U32.show.go(f, n, acc))):
  match f:
    case 0n: p
    case 1n+ +g:
      octets_step(U32.is_zero(n), g, n, acc, p, octets_go(g, U32.div(n, 10), SCon{Chr{Digit(n)}, acc}, extend_octets(n, acc, p)))

def octets_show(z: Bool, +n: U32) -> V.octets(Model.utf8(U32.show.if(n, z))):
  match z:
    case True{}: ({==}, Unit{})
    case False{}: octets_go(10n, n, SNil{}, Unit{})

def octets(+n: U32) -> V.octets(Model.utf8(U32.show(n))):
  octets_show(U32.is_zero(n), n)

def show_zero(f: Nat, +acc: String) -> {U32.show.go(f, 0, acc) == acc : String}:
  match f:
    case 0n: {==}
    case 1n+g: {==}

def nonzero(+n: U32, zero: {n == 0 : U32}, nz: {U32.is_zero(n) == False{} : Bool}) -> Empty:
  Dec.false_true(Equal.trans(Bool, False{}, U32.is_zero(n), True{}, Equal.sym(Bool, U32.is_zero(n), False{}, nz),
    Equal.cong(U32, Bool, U32.is_zero, n, 0, zero)))

def positive_at(b: Bool, +n: U32, e: {U32.is_lt(0, n) == b : Bool}, nz: {U32.is_zero(n) == False{} : Bool}) ->
    {U32.is_lt(0, n) == True{} : Bool}:
  match b:
    case True{}: e
    case False{}:
      Empty.absurd({U32.is_lt(0, n) == True{} : Bool}, nonzero(n, Dec.zero_of_le(n, A.not.lt.le(0, n, e)), nz))

def last_digit(+n: U32, nz: {U32.is_zero(n) == False{} : Bool}, qz: {U32.is_zero(U32.div(n, 10)) == True{} : Bool}) ->
    {U32.is_lt(0, U32.mod(n, 10)) == True{} : Bool}:
  +q = U32.div(n, 10)
  +r = U32.mod(n, 10)
  +qn = A.eq.word(q, 0, qz)
  +eq : {U32.add(U32.mul(q, 10), r) == n : U32} = L.u32_div_mul_add_mod(n, 10, {==})
  +en : {r == n : U32} = Equal.trans(U32, r, U32.add(U32.mul(q, 10), r), n,
    Equal.sym(U32, U32.add(U32.mul(q, 10), r), r,
      (%Equal.sym(U32, q, 0, qn) : {U32.add(U32.mul(_, 10), r) == r : U32}; Dec.add_zero(r))), eq)
  %Equal.sym(U32, r, n, en) : {U32.is_lt(0, _) == True{} : Bool}
  positive_at(U32.is_lt(0, n), n, {==}, nz)

def final(qz: Bool, +p: Nat, +n: U32, +acc: String, +nz: {U32.is_zero(n) == False{} : Bool},
    +e: {U32.is_zero(U32.div(n, 10)) == qz : Bool}, rest: Num.valid(Model.utf8(acc), 3),
    next: @hn: {U32.is_zero(U32.div(n, 10)) == False{} : Bool} ->
      Num.valid(Model.utf8(U32.show.go(p, U32.div(n, 10), SCon{Chr{Digit(n)}, acc})), 0)) ->
    Num.valid(Model.utf8(U32.show.fin(p, acc, n, False{})), 0):
  match qz:
    case True{}:
      +q = U32.div(n, 10)
      +s = {SCon{Chr{Digit(n)}, acc} : String}
      %Equal.sym(U32, q, 0, A.eq.word(q, 0, e)) : Num.valid(Model.utf8(U32.show.go(p, _, s)), 0)
      %Equal.sym(String, U32.show.go(p, 0, s), s, show_zero(p, s)) : Num.valid(Model.utf8(_), 0)
      extend(0, n, acc, int_lead(n, last_digit(n, nz, e)), rest)
    case False{}: next(e)

def go(f: Nat, +n: U32, +acc: String,
    +nz: {U32.is_zero(n) == False{} : Bool}, h: {Dec.divide(f, n) == 0 : U32}, +rest: Num.valid(Model.utf8(acc), 3)) ->
    Num.valid(Model.utf8(U32.show.go(f, n, acc)), 0):
  match f:
    case 0n:
      Empty.absurd(Num.valid(Model.utf8(acc), 0), nonzero(n, h, nz))
    case 1n+ +p:
      +q = U32.div(n, 10)
      +s = {SCon{Chr{Digit(n)}, acc} : String}
      %Equal.sym(Bool, U32.is_zero(n), False{}, nz) : Num.valid(Model.utf8(U32.show.fin(p, acc, n, _)), 0)
      final(U32.is_zero(q), p, n, acc, nz, {==}, rest,
        hn => go(p, q, s, hn, h, extend(3, n, acc, int_digit(n), rest)))

def valid_show(z: Bool, +n: U32, e: {U32.is_zero(n) == z : Bool}) -> Num.valid(Model.utf8(U32.show.if(n, z)), 0):
  match z:
    case True{}: ({==}, {==})
    case False{}: go(10n, n, SNil{}, e, Dec.zero_of_le(Dec.divide(10n, n), Dec.divide_zero(n)), {==})

def valid(+n: U32) -> Num.valid(Model.utf8(U32.show(n)), 0):
  valid_show(U32.is_zero(n), n, {==})
