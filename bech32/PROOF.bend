import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./bech32.bend as B32

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def no(h: {False{} == True{} : Bool}) -> Empty:
  %h : disc(_)
  Unit{}

def no2(h: {True{} == False{} : Bool}) -> Empty:
  no(Equal.sym(Bool, True{}, False{}, h))

# Every value is below k.
def All(+k: Nat, xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +t}:
      +Sigma<MNat.lt(x, k), _ => All(k, t)>

def unsome(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{+x}:
      x

def some_inj(-A: Data, +d: A, +a: A, +b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => unsome(A, d, m), Some{a}, Some{b}, e)

def IsSome(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{+x}:
      Unit

def none_some(-A: Data, +x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, e) : IsSome(A, _)
  Unit{}

def and_l(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} _:
      Empty.absurd({False{} == True{} : Bool}, no(e))

def and_r(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} _:
      e
    case False{} _:
      Empty.absurd({b == True{} : Bool}, no(e))

def char_eq(+h: Char, +c: Char, e: {Char.is_eq(h, c) == True{} : Bool}) -> {h == c : Char}:
  match h c:
    case Chr{+x} Chr{+y}:
      en = Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), U32.is_eq(x, y), True{},
        Equal.sym(Bool, U32.is_eq(x, y), Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), Lemmas.u32_is_eq_nat(x, y)), e)
      %Lemmas.u32_to_nat_inj(x, y, MNat.eq_of_is_eq(U32.to_nat(x), U32.to_nat(y), en)) : {Chr{x} == Chr{_} : Char}
      {==}

def Found(+s: String, +c: Char, +x: Nat) -> Data:
  +Sigma<{B32.at(s, x) == c : Char}, _ => MNat.lt(x, B32.len(s))>

def found_succ(+h: Char, +t: String, +c: Char, +i: Nat, f: Found(t, c, i)) -> Found(SCon{h, t}, c, 1n+i):
  (at, lt) = f
  (at, MNat.succ_lt_succ(i, B32.len(t), lt))

def idx.step(hit: Bool, rest: Maybe<&2, Nat>, +h: Char, +t: String, +c: Char, +x: Nat,
  eh: {Char.is_eq(h, c) == hit : Bool}, er: {B32.index(t, c) == rest : Maybe<&2, Nat>},
  e: {B32.index.step(hit, rest) == Some{x} : Maybe<&2, Nat>},
  ih: @i:Nat -> {B32.index(t, c) == Some{i} : Maybe<&2, Nat>} -> Found(t, c, i)) -> Found(SCon{h, t}, c, x):
  match hit rest:
    case True{} _:
      ex = some_inj(Nat, 0n, 0n, x, e)
      %ex : Found(SCon{h, t}, c, _)
      (char_eq(h, c, eh), {==})
    case False{} None{}:
      Empty.absurd(Found(SCon{h, t}, c, x), none_some(Nat, x, e))
    case False{} Some{+i}:
      ex = some_inj(Nat, 0n, 1n+i, x, e)
      %ex : Found(SCon{h, t}, c, _)
      found_succ(h, t, c, i, ih(i, er))

# A character found in s sits at the position index gives, inside s.
def idx(+s: String, +c: Char, +x: Nat, e: {B32.index(s, c) == Some{x} : Maybe<&2, Nat>}) -> Found(s, c, x):
  match s:
    case SNil{}:
      Empty.absurd(Found(SNil{}, c, x), none_some(Nat, x, e))
    case SCon{+h, +t}:
      idx.step(Char.is_eq(h, c), B32.index(t, c), h, t, c, x, {==}, {==}, e, i => ei => idx(t, c, i, ei))

# Facts about one 5-bit value d, checked for every d below 32 by computation.
def is_at(m: Maybe<&2, Nat>, +d: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+i}:
      Nat.is_eq(i, d)

def ok_at(+d: Nat) -> Bool:
  +c = B32.at(B32.charset(), d)
  Bool.and(is_at(B32.index(B32.charset(), c), d),
    Bool.and(Bool.not(B32.is_upper(c)), Bool.not(Char.is_eq(c, '1'))))

def chk(k: Nat, +d: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+j:
      Bool.and(ok_at(d), chk(j, 1n+d))

def from_chk(+k: Nat, +x: Nat, +d: Nat, h: {chk(k, d) == True{} : Bool}, hx: MNat.lt(x, k)) -> {ok_at(Nat.add(x, d)) == True{} : Bool}:
  match k x:
    case 0n _:
      Empty.absurd({ok_at(Nat.add(x, d)) == True{} : Bool}, MNat.lt_zero(x, hx))
    case 1n+j 0n:
      and_l(ok_at(d), chk(j, 1n+d), h)
    case 1n+j 1n+y:
      %MNat.add_succ(y, d) : {ok_at(_) == True{} : Bool}
      from_chk(j, y, 1n+d, and_r(ok_at(d), chk(j, 1n+d), h), MNat.lt_of_succ_lt_succ(y, j, hx))

def ok_digit(+d: Nat, hd: MNat.lt(d, 32n)) -> {ok_at(d) == True{} : Bool}:
  %MNat.add_zero(d) : {ok_at(_) == True{} : Bool}
  from_chk(32n, d, 0n, {==}, hd)

def not_true(+x: Bool, e: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(e))
    case False{}:
      {==}

def is_at_some(m: Maybe<&2, Nat>, +d: Nat, h: {is_at(m, d) == True{} : Bool}) -> {m == Some{d} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{d} : Maybe<&2, Nat>}, no(h))
    case Some{+i}:
      %MNat.eq_of_is_eq(i, d, h) : {Some{i} == Some{_} : Maybe<&2, Nat>}
      {==}

def idx_at(+d: Nat, hd: MNat.lt(d, 32n)) -> {B32.index(B32.charset(), B32.at(B32.charset(), d)) == Some{d} : Maybe<&2, Nat>}:
  +c = B32.at(B32.charset(), d)
  is_at_some(B32.index(B32.charset(), c), d,
    and_l(is_at(B32.index(B32.charset(), c), d), Bool.and(Bool.not(B32.is_upper(c)), Bool.not(Char.is_eq(c, '1'))), ok_digit(d, hd)))

def char_ok_r(+d: Nat, hd: MNat.lt(d, 32n)) -> {Bool.and(Bool.not(B32.is_upper(B32.at(B32.charset(), d))), Bool.not(Char.is_eq(B32.at(B32.charset(), d), '1'))) == True{} : Bool}:
  +c = B32.at(B32.charset(), d)
  and_r(is_at(B32.index(B32.charset(), c), d), Bool.and(Bool.not(B32.is_upper(c)), Bool.not(Char.is_eq(c, '1'))), ok_digit(d, hd))

# Charset characters are never uppercase and never '1'.
def not_upper(+d: Nat, hd: MNat.lt(d, 32n)) -> {B32.is_upper(B32.at(B32.charset(), d)) == False{} : Bool}:
  +c = B32.at(B32.charset(), d)
  not_true(B32.is_upper(c), and_l(Bool.not(B32.is_upper(c)), Bool.not(Char.is_eq(c, '1')), char_ok_r(d, hd)))

def not_one(+d: Nat, hd: MNat.lt(d, 32n)) -> {Char.is_eq(B32.at(B32.charset(), d), '1') == False{} : Bool}:
  +c = B32.at(B32.charset(), d)
  not_true(Char.is_eq(c, '1'), and_r(Bool.not(B32.is_upper(c)), Bool.not(Char.is_eq(c, '1')), char_ok_r(d, hd)))

# XOR cancels. The proof follows the bits, so the checker does not enumerate the pairs.
def low(n: Nat, +b: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+j:
      Nat.add(Nat.mod(b, 2n), Nat.mul(2n, low(j, Nat.div(b, 2n))))

def bit(+a: Nat, +b: Nat) -> Nat:
  Nat.mod(Nat.add(Nat.mod(a, 2n), Nat.mod(b, 2n)), 2n)

def bit_back(+x: Nat, +y: Nat, hx: MNat.lt(x, 2n), hy: MNat.lt(y, 2n)) -> {Nat.mod(Nat.add(Nat.mod(Nat.add(x, y), 2n), x), 2n) == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 2n+j:
      Empty.absurd({Nat.mod(Nat.add(Nat.mod(Nat.add(0n, 2n+j), 2n), 0n), 2n) == 2n+j : Nat}, MNat.lt_zero(j, hy))
    case 1n 0n:
      {==}
    case 1n 1n:
      {==}
    case 1n 2n+j:
      Empty.absurd({Nat.mod(Nat.add(Nat.mod(Nat.add(1n, 2n+j), 2n), 1n), 2n) == 2n+j : Nat}, MNat.lt_zero(j, hy))
    case 2n+i _:
      Empty.absurd({Nat.mod(Nat.add(Nat.mod(Nat.add(2n+i, y), 2n), 2n+i), 2n) == y : Nat}, MNat.lt_zero(i, hx))

def bit_front(+x: Nat, +y: Nat, hx: MNat.lt(x, 2n), hy: MNat.lt(y, 2n)) -> {Nat.mod(Nat.add(x, Nat.mod(Nat.add(y, x), 2n)), 2n) == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 2n+j:
      Empty.absurd({Nat.mod(Nat.add(0n, Nat.mod(Nat.add(2n+j, 0n), 2n)), 2n) == 2n+j : Nat}, MNat.lt_zero(j, hy))
    case 1n 0n:
      {==}
    case 1n 1n:
      {==}
    case 1n 2n+j:
      Empty.absurd({Nat.mod(Nat.add(1n, Nat.mod(Nat.add(2n+j, 1n), 2n)), 2n) == 2n+j : Nat}, MNat.lt_zero(j, hy))
    case 2n+i _:
      Empty.absurd({Nat.mod(Nat.add(2n+i, Nat.mod(Nat.add(y, 2n+i), 2n)), 2n) == y : Nat}, MNat.lt_zero(i, hx))

# The low bit and the rest of c + 2r, for a bit c.
def head_mod(+a: Nat, +b: Nat, +r: Nat) -> {Nat.mod(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n) == bit(a, b) : Nat}:
  Equal.trans(Nat, Nat.mod(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n), Nat.mod(bit(a, b), 2n), bit(a, b),
    MNat.add_mul_mod_self_left(bit(a, b), 2n, r), MNat.mod_mod(Nat.add(Nat.mod(a, 2n), Nat.mod(b, 2n)), 2n))

def head_div(+c: Nat, +r: Nat, hc: MNat.lt(c, 2n)) -> {Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n) == r : Nat}:
  %Equal.sym(Nat, Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n), Nat.add(Nat.div(c, 2n), r), MNat.add_mul_div_left(c, r, 1n)) : {_ == r : Nat}
  %Equal.sym(Nat, Nat.div(c, 2n), 0n, MNat.div_eq_zero_of_le(c, 1n, MNat.le_of_lt_succ(c, 1n, hc))) : {Nat.add(_, r) == r : Nat}
  MNat.zero_add(r)

def bit_cons(+m1: Nat, +m2: Nat, +r1: Nat, +r2: Nat, em: {m1 == m2 : Nat}, er: {r1 == r2 : Nat}) -> {Nat.add(m1, Nat.mul(2n, r1)) == Nat.add(m2, Nat.mul(2n, r2)) : Nat}:
  %Equal.sym(Nat, m1, m2, em) : {Nat.add(_, Nat.mul(2n, r1)) == Nat.add(m2, Nat.mul(2n, r2)) : Nat}
  %Equal.sym(Nat, r1, r2, er) : {Nat.add(m2, Nat.mul(2n, _)) == Nat.add(m2, Nat.mul(2n, r2)) : Nat}
  {==}

def em_back(+a: Nat, +b: Nat, +r: Nat) -> {Nat.mod(Nat.add(Nat.mod(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n), Nat.mod(a, 2n)), 2n) == Nat.mod(b, 2n) : Nat}:
  %Equal.sym(Nat, Nat.mod(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n), bit(a, b), head_mod(a, b, r)) : {Nat.mod(Nat.add(_, Nat.mod(a, 2n)), 2n) == Nat.mod(b, 2n) : Nat}
  bit_back(Nat.mod(a, 2n), Nat.mod(b, 2n), MNat.mod_lt(a, 1n), MNat.mod_lt(b, 1n))

def em_front(+a: Nat, +b: Nat, +r: Nat) -> {Nat.mod(Nat.add(Nat.mod(a, 2n), Nat.mod(Nat.add(bit(b, a), Nat.mul(2n, r)), 2n)), 2n) == Nat.mod(b, 2n) : Nat}:
  %Equal.sym(Nat, Nat.mod(Nat.add(bit(b, a), Nat.mul(2n, r)), 2n), bit(b, a), head_mod(b, a, r)) : {Nat.mod(Nat.add(Nat.mod(a, 2n), _), 2n) == Nat.mod(b, 2n) : Nat}
  bit_front(Nat.mod(a, 2n), Nat.mod(b, 2n), MNat.mod_lt(a, 1n), MNat.mod_lt(b, 1n))

def er_back(+j: Nat, +c: Nat, +r: Nat, +a: Nat, +t: Nat, hc: MNat.lt(c, 2n), ih: {B32.xor.go(j, r, a) == t : Nat}) -> {B32.xor.go(j, Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n), a) == t : Nat}:
  %Equal.sym(Nat, Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n), r, head_div(c, r, hc)) : {B32.xor.go(j, _, a) == t : Nat}
  ih

def er_front(+j: Nat, +c: Nat, +r: Nat, +a: Nat, +t: Nat, hc: MNat.lt(c, 2n), ih: {B32.xor.go(j, a, r) == t : Nat}) -> {B32.xor.go(j, a, Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n)) == t : Nat}:
  %Equal.sym(Nat, Nat.div(Nat.add(c, Nat.mul(2n, r)), 2n), r, head_div(c, r, hc)) : {B32.xor.go(j, a, _) == t : Nat}
  ih

def back(+n: Nat, +a: Nat, +b: Nat) -> {B32.xor.go(n, B32.xor.go(n, a, b), a) == low(n, b) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +r = B32.xor.go(j, Nat.div(a, 2n), Nat.div(b, 2n))
      bit_cons(Nat.mod(Nat.add(Nat.mod(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n), Nat.mod(a, 2n)), 2n), Nat.mod(b, 2n),
        B32.xor.go(j, Nat.div(Nat.add(bit(a, b), Nat.mul(2n, r)), 2n), Nat.div(a, 2n)), low(j, Nat.div(b, 2n)),
        em_back(a, b, r),
        er_back(j, bit(a, b), r, Nat.div(a, 2n), low(j, Nat.div(b, 2n)), MNat.mod_lt(Nat.add(Nat.mod(a, 2n), Nat.mod(b, 2n)), 1n), back(j, Nat.div(a, 2n), Nat.div(b, 2n))))

def front(+n: Nat, +a: Nat, +b: Nat) -> {B32.xor.go(n, a, B32.xor.go(n, b, a)) == low(n, b) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +r = B32.xor.go(j, Nat.div(b, 2n), Nat.div(a, 2n))
      bit_cons(Nat.mod(Nat.add(Nat.mod(a, 2n), Nat.mod(Nat.add(bit(b, a), Nat.mul(2n, r)), 2n)), 2n), Nat.mod(b, 2n),
        B32.xor.go(j, Nat.div(a, 2n), Nat.div(Nat.add(bit(b, a), Nat.mul(2n, r)), 2n)), low(j, Nat.div(b, 2n)),
        em_front(a, b, r),
        er_front(j, bit(b, a), r, Nat.div(a, 2n), low(j, Nat.div(b, 2n)), MNat.mod_lt(Nat.add(Nat.mod(b, 2n), Nat.mod(a, 2n)), 1n), front(j, Nat.div(a, 2n), Nat.div(b, 2n))))

def p2(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+j:
      Nat.mul(2n, p2(j))

def grow.head(+c: Nat, +r: Nat, hc: MNat.lt(c, 2n)) -> MNat.lt(Nat.add(c, Nat.mul(2n, r)), Nat.mul(2n, 1n+r)):
  %Equal.sym(Nat, Nat.mul(2n, 1n+r), Nat.add(Nat.mul(2n, r), 2n), MNat.mul_succ(2n, r)) : MNat.lt(Nat.add(c, Nat.mul(2n, r)), _)
  %MNat.add_comm(2n, Nat.mul(2n, r)) : MNat.lt(Nat.add(c, Nat.mul(2n, r)), _)
  MNat.add_lt_add_right(c, 2n, Nat.mul(2n, r), hc)

def grow(+c: Nat, +r: Nat, +p: Nat, hc: MNat.lt(c, 2n), hr: MNat.lt(r, p)) -> MNat.lt(Nat.add(c, Nat.mul(2n, r)), Nat.mul(2n, p)):
  MNat.lt_of_lt_of_le(Nat.add(c, Nat.mul(2n, r)), Nat.mul(2n, 1n+r), Nat.mul(2n, p), grow.head(c, r, hc),
    MNat.mul_le_mul_left(1n+r, p, 2n, MNat.succ_le_of_lt(r, p, hr)))

# go keeps n bits.
def bound(+n: Nat, +a: Nat, +b: Nat) -> MNat.lt(B32.xor.go(n, a, b), p2(n)):
  match n:
    case 0n:
      {==}
    case 1n+j:
      grow(bit(a, b), B32.xor.go(j, Nat.div(a, 2n), Nat.div(b, 2n)), p2(j),
        MNat.mod_lt(Nat.add(Nat.mod(a, 2n), Nat.mod(b, 2n)), 1n), bound(j, Nat.div(a, 2n), Nat.div(b, 2n)))

# Five bits rebuild every value below 32, checked by computation.
def low_ok(+d: Nat) -> Bool:
  Nat.is_eq(Nat.mod(low(5n, d), 32n), d)

def low_chk(k: Nat, +d: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+j:
      Bool.and(low_ok(d), low_chk(j, 1n+d))

def from_low(+k: Nat, +x: Nat, +d: Nat, h: {low_chk(k, d) == True{} : Bool}, hx: MNat.lt(x, k)) -> {low_ok(Nat.add(x, d)) == True{} : Bool}:
  match k x:
    case 0n _:
      Empty.absurd({low_ok(Nat.add(x, d)) == True{} : Bool}, MNat.lt_zero(x, hx))
    case 1n+j 0n:
      and_l(low_ok(d), low_chk(j, 1n+d), h)
    case 1n+j 1n+y:
      %MNat.add_succ(y, d) : {low_ok(_) == True{} : Bool}
      from_low(j, y, 1n+d, and_r(low_ok(d), low_chk(j, 1n+d), h), MNat.lt_of_succ_lt_succ(y, j, hx))

def low_digit(+d: Nat, hd: MNat.lt(d, 32n)) -> {low_ok(d) == True{} : Bool}:
  %MNat.add_zero(d) : {low_ok(_) == True{} : Bool}
  from_low(32n, d, 0n, {==}, hd)

def xor_back(+s: Nat, +k: Nat, hs: MNat.lt(s, 32n), hk: MNat.lt(k, 32n)) -> {B32.xor(B32.xor(s, k), s) == k : Nat}:
  %Equal.sym(Nat, Nat.mod(B32.xor.go(5n, s, k), 32n), B32.xor.go(5n, s, k), MNat.mod_eq_of_lt(B32.xor.go(5n, s, k), 32n, bound(5n, s, k))) : {Nat.mod(B32.xor.go(5n, _, s), 32n) == k : Nat}
  %Equal.sym(Nat, B32.xor.go(5n, B32.xor.go(5n, s, k), s), low(5n, k), back(5n, s, k)) : {Nat.mod(_, 32n) == k : Nat}
  MNat.eq_of_is_eq(Nat.mod(low(5n, k), 32n), k, low_digit(k, hk))

def xor_front(+s: Nat, +k: Nat, hs: MNat.lt(s, 32n), hk: MNat.lt(k, 32n)) -> {B32.xor(s, B32.xor(k, s)) == k : Nat}:
  %Equal.sym(Nat, Nat.mod(B32.xor.go(5n, k, s), 32n), B32.xor.go(5n, k, s), MNat.mod_eq_of_lt(B32.xor.go(5n, k, s), 32n, bound(5n, k, s))) : {Nat.mod(B32.xor.go(5n, s, _), 32n) == k : Nat}
  %Equal.sym(Nat, B32.xor.go(5n, s, B32.xor.go(5n, k, s)), low(5n, k), front(5n, s, k)) : {Nat.mod(_, 32n) == k : Nat}
  MNat.eq_of_is_eq(Nat.mod(low(5n, k), 32n), k, low_digit(k, hk))

def L(xs: List<&2, Nat>) -> Nat:
  List.length(&2, Nat, xs)

def zero_succ(+n: Nat, e: {0n == 1n+n : Nat}) -> Empty:
  MNat.zero_ne_succ(n, e)

def len_xors(+xs: List<&2, Nat>, +ys: List<&2, Nat>, e: {L(xs) == L(ys) : Nat}) -> {L(B32.xors(xs, ys)) == L(xs) : Nat}:
  match xs ys:
    case Nil{} _:
      {==}
    case Con{+x, +xt} Nil{}:
      Empty.absurd({L(B32.xors(Con{x, xt}, Nil{})) == L(Con{x, xt}) : Nat}, zero_succ(L(xt), Equal.sym(Nat, 1n+L(xt), 0n, e)))
    case Con{+x, +xt} Con{+y, +yt}:
      %Equal.sym(Nat, L(B32.xors(xt, yt)), L(xt), len_xors(xt, yt, MNat.succ_inj(L(xt), L(yt), e))) : {1n+_ == 1n+L(xt) : Nat}
      {==}

def all_xors(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> All(32n, B32.xors(xs, ys)):
  match xs ys:
    case Con{+x, +xt} Con{+y, +yt}:
      (MNat.mod_lt(B32.xor.go(5n, x, y), 31n), all_xors(xt, yt))
    case Con{+x, +xt} Nil{}:
      Unit{}
    case Nil{} _:
      Unit{}

def len_gen(+i: Nat) -> {L(B32.gen(i)) == 6n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+j:
      {==}

def len_mix(+bit: Nat, +i: Nat, +st: List<&2, Nat>, +h: {L(st) == 6n : Nat}) -> {L(B32.mix(bit, i, st)) == 6n : Nat}:
  match bit:
    case 0n:
      h
    case 1n+q:
      %Equal.sym(Nat, L(B32.xors(st, B32.gen(i))), L(st), len_xors(st, B32.gen(i), Equal.trans(Nat, L(st), 6n, L(B32.gen(i)), h, Equal.sym(Nat, L(B32.gen(i)), 6n, len_gen(i))))) :
        {_ == 6n : Nat}
      h

def all_mix(+bit: Nat, +i: Nat, +st: List<&2, Nat>, h: All(32n, st)) -> All(32n, B32.mix(bit, i, st)):
  match bit:
    case 0n:
      h
    case 1n+q:
      all_xors(st, B32.gen(i))

def len_mix_all(+b: Nat, +st: List<&2, Nat>, +h: {L(st) == 6n : Nat}) -> {L(B32.mix.all(b, st)) == 6n : Nat}:
  +b1 = Nat.div(b, 2n)
  +b2 = Nat.div(b1, 2n)
  +b3 = Nat.div(b2, 2n)
  +b4 = Nat.div(b3, 2n)
  +m0 = B32.mix(Nat.mod(b, 2n), 0n, st)
  +m1 = B32.mix(Nat.mod(b1, 2n), 1n, m0)
  +m2 = B32.mix(Nat.mod(b2, 2n), 2n, m1)
  +m3 = B32.mix(Nat.mod(b3, 2n), 3n, m2)
  len_mix(Nat.mod(b4, 2n), 4n, m3, len_mix(Nat.mod(b3, 2n), 3n, m2, len_mix(Nat.mod(b2, 2n), 2n, m1,
    len_mix(Nat.mod(b1, 2n), 1n, m0, len_mix(Nat.mod(b, 2n), 0n, st, h)))))

def all_mix_all(+b: Nat, +st: List<&2, Nat>, h: All(32n, st)) -> All(32n, B32.mix.all(b, st)):
  +b1 = Nat.div(b, 2n)
  +b2 = Nat.div(b1, 2n)
  +b3 = Nat.div(b2, 2n)
  +b4 = Nat.div(b3, 2n)
  +m0 = B32.mix(Nat.mod(b, 2n), 0n, st)
  +m1 = B32.mix(Nat.mod(b1, 2n), 1n, m0)
  +m2 = B32.mix(Nat.mod(b2, 2n), 2n, m1)
  +m3 = B32.mix(Nat.mod(b3, 2n), 3n, m2)
  all_mix(Nat.mod(b4, 2n), 4n, m3, all_mix(Nat.mod(b3, 2n), 3n, m2, all_mix(Nat.mod(b2, 2n), 2n, m1,
    all_mix(Nat.mod(b1, 2n), 1n, m0, all_mix(Nat.mod(b, 2n), 0n, st, h)))))

def len_snoc(+xs: List<&2, Nat>, +x: Nat) -> {L(List.append(&2, Nat, xs, [x])) == 1n+L(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      %Equal.sym(Nat, L(List.append(&2, Nat, t, [x])), 1n+L(t), len_snoc(t, x)) : {1n+_ == 1n+1n+L(t) : Nat}
      {==}

def len_step(+st: List<&2, Nat>, +v: Nat, +h: {L(st) == 6n : Nat}) -> {L(B32.step(st, v)) == 6n : Nat}:
  match st:
    case Nil{}:
      Empty.absurd({L(B32.step(Nil{}, v)) == 6n : Nat}, zero_succ(5n, h))
    case Con{+b, +rest}:
      +r2 = List.append(&2, Nat, rest, [Nat.mod(v, 32n)])
      len_mix_all(b, r2, Equal.trans(Nat, L(r2), 1n+L(rest), 6n, len_snoc(rest, Nat.mod(v, 32n)), h))

def all_app(+k: Nat, +xs: List<&2, Nat>, +ys: List<&2, Nat>, +ax: All(k, xs), +ay: All(k, ys)) ->
  All(k, List.append(&2, Nat, xs, ys)):
  match xs:
    case Nil{}:
      ay
    case Con{+x, +t}:
      (+hx, +at) = ax
      (hx, all_app(k, t, ys, at, ay))

def all_step(+st: List<&2, Nat>, +v: Nat, +h: All(32n, st)) -> All(32n, B32.step(st, v)):
  match st:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      (+hb, +hr) = h
      all_mix_all(b, List.append(&2, Nat, rest, [Nat.mod(v, 32n)]),
        all_app(32n, rest, [Nat.mod(v, 32n)], hr, (MNat.mod_lt(v, 31n), Unit{})))

def len_poly(+xs: List<&2, Nat>, +st: List<&2, Nat>, +h: {L(st) == 6n : Nat}) -> {L(B32.polymod(xs, st)) == 6n : Nat}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      len_poly(t, B32.step(st, x), len_step(st, x, h))

def all_poly(+xs: List<&2, Nat>, +st: List<&2, Nat>, +h: All(32n, st)) -> All(32n, B32.polymod(xs, st)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      all_poly(t, B32.step(st, x), all_step(st, x, h))

def init_all() -> All(32n, [0n, 0n, 0n, 0n, 0n, 1n]):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def pre(+hrp: String, +data: List<&2, Nat>) -> List<&2, Nat>:
  List.append(&2, Nat, List.append(&2, Nat, B32.high(hrp), Con{0n, B32.low(hrp)}),
    List.append(&2, Nat, data, [0n, 0n, 0n, 0n, 0n, 0n]))

def len_state(+hrp: String, +data: List<&2, Nat>) -> {L(B32.state(hrp, data)) == 6n : Nat}:
  len_poly(pre(hrp, data), [0n, 0n, 0n, 0n, 0n, 1n], {==})

def all_state(+hrp: String, +data: List<&2, Nat>) -> All(32n, B32.state(hrp, data)):
  all_poly(pre(hrp, data), [0n, 0n, 0n, 0n, 0n, 1n], init_all())

def len_const(+v: B32.Variant) -> {L(B32.constant(v)) == 6n : Nat}:
  match v:
    case B32.Bech32{}:
      {==}
    case B32.Bech32m{}:
      {==}

def all_const(+v: B32.Variant) -> All(32n, B32.constant(v)):
  match v:
    case B32.Bech32{}:
      init_all()
    case B32.Bech32m{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# XOR with the same symbols twice gives the symbols back.
def canc_back(+s: List<&2, Nat>, +k: List<&2, Nat>, +as: All(32n, s), +ak: All(32n, k), +e: {L(s) == L(k) : Nat}) ->
  {B32.xors(B32.xors(s, k), s) == k : List<&2, Nat>}:
  match s k:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xt} Con{+y, +yt}:
      (+hx, +axt) = as
      (+hy, +ayt) = ak
      %xor_back(x, y, hx, hy) : {Con{B32.xor(B32.xor(x, y), x), B32.xors(B32.xors(xt, yt), xt)} == Con{_, yt} : List<&2, Nat>}
      %canc_back(xt, yt, axt, ayt, MNat.succ_inj(L(xt), L(yt), e)) : {Con{B32.xor(B32.xor(x, y), x), B32.xors(B32.xors(xt, yt), xt)} == Con{B32.xor(B32.xor(x, y), x), _} : List<&2, Nat>}
      {==}
    case Nil{} Con{+y, +yt}:
      Empty.absurd({B32.xors(B32.xors(Nil{}, Con{y, yt}), Nil{}) == Con{y, yt} : List<&2, Nat>}, zero_succ(L(yt), e))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({B32.xors(B32.xors(Con{x, xt}, Nil{}), Con{x, xt}) == Nil{} : List<&2, Nat>}, zero_succ(L(xt), Equal.sym(Nat, 1n+L(xt), 0n, e)))

def canc_front(+s: List<&2, Nat>, +k: List<&2, Nat>, +as: All(32n, s), +ak: All(32n, k), +e: {L(s) == L(k) : Nat}) ->
  {B32.xors(s, B32.xors(k, s)) == k : List<&2, Nat>}:
  match s k:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xt} Con{+y, +yt}:
      (+hx, +axt) = as
      (+hy, +ayt) = ak
      %xor_front(x, y, hx, hy) : {Con{B32.xor(x, B32.xor(y, x)), B32.xors(xt, B32.xors(yt, xt))} == Con{_, yt} : List<&2, Nat>}
      %canc_front(xt, yt, axt, ayt, MNat.succ_inj(L(xt), L(yt), e)) : {Con{B32.xor(x, B32.xor(y, x)), B32.xors(xt, B32.xors(yt, xt))} == Con{B32.xor(x, B32.xor(y, x)), _} : List<&2, Nat>}
      {==}
    case Nil{} Con{+y, +yt}:
      Empty.absurd({B32.xors(Nil{}, B32.xors(Con{y, yt}, Nil{})) == Con{y, yt} : List<&2, Nat>}, zero_succ(L(yt), e))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({B32.xors(Con{x, xt}, B32.xors(Nil{}, Con{x, xt})) == Nil{} : List<&2, Nat>}, zero_succ(L(xt), Equal.sym(Nat, 1n+L(xt), 0n, e)))

def or_false_l(+a: Bool, +b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no2(e))
    case False{}:
      {==}

def or_false_r(+a: Bool, +b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, no2(e))
    case False{}:
      e

def len_text(+ds: List<&2, Nat>) -> {B32.len(B32.text(ds)) == L(ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      %Equal.sym(Nat, B32.len(B32.text(t)), L(t), len_text(t)) : {1n+_ == 1n+L(t) : Nat}
      {==}

def len_app(+h: String, +t: String) -> {B32.len(String.append(h, t)) == Nat.add(B32.len(h), B32.len(t)) : Nat}:
  match h:
    case SNil{}:
      {==}
    case SCon{+c, +r}:
      %Equal.sym(Nat, B32.len(String.append(r, t)), Nat.add(B32.len(r), B32.len(t)), len_app(r, t)) :
        {1n+_ == 1n+Nat.add(B32.len(r), B32.len(t)) : Nat}
      {==}

def or_assoc(+a: Bool, +b: Bool, +c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def upper_app(+h: String, +t: String) -> {B32.any.upper(String.append(h, t)) == Bool.or(B32.any.upper(h), B32.any.upper(t)) : Bool}:
  match h:
    case SNil{}:
      {==}
    case SCon{+c, +r}:
      %Equal.sym(Bool, B32.any.upper(String.append(r, t)), Bool.or(B32.any.upper(r), B32.any.upper(t)), upper_app(r, t)) :
        {Bool.or(B32.is_upper(c), _) == Bool.or(Bool.or(B32.is_upper(c), B32.any.upper(r)), B32.any.upper(t)) : Bool}
      or_assoc(B32.is_upper(c), B32.any.upper(r), B32.any.upper(t))

def upper_text(+ds: List<&2, Nat>, +ad: All(32n, ds)) -> {B32.any.upper(B32.text(ds)) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (+hd, +at) = ad
      %Equal.sym(Bool, B32.is_upper(B32.at(B32.charset(), d)), False{}, not_upper(d, hd)) :
        {Bool.or(_, B32.any.upper(B32.text(t))) == False{} : Bool}
      upper_text(t, at)

def lower_char_id(up: Bool, +c: Char, e: {up == False{} : Bool}) -> {B32.lower.char(up, c) == c : Char}:
  match up:
    case True{}:
      Empty.absurd({B32.lower.char(True{}, c) == c : Char}, no2(e))
    case False{}:
      {==}

# A string with no uppercase letter is its own lowercase.
def lower_id(+s: String, +e: {B32.any.upper(s) == False{} : Bool}) -> {B32.lower(s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      ec = or_false_l(B32.is_upper(c), B32.any.upper(t), e)
      et = or_false_r(B32.is_upper(c), B32.any.upper(t), e)
      %lower_char_id(B32.is_upper(c), c, ec) : {SCon{B32.lower.char(B32.is_upper(c), c), B32.lower(t)} == SCon{_, t} : String}
      %lower_id(t, et) : {SCon{B32.lower.char(B32.is_upper(c), c), B32.lower(t)} == SCon{B32.lower.char(B32.is_upper(c), c), _} : String}
      {==}

def pick_false(+c: Char, +t: String, e: {Char.is_eq(c, '1') == False{} : Bool}) ->
  {Bool.pick(Maybe<&2, B32.Cut>, Char.is_eq(c, '1'), Some{B32.Cut{SNil{}, t}}, None{}) == None{} : Maybe<&2, B32.Cut>}:
  %Equal.sym(Bool, Char.is_eq(c, '1'), False{}, e) : {Bool.pick(Maybe<&2, B32.Cut>, _, Some{B32.Cut{SNil{}, t}}, None{}) == None{} : Maybe<&2, B32.Cut>}
  {==}

# Charset text holds no '1', so it has no cut.
def cut_text(+ds: List<&2, Nat>, +ad: All(32n, ds)) -> {B32.cut(B32.text(ds)) == None{} : Maybe<&2, B32.Cut>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (+hd, +at) = ad
      +c = B32.at(B32.charset(), d)
      %Equal.sym(Maybe<&2, B32.Cut>, B32.cut(B32.text(t)), None{}, cut_text(t, at)) :
        {B32.cut.step(c, B32.text(t), _) == None{} : Maybe<&2, B32.Cut>}
      pick_false(c, B32.text(t), not_one(d, hd))

def cut_app(+h: String, +t: String, e: {B32.cut(t) == None{} : Maybe<&2, B32.Cut>}) ->
  {B32.cut(String.append(h, SCon{'1', t})) == Some{B32.Cut{h, t}} : Maybe<&2, B32.Cut>}:
  match h:
    case SNil{}:
      %Equal.sym(Maybe<&2, B32.Cut>, B32.cut(t), None{}, e) : {B32.cut.step('1', t, _) == Some{B32.Cut{SNil{}, t}} : Maybe<&2, B32.Cut>}
      {==}
    case SCon{+c, +r}:
      %Equal.sym(Maybe<&2, B32.Cut>, B32.cut(String.append(r, SCon{'1', t})), Some{B32.Cut{r, t}}, cut_app(r, t, e)) :
        {B32.cut.step(c, String.append(r, SCon{'1', t}), _) == Some{B32.Cut{SCon{c, r}, t}} : Maybe<&2, B32.Cut>}
      {==}

def take_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {List.take(&2, Nat, List.append(&2, Nat, xs, ys), L(xs)) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +t}:
          {==}
    case Con{+x, +t}:
      %take_app(t, ys) : {Con{x, List.take(&2, Nat, List.append(&2, Nat, t, ys), L(t))} == Con{x, _} : List<&2, Nat>}
      {==}

def drop_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {List.drop(&2, Nat, List.append(&2, Nat, xs, ys), L(xs)) == ys : List<&2, Nat>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +t}:
          {==}
    case Con{+x, +t}:
      drop_app(t, ys)

def text_digits(+ds: List<&2, Nat>, +ad: All(32n, ds)) -> {B32.digits(B32.text(ds)) == Some{ds} : Maybe<&2, List<&2, Nat>>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (+hd, +at) = ad
      %Equal.sym(Maybe<&2, Nat>, B32.index(B32.charset(), B32.at(B32.charset(), d)), Some{d}, idx_at(d, hd)) :
        {B32.digits.cons(_, B32.digits(B32.text(t))) == Some{Con{d, t}} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Maybe<&2, List<&2, Nat>>, B32.digits(B32.text(t)), Some{t}, text_digits(t, at)) :
        {B32.digits.cons(Some{d}, _) == Some{Con{d, t}} : Maybe<&2, List<&2, Nat>>}
      {==}

def DT(+s: String, +ds: List<&2, Nat>) -> Data:
  +Sigma<{B32.text(ds) == s : String}, _ => All(32n, ds)>

def cons_eq(+x: Nat, +u: List<&2, Nat>, +c: Char, +t: String, fa: {B32.at(B32.charset(), x) == c : Char}, gt: {B32.text(u) == t : String}) ->
  {B32.text(Con{x, u}) == SCon{c, t} : String}:
  %fa : {SCon{B32.at(B32.charset(), x), B32.text(u)} == SCon{_, t} : String}
  %gt : {SCon{B32.at(B32.charset(), x), B32.text(u)} == SCon{B32.at(B32.charset(), x), _} : String}
  {==}

def dt.build(+x: Nat, +u: List<&2, Nat>, +c: Char, +t: String, f: Found(B32.charset(), c, x), g: DT(t, u)) -> DT(SCon{c, t}, Con{x, u}):
  (+fa, +fl) = f
  (+gt, +ga) = g
  (cons_eq(x, u, c, t, fa, gt), (fl, ga))

def dt.step(dm: Maybe<&2, Nat>, rest: Maybe<&2, List<&2, Nat>>, +c: Char, +t: String, +ds: List<&2, Nat>,
  ed: {B32.index(B32.charset(), c) == dm : Maybe<&2, Nat>}, er: {B32.digits(t) == rest : Maybe<&2, List<&2, Nat>>},
  e: {B32.digits.cons(dm, rest) == Some{ds} : Maybe<&2, List<&2, Nat>>},
  ih: @u:List<&2, Nat> -> {B32.digits(t) == Some{u} : Maybe<&2, List<&2, Nat>>} -> DT(t, u)) -> DT(SCon{c, t}, ds):
  match dm rest:
    case Some{+x} Some{+u}:
      eds = some_inj(List<&2, Nat>, Nil{}, Con{x, u}, ds, e)
      %eds : DT(SCon{c, t}, _)
      dt.build(x, u, c, t, idx(B32.charset(), c, x, ed), ih(u, er))
    case Some{+x} None{}:
      Empty.absurd(DT(SCon{c, t}, ds), none_some(List<&2, Nat>, ds, e))
    case None{} _:
      Empty.absurd(DT(SCon{c, t}, ds), none_some(List<&2, Nat>, ds, e))

# Text that digits accepts is the text of the values it returns, all below 32.
def digits_text(+s: String, +ds: List<&2, Nat>, e: {B32.digits(s) == Some{ds} : Maybe<&2, List<&2, Nat>>}) -> DT(s, ds):
  match s:
    case SNil{}:
      eds = some_inj(List<&2, Nat>, Nil{}, Nil{}, ds, e)
      %eds : DT(SNil{}, _)
      ({==}, Unit{})
    case SCon{+c, +t}:
      dt.step(B32.index(B32.charset(), c), B32.digits(t), c, t, ds, {==}, {==}, e, u => eu => digits_text(t, u, eu))

def fives_all(+xs: List<&2, Nat>, f: Laws.Fives(xs)) -> All(32n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (hx, ht) = f
      (hx, fives_all(t, ht))

def variant_ok(+v: B32.Variant, +hrp: String, +data: List<&2, Nat>) ->
  {B32.match.variant(B32.eqs(B32.constant(v), B32.constant(B32.Bech32{})), B32.eqs(B32.constant(v), B32.constant(B32.Bech32m{})), hrp, data) == Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}:
  match v:
    case B32.Bech32{}:
      {==}
    case B32.Bech32m{}:
      {==}

def len_enc(+h: String, +d: List<&2, Nat>, +c: List<&2, Nat>, +lc: {L(c) == 6n : Nat}) ->
  {B32.len(String.append(h, SCon{'1', B32.text(List.append(&2, Nat, d, c))})) == Nat.add(Nat.add(B32.len(h), L(d)), 7n) : Nat}:
  +dc = List.append(&2, Nat, d, c)
  %Equal.sym(Nat, B32.len(String.append(h, SCon{'1', B32.text(dc)})), Nat.add(B32.len(h), 1n+B32.len(B32.text(dc))), len_app(h, SCon{'1', B32.text(dc)})) :
    {_ == Nat.add(Nat.add(B32.len(h), L(d)), 7n) : Nat}
  %Equal.sym(Nat, B32.len(B32.text(dc)), L(dc), len_text(dc)) :
    {Nat.add(B32.len(h), 1n+_) == Nat.add(Nat.add(B32.len(h), L(d)), 7n) : Nat}
  %Equal.sym(Nat, L(dc), Nat.add(L(d), L(c)), MList.length_append(&2, Nat, d, c)) :
    {Nat.add(B32.len(h), 1n+_) == Nat.add(Nat.add(B32.len(h), L(d)), 7n) : Nat}
  %Equal.sym(Nat, L(c), 6n, lc) :
    {Nat.add(B32.len(h), 1n+Nat.add(L(d), _)) == Nat.add(Nat.add(B32.len(h), L(d)), 7n) : Nat}
  %MNat.add_assoc_sym(B32.len(h), L(d), 7n) :
    {Nat.add(B32.len(h), 1n+Nat.add(L(d), 6n)) == _ : Nat}
  %MNat.add_succ_sym(L(d), 6n) :
    {Nat.add(B32.len(h), 1n+Nat.add(L(d), 6n)) == Nat.add(B32.len(h), _) : Nat}
  {==}

def le_true(+a: Nat, +b: Nat, +c: Nat, e: {a == b : Nat}, h: MNat.le(b, c)) -> {Nat.is_le(a, c) == True{} : Bool}:
  %Equal.sym(Nat, a, b, e) : {Nat.is_le(_, c) == True{} : Bool}
  h

def le_true2(+a: Nat, +b: Nat, +c: Nat, h: MNat.le(a, b), e: {c == b : Nat}) -> {Nat.is_le(a, c) == True{} : Bool}:
  %Equal.sym(Nat, c, b, e) : {Nat.is_le(a, _) == True{} : Bool}
  h

def len_dc(+d: List<&2, Nat>, +c: List<&2, Nat>, +lc: {L(c) == 6n : Nat}) -> {L(List.append(&2, Nat, d, c)) == Nat.add(L(d), 6n) : Nat}:
  %Equal.sym(Nat, L(List.append(&2, Nat, d, c)), Nat.add(L(d), L(c)), MList.length_append(&2, Nat, d, c)) : {_ == Nat.add(L(d), 6n) : Nat}
  %Equal.sym(Nat, L(c), 6n, lc) : {Nat.add(L(d), _) == Nat.add(L(d), 6n) : Nat}
  {==}

def sub6(+d: List<&2, Nat>, +c: List<&2, Nat>, +lc: {L(c) == 6n : Nat}) -> {Nat.sub(L(List.append(&2, Nat, d, c)), 6n) == L(d) : Nat}:
  %Equal.sym(Nat, L(List.append(&2, Nat, d, c)), Nat.add(L(d), 6n), len_dc(d, c, lc)) : {Nat.sub(_, 6n) == L(d) : Nat}
  MNat.add_sub_cancel(L(d), 6n)

def up_enc(+hrp: String, +ds: List<&2, Nat>, lo: {B32.any.upper(hrp) == False{} : Bool}, +ad: All(32n, ds)) ->
  {B32.any.upper(String.append(hrp, SCon{'1', B32.text(ds)})) == False{} : Bool}:
  %Equal.sym(Bool, B32.any.upper(String.append(hrp, SCon{'1', B32.text(ds)})), Bool.or(B32.any.upper(hrp), B32.any.upper(SCon{'1', B32.text(ds)})), upper_app(hrp, SCon{'1', B32.text(ds)})) :
    {_ == False{} : Bool}
  %Equal.sym(Bool, B32.any.upper(hrp), False{}, lo) : {Bool.or(_, B32.any.upper(SCon{'1', B32.text(ds)})) == False{} : Bool}
  upper_text(ds, ad)

def Laws.roundtrip(v, hrp, data, valid, lower, fives, fit):
  +S = B32.state(hrp, data)
  +K = B32.constant(v)
  +C = B32.xors(S, K)
  +D = List.append(&2, Nat, data, C)
  +T = B32.text(D)
  +E = String.append(hrp, SCon{'1', T})
  +R = {Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}
  +eSK = Equal.trans(Nat, L(S), 6n, L(K), len_state(hrp, data), Equal.sym(Nat, L(K), 6n, len_const(v)))
  +lC = Equal.trans(Nat, L(C), L(S), 6n, len_xors(S, K, eSK), len_state(hrp, data))
  +aD = all_app(32n, data, C, fives_all(data, fives), all_xors(S, K))
  +upE = up_enc(hrp, D, lower, aD)
  %Equal.sym(Bool, Nat.is_le(B32.len(E), 90n), True{}, le_true(B32.len(E), Nat.add(Nat.add(B32.len(hrp), L(data)), 7n), 90n, len_enc(hrp, data, C, lC), fit)) :
    {B32.after.len(_, E) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Bool, B32.any.upper(E), False{}, upE) : {B32.after.case(Bool.and(_, B32.any.lower(E)), E) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(String, B32.lower(E), E, lower_id(E, upE)) : {B32.after.cut(B32.cut(_)) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Maybe<&2, B32.Cut>, B32.cut(E), Some{B32.Cut{hrp, T}}, cut_app(hrp, T, cut_text(D, aD))) : {B32.after.cut(_) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Bool, B32.valid_hrp(hrp), True{}, valid) : {B32.checked(_, hrp, T) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Maybe<&2, List<&2, Nat>>, B32.digits(T), Some{D}, text_digits(D, aD)) : {B32.parts(hrp, _) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Bool, Nat.is_le(6n, L(D)), True{}, le_true2(6n, Nat.add(L(data), 6n), L(D), MNat.le_add_left(6n, L(data)), len_dc(data, C, lC))) :
    {B32.split6(_, hrp, D) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(Nat, Nat.sub(L(D), 6n), L(data), sub6(data, C, lC)) :
    {B32.verify(hrp, List.take(&2, Nat, D, _), List.drop(&2, Nat, D, _)) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(List<&2, Nat>, List.take(&2, Nat, D, L(data)), data, take_app(data, C)) :
    {B32.verify(hrp, _, List.drop(&2, Nat, D, L(data))) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, D, L(data)), C, drop_app(data, C)) : {B32.verify(hrp, data, _) == R : Maybe<&2, B32.Parsed>}
  %Equal.sym(List<&2, Nat>, B32.xors(C, S), K, canc_back(S, K, all_state(hrp, data), all_const(v), eSK)) :
    {B32.match.variant(B32.eqs(_, B32.constant(B32.Bech32{})), B32.eqs(_, B32.constant(B32.Bech32m{})), hrp, data) == R : Maybe<&2, B32.Parsed>}
  variant_ok(v, hrp, data)


def all_drop(+k: Nat, +xs: List<&2, Nat>, +n: Nat, +ax: All(k, xs)) -> All(k, List.drop(&2, Nat, xs, n)):
  match xs n:
    case Nil{} _:
      Unit{}
    case Con{+x, +t} 0n:
      ax
    case Con{+x, +t} 1n+p:
      (+hx, +at) = ax
      all_drop(k, t, p, at)

def eqs_eq(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +e: {B32.eqs(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, Nat>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xt} Con{+y, +yt}:
      exy = MNat.eq_of_is_eq(x, y, and_l(Nat.is_eq(x, y), B32.eqs(xt, yt), e))
      et = eqs_eq(xt, yt, and_r(Nat.is_eq(x, y), B32.eqs(xt, yt), e))
      %exy : {Con{x, xt} == Con{_, yt} : List<&2, Nat>}
      %et : {Con{x, xt} == Con{x, _} : List<&2, Nat>}
      {==}
    case Nil{} Con{+y, +yt}:
      Empty.absurd({Nil{} == Con{y, yt} : List<&2, Nat>}, no(e))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({Con{x, xt} == Nil{} : List<&2, Nat>}, no(e))

def cut_h(c: B32.Cut) -> String:
  match c:
    case B32.Cut{+h, +r}:
      h

def cut_r(c: B32.Cut) -> String:
  match c:
    case B32.Cut{+h, +r}:
      r

def cut_eq_h(+a: String, +b: String, +c: String, +d: String, e: {Some{B32.Cut{a, b}} == Some{B32.Cut{c, d}} : Maybe<&2, B32.Cut>}) -> {a == c : String}:
  Equal.cong(B32.Cut, String, x => cut_h(x), B32.Cut{a, b}, B32.Cut{c, d}, some_inj(B32.Cut, B32.Cut{"", ""}, B32.Cut{a, b}, B32.Cut{c, d}, e))

def cut_eq_r(+a: String, +b: String, +c: String, +d: String, e: {Some{B32.Cut{a, b}} == Some{B32.Cut{c, d}} : Maybe<&2, B32.Cut>}) -> {b == d : String}:
  Equal.cong(B32.Cut, String, x => cut_r(x), B32.Cut{a, b}, B32.Cut{c, d}, some_inj(B32.Cut, B32.Cut{"", ""}, B32.Cut{a, b}, B32.Cut{c, d}, e))

def cs.none(hit: Bool, +c: Char, +t: String, +h0: String, +r: String, eh: {Char.is_eq(c, '1') == hit : Bool},
  +e: {Bool.pick(Maybe<&2, B32.Cut>, hit, Some{B32.Cut{SNil{}, t}}, None{}) == Some{B32.Cut{h0, r}} : Maybe<&2, B32.Cut>}) ->
  {SCon{c, t} == String.append(h0, SCon{'1', r}) : String}:
  match hit:
    case True{}:
      +e1 = cut_eq_h(SNil{}, t, h0, r, e)
      +e2 = cut_eq_r(SNil{}, t, h0, r, e)
      %e1 : {SCon{c, t} == String.append(_, SCon{'1', r}) : String}
      %e2 : {SCon{c, t} == SCon{'1', _} : String}
      %char_eq(c, '1', eh) : {SCon{c, t} == SCon{_, t} : String}
      {==}
    case False{}:
      Empty.absurd({SCon{c, t} == String.append(h0, SCon{'1', r}) : String}, none_some(B32.Cut, B32.Cut{h0, r}, e))

def cs(m: Maybe<&2, B32.Cut>, +c: Char, +t: String, +h0: String, +r: String, em: {B32.cut(t) == m : Maybe<&2, B32.Cut>},
  +e: {B32.cut.step(c, t, m) == Some{B32.Cut{h0, r}} : Maybe<&2, B32.Cut>},
  ih: @a:String -> @b:String -> {B32.cut(t) == Some{B32.Cut{a, b}} : Maybe<&2, B32.Cut>} -> {t == String.append(a, SCon{'1', b}) : String}) ->
  {SCon{c, t} == String.append(h0, SCon{'1', r}) : String}:
  match m:
    case Some{B32.Cut{+a, +b}}:
      +e1 = cut_eq_h(SCon{c, a}, b, h0, r, e)
      +e2 = cut_eq_r(SCon{c, a}, b, h0, r, e)
      %e1 : {SCon{c, t} == String.append(_, SCon{'1', r}) : String}
      %e2 : {SCon{c, t} == SCon{c, String.append(a, SCon{'1', _})} : String}
      %ih(a, b, em) : {SCon{c, t} == SCon{c, _} : String}
      {==}
    case None{}:
      cs.none(Char.is_eq(c, '1'), c, t, h0, r, {==}, e)

# A cut splits the string around its '1'.
def cut_spec(+t: String, +h0: String, +r: String, e: {B32.cut(t) == Some{B32.Cut{h0, r}} : Maybe<&2, B32.Cut>}) ->
  {t == String.append(h0, SCon{'1', r}) : String}:
  match t:
    case SNil{}:
      Empty.absurd({SNil{} == String.append(h0, SCon{'1', r}) : String}, none_some(B32.Cut, B32.Cut{h0, r}, e))
    case SCon{+c, +u}:
      cs(B32.cut(u), c, u, h0, r, {==}, e, a => b => ea => cut_spec(u, a, b, ea))

def len_rest(+ds: List<&2, Nat>, +ok6: {Nat.is_le(6n, L(ds)) == True{} : Bool}) ->
  {L(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n))) == 6n : Nat}:
  %Equal.sym(Nat, L(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n))), Nat.sub(L(ds), Nat.sub(L(ds), 6n)), MList.length_drop(&2, Nat, ds, Nat.sub(L(ds), 6n))) :
    {_ == 6n : Nat}
  MNat.sub_sub_self(L(ds), 6n, ok6)

# The checksum that verify accepted is the one encode computes, so encode rebuilds the text.
def fin(+v: B32.Variant, +h: String, +ds: List<&2, Nat>, +r: String, +tx: {B32.text(ds) == r : String}, +ad: All(32n, ds),
  +ok6: {Nat.is_le(6n, L(ds)) == True{} : Bool},
  +er0: {B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))) == B32.constant(v) : List<&2, Nat>}) ->
  {B32.encode(v, h, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n))) == String.append(h, SCon{'1', r}) : String}:
  +n = Nat.sub(L(ds), 6n)
  +tk = List.take(&2, Nat, ds, n)
  +ck = List.drop(&2, Nat, ds, n)
  +S = B32.state(h, tk)
  +eSC = Equal.trans(Nat, L(S), 6n, L(ck), len_state(h, tk), Equal.sym(Nat, L(ck), 6n, len_rest(ds, ok6)))
  %er0 : {String.append(h, SCon{'1', B32.text(List.append(&2, Nat, tk, B32.xors(S, _)))}) == String.append(h, SCon{'1', r}) : String}
  %Equal.sym(List<&2, Nat>, B32.xors(S, B32.xors(ck, S)), ck, canc_front(S, ck, all_state(h, tk), all_drop(32n, ds, n, ad), eSC)) :
    {String.append(h, SCon{'1', B32.text(List.append(&2, Nat, tk, _))}) == String.append(h, SCon{'1', r}) : String}
  %Equal.sym(List<&2, Nat>, List.append(&2, Nat, tk, ck), ds, MList.take_append_drop(&2, Nat, ds, n)) : {String.append(h, SCon{'1', B32.text(_)}) == String.append(h, SCon{'1', r}) : String}
  %tx : {String.append(h, SCon{'1', B32.text(ds)}) == String.append(h, SCon{'1', _}) : String}
  {==}

def p_v(p: B32.Parsed) -> B32.Variant:
  match p:
    case B32.Parsed{+v, +h, +d}:
      v

def p_h(p: B32.Parsed) -> String:
  match p:
    case B32.Parsed{+v, +h, +d}:
      h

def p_d(p: B32.Parsed) -> List<&2, Nat>:
  match p:
    case B32.Parsed{+v, +h, +d}:
      d

def parsed_eq(+a: B32.Variant, +b: String, +c: List<&2, Nat>, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  e: {Some{B32.Parsed{a, b, c}} == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> {B32.Parsed{a, b, c} == B32.Parsed{v, h, d} : B32.Parsed}:
  some_inj(B32.Parsed, B32.Parsed{B32.Bech32{}, "", Nil{}}, B32.Parsed{a, b, c}, B32.Parsed{v, h, d}, e)

# encode(v, h, d) equals encode(a, b, c) when the parsed values are equal.
def enc_eq(+a: B32.Variant, +b: String, +c: List<&2, Nat>, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +e: {B32.Parsed{a, b, c} == B32.Parsed{v, h, d} : B32.Parsed}) -> {B32.encode(v, h, d) == B32.encode(a, b, c) : String}:
  %Equal.cong(B32.Parsed, B32.Variant, x => p_v(x), B32.Parsed{a, b, c}, B32.Parsed{v, h, d}, e) : {B32.encode(_, h, d) == B32.encode(a, b, c) : String}
  %Equal.cong(B32.Parsed, String, x => p_h(x), B32.Parsed{a, b, c}, B32.Parsed{v, h, d}, e) : {B32.encode(a, _, d) == B32.encode(a, b, c) : String}
  %Equal.cong(B32.Parsed, List<&2, Nat>, x => p_d(x), B32.Parsed{a, b, c}, B32.Parsed{v, h, d}, e) : {B32.encode(a, b, _) == B32.encode(a, b, c) : String}
  {==}

def Goal(+s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>) -> Type:
  {B32.encode(v, h, d) == B32.lower(s) : String}

def can.done(+w: B32.Variant, +ds: List<&2, Nat>, +h0: String, +r: String, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +es: {B32.lower(s) == String.append(h0, SCon{'1', r}) : String}, +dt: DT(r, ds), +ok6: {Nat.is_le(6n, L(ds)) == True{} : Bool},
  +er0: {B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))) == B32.constant(w) : List<&2, Nat>},
  +H: {Some{B32.Parsed{w, h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n))}} == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  (+tx, +ad) = dt
  +tk = List.take(&2, Nat, ds, Nat.sub(L(ds), 6n))
  %Equal.sym(String, B32.encode(v, h, d), B32.encode(w, h0, tk), enc_eq(w, h0, tk, v, h, d, parsed_eq(w, h0, tk, v, h, d, H))) :
    {_ == B32.lower(s) : String}
  %Equal.sym(String, B32.lower(s), String.append(h0, SCon{'1', r}), es) : {B32.encode(w, h0, tk) == _ : String}
  fin(w, h0, ds, r, tx, ad, ok6, er0)

def can7(b: Bool, m: Bool, +ds: List<&2, Nat>, +h0: String, +r: String, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +es: {B32.lower(s) == String.append(h0, SCon{'1', r}) : String}, +dt: DT(r, ds), +ok6: {Nat.is_le(6n, L(ds)) == True{} : Bool},
  +eb: {B32.eqs(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32{})) == b : Bool},
  +em: {B32.eqs(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32m{})) == m : Bool},
  +H: {B32.match.variant(b, m, h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n))) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match b m:
    case True{} _:
      can.done(B32.Bech32{}, ds, h0, r, s, v, h, d, es, dt, ok6, eqs_eq(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32{}), eb), H)
    case False{} True{}:
      can.done(B32.Bech32m{}, ds, h0, r, s, v, h, d, es, dt, ok6, eqs_eq(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32m{}), em), H)
    case False{} False{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))

def can6(ok: Bool, +ds: List<&2, Nat>, +h0: String, +r: String, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +es: {B32.lower(s) == String.append(h0, SCon{'1', r}) : String}, +dt: DT(r, ds),
  +eok: {Nat.is_le(6n, L(ds)) == ok : Bool}, +H: {B32.split6(ok, h0, ds) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match ok:
    case False{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case True{}:
      can7(B32.eqs(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32{})), B32.eqs(B32.xors(List.drop(&2, Nat, ds, Nat.sub(L(ds), 6n)), B32.state(h0, List.take(&2, Nat, ds, Nat.sub(L(ds), 6n)))), B32.constant(B32.Bech32m{})), ds, h0, r, s, v, h, d, es, dt, eok, {==}, {==}, H)

def can5(m: Maybe<&2, List<&2, Nat>>, +h0: String, +r: String, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +es: {B32.lower(s) == String.append(h0, SCon{'1', r}) : String}, +em: {B32.digits(r) == m : Maybe<&2, List<&2, Nat>>},
  +H: {B32.parts(h0, m) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match m:
    case None{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case Some{+ds}:
      can6(Nat.is_le(6n, L(ds)), ds, h0, r, s, v, h, d, es, digits_text(r, ds, em), {==}, H)

def can4(ok: Bool, +h0: String, +r: String, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +es: {B32.lower(s) == String.append(h0, SCon{'1', r}) : String},
  +H: {B32.checked(ok, h0, r) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match ok:
    case False{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case True{}:
      can5(B32.digits(r), h0, r, s, v, h, d, es, {==}, H)

def can3(m: Maybe<&2, B32.Cut>, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +em: {B32.cut(B32.lower(s)) == m : Maybe<&2, B32.Cut>},
  +H: {B32.after.cut(m) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match m:
    case None{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case Some{B32.Cut{+h0, +r}}:
      can4(B32.valid_hrp(h0), h0, r, s, v, h, d, cut_spec(B32.lower(s), h0, r, em), H)

def can2(mixed: Bool, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +H: {B32.after.case(mixed, s) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match mixed:
    case True{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case False{}:
      can3(B32.cut(B32.lower(s)), s, v, h, d, {==}, H)

def can1(ok: Bool, +s: String, +v: B32.Variant, +h: String, +d: List<&2, Nat>,
  +H: {B32.after.len(ok, s) == Some{B32.Parsed{v, h, d}} : Maybe<&2, B32.Parsed>}) -> Goal(s, v, h, d):
  match ok:
    case False{}:
      Empty.absurd(Goal(s, v, h, d), none_some(B32.Parsed, B32.Parsed{v, h, d}, H))
    case True{}:
      can2(Bool.and(B32.any.upper(s), B32.any.lower(s)), s, v, h, d, H)

def Laws.canonical(s, v, hrp, data, h):
  can1(Nat.is_le(B32.len(s), 90n), s, v, hrp, data, h)
