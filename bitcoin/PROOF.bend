import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList
import ../lemmas/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./tx.bend as Btc
import ./sighash.bend as Sig
import ./psbt.bend as Psbt

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def no(+h: {False{} == True{} : Bool}) -> Empty:
  %h : disc(_)
  Unit{}

def no2(+h: {True{} == False{} : Bool}) -> Empty:
  no(Equal.sym(Bool, True{}, False{}, h))

def IsSome(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{+x}:
      Unit

def none_some(-A: Data, +x: A, +e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, e) : IsSome(A, _)
  Unit{}

def unsome(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{+x}:
      x

def some_inj(-A: Data, +d: A, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => unsome(A, d, m), Some{a}, Some{b}, e)

def got_v(-A: Data, +d: A, g: Btc.Got<A>) -> A:
  match g:
    case Btc.Got{+v, +r}:
      v

def got_r(-A: Data, g: Btc.Got<A>) -> List<&2, Nat>:
  match g:
    case Btc.Got{+v, +r}:
      r

# Equal parse results have equal values and equal rests.
def got_val(-A: Data, +d: A, +a: A, +r: List<&2, Nat>, +b: A, +s: List<&2, Nat>,
  +e: {Some{Btc.Got{a, r}} == Some{Btc.Got{b, s}} : Maybe<&2, Btc.Got<A>>}) -> {a == b : A}:
  Equal.cong(Btc.Got<A>, A, g => got_v(A, d, g), Btc.Got{a, r}, Btc.Got{b, s}, some_inj(Btc.Got<A>, Btc.Got{d, Nil{}}, Btc.Got{a, r}, Btc.Got{b, s}, e))

def got_rest(-A: Data, +d: A, +a: A, +r: List<&2, Nat>, +b: A, +s: List<&2, Nat>,
  +e: {Some{Btc.Got{a, r}} == Some{Btc.Got{b, s}} : Maybe<&2, Btc.Got<A>>}) -> {r == s : List<&2, Nat>}:
  Equal.cong(Btc.Got<A>, List<&2, Nat>, g => got_r(A, g), Btc.Got{a, r}, Btc.Got{b, s}, some_inj(Btc.Got<A>, Btc.Got{d, Nil{}}, Btc.Got{a, r}, Btc.Got{b, s}, e))


def octs_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +ax: Laws.Octets(xs), +ay: Laws.Octets(ys)) -> Laws.Octets(Btc.cat(xs, ys)):
  match xs:
    case Nil{}:
      ay
    case Con{+x, +t}:
      (+hx, +at) = ax
      (hx, octs_app(t, ys, at, ay))


def div_bound(+x: Nat, +p: Nat, +h: MNat.lt(x, Nat.mul(p, 256n))) -> MNat.lt(Nat.div(x, 256n), p):
  no_le = Equal.trans(Bool, Nat.is_le(p, Nat.div(x, 256n)), Nat.is_le(Nat.mul(p, 256n), x), False{},
    MNat.le_div_iff_mul_le(p, x, 255n), MNat.not_le_of_lt(x, Nat.mul(p, 256n), h))
  MNat.lt_of_not_le(p, Nat.div(x, 256n), no_le)

def G(-A: Data, +a: A, +r: List<&2, Nat>) -> Maybe<&2, Btc.Got<A>>:
  Some{Btc.Got{a, r}}

def rt_le(+k: Nat, +x: Nat, +rest: List<&2, Nat>, +h: MNat.lt(x, Btc.pow256(k))) ->
  {Btc.rle(k, Btc.cat(Btc.le(k, x), rest)) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match k:
    case 0n:
      match x:
        case 0n:
          {==}
        case 1n+p:
          Empty.absurd({Btc.rle(0n, Btc.cat(Btc.le(0n, 1n+p), rest)) == G(Nat, 1n+p, rest) : Maybe<&2, Btc.Got<Nat>>},
            MNat.lt_zero(p, MNat.lt_of_succ_lt_succ(p, 0n, h)))
    case 1n+j:
      +d = Nat.div(x, 256n)
      +m = Nat.mod(x, 256n)
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(j, Btc.cat(Btc.le(j, d), rest)), G(Nat, d, rest), rt_le(j, d, rest, div_bound(x, Btc.pow256(j), h))) :
        {Btc.rle.cons(m, _) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}
      %MNat.add_comm(Nat.mul(d, 256n), m) : {G(Nat, _, rest) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}
      %MNat.div_mod_eq(x, 255n) : {G(Nat, Nat.add(Nat.mul(d, 256n), m), rest) == G(Nat, _, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}

def mod_digit(+b: Nat, +v: Nat, +hb: MNat.lt(b, 256n)) -> {Nat.mod(Nat.add(b, Nat.mul(v, 256n)), 256n) == b : Nat}:
  %MNat.add_mul_mod_self_right_sym(b, 256n, v) : {_ == b : Nat}
  MNat.mod_eq_of_lt(b, 256n, hb)

def div_digit(+b: Nat, +v: Nat, +hb: MNat.lt(b, 256n)) -> {Nat.div(Nat.add(b, Nat.mul(v, 256n)), 256n) == v : Nat}:
  %MNat.add_mul_div_right_sym(b, v, 255n) : {_ == v : Nat}
  %Equal.sym(Nat, Nat.div(b, 256n), 0n, MNat.div_eq_zero_of_le(b, 255n, MNat.le_of_lt_succ(b, 255n, hb))) : {Nat.add(_, v) == v : Nat}
  {==}

def succ_le(+v: Nat, +p: Nat, +hv: MNat.lt(v, p)) -> MNat.le(Nat.add(256n, Nat.mul(v, 256n)), Nat.mul(p, 256n)):
  %MNat.add_comm(Nat.mul(v, 256n), 256n) : MNat.le(_, Nat.mul(p, 256n))
  %MNat.succ_mul(v, 256n) : MNat.le(_, Nat.mul(p, 256n))
  MNat.mul_le_mul_right(1n+v, p, 256n, MNat.succ_le_of_lt(v, p, hv))

def digit_bound(+b: Nat, +v: Nat, +p: Nat, +hb: MNat.lt(b, 256n), +hv: MNat.lt(v, p)) -> MNat.lt(Nat.add(b, Nat.mul(v, 256n)), Nat.mul(p, 256n)):
  a = MNat.add_lt_add_right(b, 256n, Nat.mul(v, 256n), hb)
  MNat.lt_of_lt_of_le(Nat.add(b, Nat.mul(v, 256n)), Nat.add(256n, Nat.mul(v, 256n)), Nat.mul(p, 256n), a, succ_le(v, p, hv))

def CNLE(+k: Nat, +bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>) -> Data:
  +Sigma<{bs == Btc.cat(Btc.le(k, v), r) : List<&2, Nat>}, _ => +Sigma<MNat.lt(v, Btc.pow256(k)), _ => Laws.Octets(r)>>

def cn_le.eq(+j: Nat, +b: Nat, +t: List<&2, Nat>, +w: Nat, +s: List<&2, Nat>, +hb: MNat.lt(b, 256n),
  +et: {t == Btc.cat(Btc.le(j, w), s) : List<&2, Nat>}) -> {Con{b, t} == Btc.cat(Btc.le(1n+j, Nat.add(b, Nat.mul(w, 256n))), s) : List<&2, Nat>}:
  +x = Nat.add(b, Nat.mul(w, 256n))
  %Equal.sym(Nat, Nat.mod(x, 256n), b, mod_digit(b, w, hb)) : {Con{b, t} == Con{_, Btc.cat(Btc.le(j, Nat.div(x, 256n)), s)} : List<&2, Nat>}
  %Equal.sym(Nat, Nat.div(x, 256n), w, div_digit(b, w, hb)) : {Con{b, t} == Con{b, Btc.cat(Btc.le(j, _), s)} : List<&2, Nat>}
  %et : {Con{b, t} == Con{b, _} : List<&2, Nat>}
  {==}

def cn_le.build(+j: Nat, +b: Nat, +t: List<&2, Nat>, +w: Nat, +s: List<&2, Nat>, +hb: MNat.lt(b, 256n), +c: CNLE(j, t, w, s)) ->
  CNLE(1n+j, Con{b, t}, Nat.add(b, Nat.mul(w, 256n)), s):
  (+et, +rest) = c
  (+hw, +os) = rest
  (cn_le.eq(j, b, t, w, s, hb, et), (digit_bound(b, w, Btc.pow256(j), hb, hw), os))

def cn_le.cons(m: Maybe<&2, Btc.Got<Nat>>, +j: Nat, +b: Nat, +t: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +hb: MNat.lt(b, 256n),
  +em: {Btc.rle(j, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.rle.cons(b, m) == G(Nat, v, r) : Maybe<&2, Btc.Got<Nat>>},
  ih: @w:Nat -> @s:List<&2, Nat> -> {Btc.rle(j, t) == G(Nat, w, s) : Maybe<&2, Btc.Got<Nat>>} -> CNLE(j, t, w, s)) -> CNLE(1n+j, Con{b, t}, v, r):
  match m:
    case None{}:
      Empty.absurd(CNLE(1n+j, Con{b, t}, v, r), none_some(Btc.Got<Nat>, Btc.Got{v, r}, e))
    case Some{Btc.Got{+w, +s}}:
      +x = Nat.add(b, Nat.mul(w, 256n))
      ev = got_val(Nat, 0n, x, s, v, r, e)
      er = got_rest(Nat, 0n, x, s, v, r, e)
      %ev : CNLE(1n+j, Con{b, t}, _, r)
      %er : CNLE(1n+j, Con{b, t}, x, _)
      cn_le.build(j, b, t, w, s, hb, ih(w, s, em))


def not_lt_false(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  MNat.le_of_not_lt(a, b, h)


def mul_bound.le(+d: Nat, +p: Nat, +h: MNat.lt(d, p)) -> MNat.le(Nat.add(Nat.mul(d, 256n), 256n), Nat.mul(p, 256n)):
  %MNat.succ_mul(d, 256n) : MNat.le(_, Nat.mul(p, 256n))
  MNat.mul_le_mul_right(1n+d, p, 256n, MNat.succ_le_of_lt(d, p, h))

def mul_bound(+x: Nat, +p: Nat, +h: MNat.lt(Nat.div(x, 256n), p)) -> MNat.lt(x, Nat.mul(p, 256n)):
  +d = Nat.div(x, 256n)
  +m = Nat.mod(x, 256n)
  %MNat.div_mod_eq(x, 255n) : MNat.lt(_, Nat.mul(p, 256n))
  MNat.lt_of_lt_of_le(Nat.add(Nat.mul(d, 256n), m), Nat.add(Nat.mul(d, 256n), 256n), Nat.mul(p, 256n),
    MNat.add_lt_add_left(m, 256n, Nat.mul(d, 256n), MNat.mod_lt(x, 255n)),
    mul_bound.le(d, p, h))

def lt_one(+x: Nat, +h: MNat.lt(x, 1n)) -> {Nat.is_eq(x, 0n) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+q:
      Empty.absurd({Nat.is_eq(1n+q, 0n) == True{} : Bool}, MNat.lt_zero(q, MNat.lt_of_succ_lt_succ(q, 0n, h)))


def zero_lt_one(+x: Nat, +e: {x == 0n : Nat}) -> MNat.lt(x, Btc.pow256(0n)):
  %Equal.sym(Nat, x, 0n, e) : MNat.lt(_, Btc.pow256(0n))
  {==}

def fits_lt(+k: Nat, +x: Nat, +h: {Btc.fits(k, x) == True{} : Bool}) -> MNat.lt(x, Btc.pow256(k)):
  match k:
    case 0n:
      zero_lt_one(x, MNat.eq_of_is_eq(x, 0n, h))
    case 1n+j:
      mul_bound(x, Btc.pow256(j), fits_lt(j, Nat.div(x, 256n), h))

def lt_fits(+k: Nat, +x: Nat, +h: MNat.lt(x, Btc.pow256(k))) -> {Btc.fits(k, x) == True{} : Bool}:
  match k:
    case 0n:
      lt_one(x, h)
    case 1n+j:
      lt_fits(j, Nat.div(x, 256n), div_bound(x, Btc.pow256(j), h))

def vrt.big(b: Bool, +n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n),
  +ea: {Nat.is_lt(n, 253n) == False{} : Bool}, +eb: {Btc.fits(2n, n) == b : Bool}) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), False{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), True{}, eb) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)}), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(2n, Btc.cat(Btc.le(2n, n), rest)), G(Nat, n, rest), rt_le(2n, n, rest, fits_lt(2n, n, eb))) :
        {Btc.at_least(253n, _) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Nat.is_le(253n, n), True{}, not_lt_false(n, 253n, ea)) :
        {Bool.pick(Maybe<&2, Btc.Got<Nat>>, _, G(Nat, n, rest), None{}) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), False{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), False{}, eb) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)}), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, n), rest)), G(Nat, n, rest), rt_le(4n, n, rest, fits_lt(4n, n, hn))) :
        {Btc.wide(_) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), False{}, eb) :
        {Bool.pick(Maybe<&2, Btc.Got<Nat>>, _, None{}, G(Nat, n, rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}

def vrt(a: Bool, +n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n),
  +ea: {Nat.is_lt(n, 253n) == a : Bool}) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match a:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), True{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Nat.is_lt(n, 253n), True{}, ea) : {Btc.rvarint.small(_, n, rest) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}
    case False{}:
      vrt.big(Btc.fits(2n, n), n, rest, hn, ea, {==})

# Every 32-bit size reads back from its CompactSize.
def rt_varint(+n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n)) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  vrt(Nat.is_lt(n, 253n), n, rest, hn, {==})

def ssoc(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +zs: List<&2, Nat>) -> {Btc.cat(xs, Btc.cat(ys, zs)) == Btc.cat(Btc.cat(xs, ys), zs) : List<&2, Nat>}:
  Equal.sym(List<&2, Nat>, Btc.cat(Btc.cat(xs, ys), zs), Btc.cat(xs, Btc.cat(ys, zs)), MList.append_assoc(&2, Nat, xs, ys, zs))

# One parse step that succeeds: then continues with the parsed value and rest.
def bind(-A: Data, -B: Data, -m: Maybe<&2, Btc.Got<A>>, -a: A, -r: List<&2, Nat>, -k: A -> List<&2, Nat> -> Maybe<&2, Btc.Got<B>>, -z: Maybe<&2, Btc.Got<B>>,
  +e1: {m == Some{Btc.Got{a, r}} : Maybe<&2, Btc.Got<A>>}, +e2: {k(a, r) == z : Maybe<&2, Btc.Got<B>>}) -> {Btc.then(A, B, m, k) == z : Maybe<&2, Btc.Got<B>>}:
  %Equal.sym(Maybe<&2, Btc.Got<A>>, m, Some{Btc.Got{a, r}}, e1) : {Btc.then(A, B, _, k) == z : Maybe<&2, Btc.Got<B>>}
  e2

def rt_bytes(+xs: List<&2, Nat>, +rest: List<&2, Nat>) -> {Btc.rbytes(Btc.len(xs), Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(Btc.len(t), Btc.cat(t, rest)), G(List<&2, Nat>, t, rest), rt_bytes(t, rest)) : {Btc.rbytes.cons(b, _) == G(List<&2, Nat>, Con{b, t}, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
      {==}

def rt_bytes32(+xs: List<&2, Nat>, +rest: List<&2, Nat>, +h: {Btc.len(xs) == 32n : Nat}) -> {Btc.rbytes(32n, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  %h : {Btc.rbytes(_, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
  rt_bytes(xs, rest)

def rt_varbytes(+xs: List<&2, Nat>, +rest: List<&2, Nat>, +h: Laws.W32(Btc.len(xs))) -> {Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  +n = Btc.len(xs)
  %ssoc(Btc.varint(n), xs, rest) : {Btc.rvarbytes(_) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
  bind(Nat, List<&2, Nat>, Btc.rvarint(Btc.cat(Btc.varint(n), Btc.cat(xs, rest))), n, Btc.cat(xs, rest), u => r => Btc.rbytes(u, r), G(List<&2, Nat>, xs, rest),
    rt_varint(n, Btc.cat(xs, rest), h), rt_bytes(xs, rest))

def rt_stack(+ws: List<&2, List<&2, Nat>>, +rest: List<&2, Nat>, +it: Laws.Items(ws)) -> {Btc.rstack(Btc.count(List<&2, Nat>, ws), Btc.cat(Btc.stack(ws), rest)) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +t}:
      (+sz, +it2) = it
      (+oc, +hw) = sz
      %ssoc(Btc.varbytes(w), Btc.stack(t), rest) : {Btc.rstack(1n+Btc.count(List<&2, Nat>, t), _) == G(List<&2, List<&2, Nat>>, Con{w, t}, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}
      bind(List<&2, Nat>, List<&2, List<&2, Nat>>, Btc.rvarbytes(Btc.cat(Btc.varbytes(w), Btc.cat(Btc.stack(t), rest))), w, Btc.cat(Btc.stack(t), rest),
        x => r => Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(Btc.count(List<&2, Nat>, t), r), xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)), G(List<&2, List<&2, Nat>>, Con{w, t}, rest),
        rt_varbytes(w, Btc.cat(Btc.stack(t), rest), hw),
        bind(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(Btc.count(List<&2, Nat>, t), Btc.cat(Btc.stack(t), rest)), t, rest, xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{w, xs}, r2), G(List<&2, List<&2, Nat>>, Con{w, t}, rest),
          rt_stack(t, rest, it2), {==}))

def rt_witness(+ws: List<&2, List<&2, Nat>>, +rest: List<&2, Nat>, +st: Laws.Stack(ws)) -> {Btc.rwitness(Btc.cat(Btc.witness(ws), rest)) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}:
  (+it, +hc) = st
  +n = Btc.count(List<&2, Nat>, ws)
  %ssoc(Btc.varint(n), Btc.stack(ws), rest) : {Btc.rwitness(_) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}
  bind(Nat, List<&2, List<&2, Nat>>, Btc.rvarint(Btc.cat(Btc.varint(n), Btc.cat(Btc.stack(ws), rest))), n, Btc.cat(Btc.stack(ws), rest), u => r => Btc.rstack(u, r), G(List<&2, List<&2, Nat>>, ws, rest),
    rt_varint(n, Btc.cat(Btc.stack(ws), rest), hc), rt_stack(ws, rest, it))

def strip.one(i: Btc.TxIn) -> Btc.TxIn:
  match i:
    case Btc.TxIn{+p, +s, +q, +w}:
      Btc.TxIn{p, s, q, Nil{}}

# The inputs without their witnesses, as the body of a transaction carries them.
def strip(xs: List<&2, Btc.TxIn>) -> List<&2, Btc.TxIn>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      Con{strip.one(x), strip(t)}

def rt_txin(+i: Btc.TxIn, +rest: List<&2, Nat>, +h: Laws.In(i)) -> {Btc.rtxin(Btc.cat(Btc.txin(i), rest)) == G(Btc.TxIn, strip.one(i), rest) : Maybe<&2, Btc.Got<Btc.TxIn>>}:
  match i:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +script, +seq, +w}:
      (+hlen, +h1) = h
      (+oc, +h2) = h1
      (+hv, +h3) = h2
      (+sz, +h4) = h3
      (+so, +hs) = sz
      (+hq, +st) = h4
      +R3 = Btc.cat(Btc.le(4n, seq), rest)
      +R2 = Btc.cat(Btc.varbytes(script), R3)
      +R1 = Btc.cat(Btc.le(4n, vout), R2)
      +GI = G(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, seq, Nil{}}, rest)
      %ssoc(txid, Btc.cat(Btc.le(4n, vout), Btc.cat(Btc.varbytes(script), Btc.le(4n, seq))), rest) : {Btc.rtxin(_) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      %ssoc(Btc.le(4n, vout), Btc.cat(Btc.varbytes(script), Btc.le(4n, seq)), rest) : {Btc.rtxin(Btc.cat(txid, _)) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      %ssoc(Btc.varbytes(script), Btc.le(4n, seq), rest) : {Btc.rtxin(Btc.cat(txid, Btc.cat(Btc.le(4n, vout), _))) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      bind(List<&2, Nat>, Btc.TxIn, Btc.rbytes(32n, Btc.cat(txid, R1)), txid, R1,
        a => r1 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), b => r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4)))), GI,
        rt_bytes32(txid, R1, hlen),
        bind(Nat, Btc.TxIn, Btc.rle(4n, R1), vout, R2,
          b => r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, b}, c, d, Nil{}}, r4))), GI,
          rt_le(4n, vout, R2, fits_lt(4n, vout, hv)),
          bind(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(R2), script, R3,
            c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, c, d, Nil{}}, r4)), GI,
            rt_varbytes(script, R3, hs),
            bind(Nat, Btc.TxIn, Btc.rle(4n, R3), seq, rest,
              d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, d, Nil{}}, r4), GI,
              rt_le(4n, seq, rest, fits_lt(4n, seq, hq)), {==}))))

def rt_txout(+o: Btc.TxOut, +rest: List<&2, Nat>, +h: Laws.Out(o)) -> {Btc.rtxout(Btc.cat(Btc.txout(o), rest)) == G(Btc.TxOut, o, rest) : Maybe<&2, Btc.Got<Btc.TxOut>>}:
  match o:
    case Btc.TxOut{Btc.Sats{+hi, +lo}, +script}:
      (+hh, +h1) = h
      (+hl, +sz) = h1
      (+so, +hs) = sz
      +R2 = Btc.cat(Btc.varbytes(script), rest)
      +R1 = Btc.cat(Btc.le(4n, hi), R2)
      +GO = G(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, script}, rest)
      %ssoc(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), Btc.varbytes(script)), rest) : {Btc.rtxout(_) == GO : Maybe<&2, Btc.Got<Btc.TxOut>>}
      %ssoc(Btc.le(4n, hi), Btc.varbytes(script), rest) : {Btc.rtxout(Btc.cat(Btc.le(4n, lo), _)) == GO : Maybe<&2, Btc.Got<Btc.TxOut>>}
      bind(Nat, Btc.TxOut, Btc.rle(4n, Btc.cat(Btc.le(4n, lo), R1)), lo, R1,
        a => r1 => Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), b => r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, r3))), GO,
        rt_le(4n, lo, R1, fits_lt(4n, lo, hl)),
        bind(Nat, Btc.TxOut, Btc.rle(4n, R1), hi, R2,
          b => r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, lo}, c}, r3)), GO,
          rt_le(4n, hi, R2, fits_lt(4n, hi, hh)),
          bind(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(R2), script, rest,
            c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, c}, r3), GO,
            rt_varbytes(script, rest, hs), {==})))

def rt_ins(+xs: List<&2, Btc.TxIn>, +rest: List<&2, Nat>, +h: Laws.Ins(xs)) -> {Btc.rins(Btc.count(Btc.TxIn, xs), Btc.cat(Btc.ins(xs), rest)) == G(List<&2, Btc.TxIn>, strip(xs), rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (+hx, +ht) = h
      +GS = G(List<&2, Btc.TxIn>, Con{strip.one(x), strip(t)}, rest)
      %ssoc(Btc.txin(x), Btc.ins(t), rest) : {Btc.rins(1n+Btc.count(Btc.TxIn, t), _) == GS : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}
      bind(Btc.TxIn, List<&2, Btc.TxIn>, Btc.rtxin(Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(t), rest))), strip.one(x), Btc.cat(Btc.ins(t), rest),
        y => r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(Btc.count(Btc.TxIn, t), r), ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{y, ys}, r2)), GS,
        rt_txin(x, Btc.cat(Btc.ins(t), rest), hx),
        bind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(Btc.count(Btc.TxIn, t), Btc.cat(Btc.ins(t), rest)), strip(t), rest, ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{strip.one(x), ys}, r2), GS,
          rt_ins(t, rest, ht), {==}))

def rt_outs(+ys: List<&2, Btc.TxOut>, +rest: List<&2, Nat>, +h: Laws.Outs(ys)) -> {Btc.routs(Btc.count(Btc.TxOut, ys), Btc.cat(Btc.outs(ys), rest)) == G(List<&2, Btc.TxOut>, ys, rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      (+hy, +ht) = h
      +GS = G(List<&2, Btc.TxOut>, Con{y, t}, rest)
      %ssoc(Btc.txout(y), Btc.outs(t), rest) : {Btc.routs(1n+Btc.count(Btc.TxOut, t), _) == GS : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}
      bind(Btc.TxOut, List<&2, Btc.TxOut>, Btc.rtxout(Btc.cat(Btc.txout(y), Btc.cat(Btc.outs(t), rest))), y, Btc.cat(Btc.outs(t), rest),
        z => r => Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(Btc.count(Btc.TxOut, t), r), zs => r2 => Btc.give(List<&2, Btc.TxOut>, Con{z, zs}, r2)), GS,
        rt_txout(y, Btc.cat(Btc.outs(t), rest), hy),
        bind(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(Btc.count(Btc.TxOut, t), Btc.cat(Btc.outs(t), rest)), t, rest, zs => r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2), GS,
          rt_outs(t, rest, ht), {==}))

def rt_wits(+xs: List<&2, Btc.TxIn>, +rest: List<&2, Nat>, +h: Laws.Ins(xs)) -> {Btc.rwits(strip(xs), Btc.cat(Btc.witnesses(xs), rest)) == G(List<&2, Btc.TxIn>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}, +t}:
      (+hx, +ht) = h
      (+hlen, +h1) = hx
      (+oc, +h2) = h1
      (+hv, +h3) = h2
      (+sz, +h4) = h3
      (+hq, +st) = h4
      +p : Btc.OutPoint = Btc.OutPoint{txid, vout}
      +GW = G(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, w}, t}, rest)
      %ssoc(Btc.witness(w), Btc.witnesses(t), rest) : {Btc.rwits(Con{Btc.TxIn{p, s, q, Nil{}}, strip(t)}, _) == GW : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}
      bind(List<&2, List<&2, Nat>>, List<&2, Btc.TxIn>, Btc.rwitness(Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(t), rest))), w, Btc.cat(Btc.witnesses(t), rest),
        u => r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(strip(t), r), ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, u}, ys}, r2)), GW,
        rt_witness(w, Btc.cat(Btc.witnesses(t), rest), st),
        bind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(strip(t), Btc.cat(Btc.witnesses(t), rest)), t, rest, ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, w}, ys}, r2), GW,
          rt_wits(t, rest, ht), {==}))

# Without witnesses, stripping them changes nothing.
def strip_id(+xs: List<&2, Btc.TxIn>, +e: {Btc.segwit(xs) == False{} : Bool}) -> {strip(xs) == xs : List<&2, Btc.TxIn>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{+p, +s, +q, Nil{}}, +t}:
      %Equal.sym(List<&2, Btc.TxIn>, strip(t), t, strip_id(t, e)) : {Con{Btc.TxIn{p, s, q, Nil{}}, _} == Con{Btc.TxIn{p, s, q, Nil{}}, t} : List<&2, Btc.TxIn>}
      {==}
    case Con{Btc.TxIn{+p, +s, +q, Con{+w, +ws}}, +t}:
      Empty.absurd({strip(Con{Btc.TxIn{p, s, q, Con{w, ws}}, t}) == Con{Btc.TxIn{p, s, q, Con{w, ws}}, t} : List<&2, Btc.TxIn>}, no2(e))

def rt_le_end(+x: Nat, +h: Laws.W32(x)) -> {Btc.rle(4n, Btc.le(4n, x)) == G(Nat, x, Nil{}) : Maybe<&2, Btc.Got<Nat>>}:
  %MList.append_nil(&2, Nat, Btc.le(4n, x)) : {Btc.rle(4n, _) == G(Nat, x, Nil{}) : Maybe<&2, Btc.Got<Nat>>}
  rt_le(4n, x, Nil{}, fits_lt(4n, x, h))

# The first octet is not 0, so it is not a SegWit marker.
def NZ(bs: List<&2, Nat>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, +t}:
      {Nat.is_eq(b, 0n) == False{} : Bool}

def form_legacy(+v: Nat, +bs: List<&2, Nat>, +nz: NZ(bs)) -> {Btc.rtx.form(v, bs) == Btc.rlegacy(v, Btc.rbody(bs)) : Maybe<&2, Btc.Tx>}:
  match bs:
    case Nil{}:
      {==}
    case Con{0n, +t}:
      Empty.absurd({Btc.rtx.form(v, Con{0n, t}) == Btc.rlegacy(v, Btc.rbody(Con{0n, t})) : Maybe<&2, Btc.Tx>}, no2(nz))
    case Con{1n+c, +t}:
      {==}

def nz.big(b: Bool, +m: Nat, +rest: List<&2, Nat>, +ea: {Nat.is_lt(1n+m, 253n) == False{} : Bool}, +eb: {Btc.fits(2n, 1n+m) == b : Bool}) ->
  NZ(Btc.cat(Btc.varint(1n+m), rest)):
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), False{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      %Equal.sym(Bool, Btc.fits(2n, 1n+m), True{}, eb) : NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)}), rest))
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), False{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      %Equal.sym(Bool, Btc.fits(2n, 1n+m), False{}, eb) : NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)}), rest))
      {==}

def nz_varint(a: Bool, +m: Nat, +rest: List<&2, Nat>, +ea: {Nat.is_lt(1n+m, 253n) == a : Bool}) -> NZ(Btc.cat(Btc.varint(1n+m), rest)):
  match a:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), True{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      {==}
    case False{}:
      nz.big(Btc.fits(2n, 1n+m), m, rest, ea, {==})

def rt_body(+xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +rest: List<&2, Nat>, +hi: Laws.Ins(xs), +hc: Laws.W32(Btc.count(Btc.TxIn, xs)), +ho: Laws.Outs(ys), +hd: Laws.W32(Btc.count(Btc.TxOut, ys))) ->
  {Btc.rbody(Btc.cat(Btc.body(xs, ys), rest)) == G(Btc.Body, Btc.Body{strip(xs), ys}, rest) : Maybe<&2, Btc.Got<Btc.Body>>}:
  +cx = Btc.count(Btc.TxIn, xs)
  +cy = Btc.count(Btc.TxOut, ys)
  +R3 = Btc.cat(Btc.outs(ys), rest)
  +R2 = Btc.cat(Btc.varint(cy), R3)
  +R1 = Btc.cat(Btc.ins(xs), R2)
  +GB = G(Btc.Body, Btc.Body{strip(xs), ys}, rest)
  %ssoc(Btc.varint(cx), Btc.cat(Btc.ins(xs), Btc.cat(Btc.varint(cy), Btc.outs(ys))), rest) : {Btc.rbody(_) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  %ssoc(Btc.ins(xs), Btc.cat(Btc.varint(cy), Btc.outs(ys)), rest) : {Btc.rbody(Btc.cat(Btc.varint(cx), _)) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  %ssoc(Btc.varint(cy), Btc.outs(ys), rest) : {Btc.rbody(Btc.cat(Btc.varint(cx), Btc.cat(Btc.ins(xs), _))) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  bind(Nat, Btc.Body, Btc.rvarint(Btc.cat(Btc.varint(cx), R1)), cx, R1,
    n => r1 => Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), a => r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{a, b}, r4)))), GB,
    rt_varint(cx, R1, hc),
    bind(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(cx, R1), strip(xs), R2,
      a => r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{a, b}, r4))), GB,
      rt_ins(xs, R2, hi),
      bind(Nat, Btc.Body, Btc.rvarint(R2), cy, R3,
        m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{strip(xs), b}, r4)), GB,
        rt_varint(cy, R3, hd),
        bind(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(cy, R3), ys, rest, b => r4 => Btc.give(Btc.Body, Btc.Body{strip(xs), b}, r4), GB,
          rt_outs(ys, rest, ho), {==}))))

def rt_form(sw: Bool, +v: Nat, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +lt: Nat, +hv: Laws.W32(v), +hl: Laws.W32(lt), +hi: Laws.Ins(Con{x, xs}),
  +hc: Laws.W32(Btc.count(Btc.TxIn, Con{x, xs})), +ho: Laws.Outs(ys), +hd: Laws.W32(Btc.count(Btc.TxOut, ys)), +e: {Btc.segwit(Con{x, xs}) == sw : Bool}) ->
  {Btc.parse(Btc.serialize.form(sw, Btc.Tx{v, Con{x, xs}, ys, lt})) == Some{Btc.Tx{v, Con{x, xs}, ys, lt}} : Maybe<&2, Btc.Tx>}:
  match sw:
    case True{}:
      +X : List<&2, Btc.TxIn> = Con{x, xs}
      +TX : Btc.Tx = Btc.Tx{v, X, ys, lt}
      +E = Btc.le(4n, lt)
      +W = Btc.cat(Btc.witnesses(X), E)
      +REST = Btc.cat([0n, 1n], Btc.cat(Btc.body(X, ys), W))
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, v), REST)), G(Nat, v, REST), rt_le(4n, v, REST, fits_lt(4n, v, hv))) : {Btc.rtx(_) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Btc.Body>>, Btc.rbody(Btc.cat(Btc.body(X, ys), W)), G(Btc.Body, Btc.Body{strip(X), ys}, W), rt_body(X, ys, W, hi, hc, ho, hd)) : {Btc.rsegwit(v, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>, Btc.rwits(strip(X), W), G(List<&2, Btc.TxIn>, X, E), rt_wits(X, E, hi)) : {Btc.rsegwit.wits(v, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Bool, Btc.segwit(X), True{}, e) : {Bool.pick(Maybe<&2, Btc.Tx>, _, Btc.final(v, X, ys, Btc.rle(4n, E)), None{}) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, E), G(Nat, lt, Nil{}), rt_le_end(lt, hl)) : {Btc.final(v, X, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      {==}
    case False{}:
      +X : List<&2, Btc.TxIn> = Con{x, xs}
      +TX : Btc.Tx = Btc.Tx{v, X, ys, lt}
      +E = Btc.le(4n, lt)
      +cx = Btc.count(Btc.TxIn, X)
      +cy = Btc.count(Btc.TxOut, ys)
      +Z = Btc.cat(Btc.ins(X), Btc.cat(Btc.varint(cy), Btc.outs(ys)))
      +REST = Btc.cat(Btc.varint(cx), Btc.cat(Z, E))
      +nz = nz_varint(Nat.is_lt(1n+Btc.count(Btc.TxIn, xs), 253n), Btc.count(Btc.TxIn, xs), Btc.cat(Z, E), {==})
      %ssoc(Btc.varint(cx), Z, E) : {Btc.parse(Btc.cat(Btc.le(4n, v), _)) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, v), REST)), G(Nat, v, REST), rt_le(4n, v, REST, fits_lt(4n, v, hv))) : {Btc.rtx(_) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Tx>, Btc.rtx.form(v, REST), Btc.rlegacy(v, Btc.rbody(REST)), form_legacy(v, REST, nz)) : {_ == Some{TX} : Maybe<&2, Btc.Tx>}
      %MList.append_assoc(&2, Nat, Btc.varint(cx), Z, E) : {Btc.rlegacy(v, Btc.rbody(_)) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Btc.Body>>, Btc.rbody(Btc.cat(Btc.body(X, ys), E)), G(Btc.Body, Btc.Body{strip(X), ys}, E), rt_body(X, ys, E, hi, hc, ho, hd)) : {Btc.rlegacy(v, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(List<&2, Btc.TxIn>, strip(X), X, strip_id(X, e)) : {Btc.rlegacy(v, Some{Btc.Got{Btc.Body{_, ys}, E}}) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, E), G(Nat, lt, Nil{}), rt_le_end(lt, hl)) : {Btc.final(v, X, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      {==}


def cn_le(+k: Nat, +bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rle(k, bs) == G(Nat, v, r) : Maybe<&2, Btc.Got<Nat>>}) -> CNLE(k, bs, v, r):
  match k bs:
    case 0n _:
      %got_val(Nat, 0n, 0n, bs, v, r, e) : CNLE(0n, bs, _, r)
      %got_rest(Nat, 0n, 0n, bs, v, r, e) : CNLE(0n, bs, 0n, _)
      ({==}, ({==}, o))
    case 1n+j Nil{}:
      Empty.absurd(CNLE(1n+j, Nil{}, v, r), none_some(Btc.Got<Nat>, Btc.Got{v, r}, e))
    case 1n+j Con{+b, +t}:
      (+hb, +ot) = o
      cn_le.cons(Btc.rle(j, t), j, b, t, v, r, hb, {==}, e, w => s => es => cn_le(j, t, w, s, ot, es))

# A successful step: the first parse gave some a and r, and the rest of the parse succeeded from there.
def unbind(-A: Data, -B: Data, -C: Data, m: Maybe<&2, Btc.Got<A>>, -k: A -> List<&2, Nat> -> Maybe<&2, Btc.Got<B>>, +z: Btc.Got<B>,
  +e: {Btc.then(A, B, m, k) == Some{z} : Maybe<&2, Btc.Got<B>>},
  f: @a:A -> @r:List<&2, Nat> -> {m == Some{Btc.Got{a, r}} : Maybe<&2, Btc.Got<A>>} -> {k(a, r) == Some{z} : Maybe<&2, Btc.Got<B>>} -> C) -> C:
  match m:
    case None{}:
      Empty.absurd(C, none_some(Btc.Got<B>, z, e))
    case Some{Btc.Got{+a, +r}}:
      f(a, r, {==}, e)


# bs is the CompactSize of n, then r.
def CV(+bs: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.varint(n), r) : List<&2, Nat>}, Laws.Octets(r))

def big_not_small(c: Bool, +v: Nat, +ec: {Nat.is_lt(v, 253n) == c : Bool}, +ef: {Btc.fits(2n, v) == False{} : Bool}) -> {Nat.is_lt(v, 253n) == False{} : Bool}:
  match c:
    case True{}:
      +ft = lt_fits(2n, v, MNat.lt_of_lt_of_le(v, 253n, Btc.pow256(2n), ec, {==}))
      Empty.absurd({Nat.is_lt(v, 253n) == False{} : Bool}, no2(Equal.trans(Bool, True{}, Btc.fits(2n, v), False{}, Equal.sym(Bool, Btc.fits(2n, v), True{}, ft), ef)))
    case False{}:
      ec

def cn_v2.fin(+t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +c: CNLE(2n, t, v, s), +ec: {Nat.is_le(253n, v) == True{} : Bool}) -> CV(Con{253n, t}, v, s):
  (+et, +rest) = c
  (+hv, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.le(2n, v), s), et) : Laws.Both({Con{253n, _} == Btc.cat(Btc.varint(v), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Nat.is_lt(v, 253n), False{}, MNat.not_lt_of_le(253n, v, ec)) : Laws.Both({Con{253n, Btc.cat(Btc.le(2n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, [v], Bool.pick(List<&2, Nat>, Btc.fits(2n, v), Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)})), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Btc.fits(2n, v), True{}, lt_fits(2n, v, hv)) : Laws.Both({Con{253n, Btc.cat(Btc.le(2n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)}), s) : List<&2, Nat>}, Laws.Octets(s))
  ({==}, os)

def cn_v2.k(c: Bool, +t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(2n, t) == G(Nat, v, s) : Maybe<&2, Btc.Got<Nat>>},
  +ec: {Nat.is_le(253n, v) == c : Bool}, +e: {Bool.pick(Maybe<&2, Btc.Got<Nat>>, c, G(Nat, v, s), None{}) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{253n, t}, n, r):
  match c:
    case True{}:
      %got_val(Nat, 0n, v, s, n, r, e) : CV(Con{253n, t}, _, r)
      %got_rest(Nat, 0n, v, s, n, r, e) : CV(Con{253n, t}, v, _)
      cn_v2.fin(t, v, s, cn_le(2n, t, v, s, ot, em), ec)
    case False{}:
      Empty.absurd(CV(Con{253n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))

def cn_v2(m: Maybe<&2, Btc.Got<Nat>>, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(2n, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.at_least(253n, m) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{253n, t}, n, r):
  match m:
    case None{}:
      Empty.absurd(CV(Con{253n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Some{Btc.Got{+v, +s}}:
      cn_v2.k(Nat.is_le(253n, v), t, v, s, n, r, ot, em, {==}, e)

def cn_v4.fin(+t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +c: CNLE(4n, t, v, s), +ec: {Btc.fits(2n, v) == False{} : Bool}) -> CV(Con{254n, t}, v, s):
  (+et, +rest) = c
  (+hv, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.le(4n, v), s), et) : Laws.Both({Con{254n, _} == Btc.cat(Btc.varint(v), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Nat.is_lt(v, 253n), False{}, big_not_small(Nat.is_lt(v, 253n), v, {==}, ec)) : Laws.Both({Con{254n, Btc.cat(Btc.le(4n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, [v], Bool.pick(List<&2, Nat>, Btc.fits(2n, v), Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)})), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Btc.fits(2n, v), False{}, ec) : Laws.Both({Con{254n, Btc.cat(Btc.le(4n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)}), s) : List<&2, Nat>}, Laws.Octets(s))
  ({==}, os)

def cn_v4.k(c: Bool, +t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(4n, t) == G(Nat, v, s) : Maybe<&2, Btc.Got<Nat>>},
  +ec: {Btc.fits(2n, v) == c : Bool}, +e: {Bool.pick(Maybe<&2, Btc.Got<Nat>>, c, None{}, G(Nat, v, s)) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{254n, t}, n, r):
  match c:
    case True{}:
      Empty.absurd(CV(Con{254n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case False{}:
      %got_val(Nat, 0n, v, s, n, r, e) : CV(Con{254n, t}, _, r)
      %got_rest(Nat, 0n, v, s, n, r, e) : CV(Con{254n, t}, v, _)
      cn_v4.fin(t, v, s, cn_le(4n, t, v, s, ot, em), ec)

def cn_v4(m: Maybe<&2, Btc.Got<Nat>>, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(4n, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.wide(m) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{254n, t}, n, r):
  match m:
    case None{}:
      Empty.absurd(CV(Con{254n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Some{Btc.Got{+v, +s}}:
      cn_v4.k(Btc.fits(2n, v), t, v, s, n, r, ot, em, {==}, e)

def cn_vtag(d: Nat, +b: Nat, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +eb: {Nat.add(253n, d) == b : Nat}, +e: {Btc.rvarint.tag(d, t) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{b, t}, n, r):
  match d:
    case 0n:
      %eb : CV(Con{_, t}, n, r)
      cn_v2(Btc.rle(2n, t), t, n, r, ot, {==}, e)
    case 1n:
      %eb : CV(Con{_, t}, n, r)
      cn_v4(Btc.rle(4n, t), t, n, r, ot, {==}, e)
    case 2n+q:
      Empty.absurd(CV(Con{b, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))

def cn_vsmall(a: Bool, +b: Nat, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +ea: {Nat.is_lt(b, 253n) == a : Bool},
  +e: {Btc.rvarint.small(a, b, t) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{b, t}, n, r):
  match a:
    case True{}:
      %got_val(Nat, 0n, b, t, n, r, e) : CV(Con{b, t}, _, r)
      %got_rest(Nat, 0n, b, t, n, r, e) : CV(Con{b, t}, b, _)
      %Equal.sym(Bool, Nat.is_lt(b, 253n), True{}, ea) :
        Laws.Both({Con{b, t} == Btc.cat(Bool.pick(List<&2, Nat>, _, [b], Bool.pick(List<&2, Nat>, Btc.fits(2n, b), Con{253n, Btc.le(2n, b)}, Con{254n, Btc.le(4n, b)})), t) : List<&2, Nat>}, Laws.Octets(t))
      ({==}, ot)
    case False{}:
      cn_vtag(Nat.sub(b, 253n), b, t, n, r, ot, MNat.add_sub_of_le(253n, b, not_lt_false(b, 253n, ea)), e)

# A CompactSize that parses is the shortest form of its value.
def cn_varint(+bs: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rvarint(bs) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(bs, n, r):
  match bs:
    case Nil{}:
      Empty.absurd(CV(Nil{}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Con{+b, +t}:
      (+hb, +ot) = o
      cn_vsmall(Nat.is_lt(b, 253n), b, t, n, r, ot, {==}, e)


# bs is xs, then r, and xs has n octets.
def CB(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(xs, r) : List<&2, Nat>}, Laws.Both({Btc.len(xs) == n : Nat}, Laws.Octets(r)))

def cn_bytes.build(+j: Nat, +b: Nat, +t: List<&2, Nat>, +ys: List<&2, Nat>, +s: List<&2, Nat>, +c: CB(j, t, ys, s)) -> CB(1n+j, Con{b, t}, Con{b, ys}, s):
  (+et, +rest) = c
  (+el, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(ys, s), et) : Laws.Both({Con{b, _} == Con{b, Btc.cat(ys, s)} : List<&2, Nat>}, Laws.Both({Btc.len(Con{b, ys}) == 1n+j : Nat}, Laws.Octets(s)))
  %el : Laws.Both({Con{b, Btc.cat(ys, s)} == Con{b, Btc.cat(ys, s)} : List<&2, Nat>}, Laws.Both({Btc.len(Con{b, ys}) == 1n+_ : Nat}, Laws.Octets(s)))
  ({==}, ({==}, os))

def cn_bytes.cons(m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +j: Nat, +b: Nat, +t: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +em: {Btc.rbytes(j, t) == m : Maybe<&2, Btc.Got<List<&2, Nat>>>},
  +e: {Btc.rbytes.cons(b, m) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}, ih: @ys:List<&2, Nat> -> @s:List<&2, Nat> -> {Btc.rbytes(j, t) == G(List<&2, Nat>, ys, s) : Maybe<&2, Btc.Got<List<&2, Nat>>>} -> CB(j, t, ys, s)) -> CB(1n+j, Con{b, t}, xs, r):
  match m:
    case None{}:
      Empty.absurd(CB(1n+j, Con{b, t}, xs, r), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{xs, r}, e))
    case Some{Btc.Got{+ys, +s}}:
      %got_val(List<&2, Nat>, Nil{}, Con{b, ys}, s, xs, r, e) : CB(1n+j, Con{b, t}, _, r)
      %got_rest(List<&2, Nat>, Nil{}, Con{b, ys}, s, xs, r, e) : CB(1n+j, Con{b, t}, Con{b, ys}, _)
      cn_bytes.build(j, b, t, ys, s, ih(ys, s, em))

def cn_bytes(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rbytes(n, bs) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CB(n, bs, xs, r):
  match n bs:
    case 0n _:
      %got_val(List<&2, Nat>, Nil{}, Nil{}, bs, xs, r, e) : CB(0n, bs, _, r)
      %got_rest(List<&2, Nat>, Nil{}, Nil{}, bs, xs, r, e) : CB(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j Nil{}:
      Empty.absurd(CB(1n+j, Nil{}, xs, r), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{xs, r}, e))
    case 1n+j Con{+b, +t}:
      (+hb, +ot) = o
      cn_bytes.cons(Btc.rbytes(j, t), j, b, t, xs, r, {==}, e, +ys => +s => +es => cn_bytes(j, t, ys, s, ot, es))

def CVB(+bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_vb.fin2(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +cb: CB(n, r1, xs, r)) -> CVB(bs, xs, r):
  (+e1, +rest) = cb
  (+el, +os) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), eb) : Laws.Both({_ == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(xs, r), e1) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  %el : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(xs, r)) == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  (ssoc(Btc.varint(Btc.len(xs)), xs, r), os)

def cn_vb.fin(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +cv: CV(bs, n, r1), +e2: {Btc.rbytes(n, r1) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CVB(bs, xs, r):
  (+eb, +o1) = cv
  cn_vb.fin2(bs, n, r1, xs, r, eb, cn_bytes(n, r1, xs, r, o1, e2))

def cn_varbytes(+bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rvarbytes(bs) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CVB(bs, xs, r):
  unbind(Nat, List<&2, Nat>, CVB(bs, xs, r), Btc.rvarint(bs), +u => r1 => Btc.rbytes(u, r1), Btc.Got{xs, r}, e,
    +n => +r1 => +e1 => +e2 => cn_vb.fin(bs, n, r1, xs, r, cn_varint(bs, n, r1, o, e1), e2))

# bs is the stack ws, then r, and ws has n items.
def CS(+n: Nat, +bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.stack(ws), r) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, ws) == n : Nat}, Laws.Octets(r)))

def cn_stack.b(+j: Nat, +bs: List<&2, Nat>, +x: List<&2, Nat>, +r1: List<&2, Nat>, +ys: List<&2, List<&2, Nat>>, +r2: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varbytes(x), r1) : List<&2, Nat>},
  +cs: CS(j, r1, ys, r2), +e4: {Btc.give(List<&2, List<&2, Nat>>, Con{x, ys}, r2) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CS(1n+j, bs, ws, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %got_val(List<&2, List<&2, Nat>>, Nil{}, Con{x, ys}, r2, ws, r, e4) : CS(1n+j, bs, _, r)
  %got_rest(List<&2, List<&2, Nat>>, Nil{}, Con{x, ys}, r2, ws, r, e4) : CS(1n+j, bs, Con{x, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varbytes(x), r1), eb) :
    Laws.Both({_ == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+j : Nat}, Laws.Octets(r2)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.stack(ys), r2), e1) :
    Laws.Both({Btc.cat(Btc.varbytes(x), _) == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+j : Nat}, Laws.Octets(r2)))
  %ec :
    Laws.Both({Btc.cat(Btc.varbytes(x), Btc.cat(Btc.stack(ys), r2)) == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+_ : Nat}, Laws.Octets(r2)))
  (ssoc(Btc.varbytes(x), Btc.stack(ys), r2), ({==}, os))

def cn_stack.a(+j: Nat, +bs: List<&2, Nat>, +x: List<&2, Nat>, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +cv: CVB(bs, x, r1),
  +e2: {Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, List<&2, Nat>> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rstack(j, c) == G(List<&2, List<&2, Nat>>, ys, s) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>} -> CS(j, c, ys, s)) -> CS(1n+j, bs, ws, r):
  (+eb, +o1) = cv
  unbind(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, CS(1n+j, bs, ws, r), Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2), Btc.Got{ws, r}, e2,
    +ys => +r2 => +e3 => +e4 => cn_stack.b(j, bs, x, r1, ys, r2, ws, r, eb, ih(r1, ys, r2, o1, e3), e4))

def cn_stack(+n: Nat, +bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rstack(n, bs) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CS(n, bs, ws, r):
  match n:
    case 0n:
      %got_val(List<&2, List<&2, Nat>>, Nil{}, Nil{}, bs, ws, r, e) : CS(0n, bs, _, r)
      %got_rest(List<&2, List<&2, Nat>>, Nil{}, Nil{}, bs, ws, r, e) : CS(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j:
      unbind(List<&2, Nat>, List<&2, List<&2, Nat>>, CS(1n+j, bs, ws, r), Btc.rvarbytes(bs), +x => r1 => Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)), Btc.Got{ws, r}, e,
        +x => +r1 => +e1 => +e2 => cn_stack.a(j, bs, x, r1, ws, r, cn_varbytes(bs, x, r1, o, e1), e2, +c => +ys => +s => +oc => +ec => cn_stack(j, c, ys, s, oc, ec)))

def CW(+bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_w.b(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +cs: CS(n, r1, ws, r)) -> CW(bs, ws, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), eb) : Laws.Both({_ == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.stack(ws), r), e1) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  %ec : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(Btc.stack(ws), r)) == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  (ssoc(Btc.varint(Btc.count(List<&2, Nat>, ws)), Btc.stack(ws), r), os)

def cn_w.a(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +cv: CV(bs, n, r1), +e2: {Btc.rstack(n, r1) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CW(bs, ws, r):
  (+eb, +o1) = cv
  cn_w.b(bs, n, r1, ws, r, eb, cn_stack(n, r1, ws, r, o1, e2))

def cn_witness(+bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rwitness(bs) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CW(bs, ws, r):
  unbind(Nat, List<&2, List<&2, Nat>>, CW(bs, ws, r), Btc.rvarint(bs), +u => r1 => Btc.rstack(u, r1), Btc.Got{ws, r}, e,
    +n => +r1 => +e1 => +e2 => cn_w.a(bs, n, r1, ws, r, cn_varint(bs, n, r1, o, e1), e2))


def assoc3(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>, +r: List<&2, Nat>) -> {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == Btc.cat(Btc.cat(a, Btc.cat(b, c)), r) : List<&2, Nat>}:
  %ssoc(a, Btc.cat(b, c), r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == _ : List<&2, Nat>}
  %ssoc(b, c, r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == Btc.cat(a, _) : List<&2, Nat>}
  {==}

def assoc4(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>, +d: List<&2, Nat>, +r: List<&2, Nat>) -> {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == Btc.cat(Btc.cat(a, Btc.cat(b, Btc.cat(c, d))), r) : List<&2, Nat>}:
  %ssoc(a, Btc.cat(b, Btc.cat(c, d)), r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == _ : List<&2, Nat>}
  %assoc3(b, c, d, r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == Btc.cat(a, _) : List<&2, Nat>}
  {==}

# bs is the input i, then r, and i carries no witness.
def CI(+bs: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.txin(i), r) : List<&2, Nat>}, Laws.Both({strip.one(i) == i : Btc.TxIn}, Laws.Octets(r)))

def cn_txin.s4(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +c: List<&2, Nat>, +d: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +r4: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +e3: {r2 == Btc.cat(Btc.varbytes(c), r3) : List<&2, Nat>},
  +cl: CNLE(4n, r3, d, r4), +e5: {Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e4, +rest) = cl
  (+hd, +o4) = rest
  %got_val(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4, i, r, e5) : CI(bs, _, r)
  %got_rest(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4, i, r, e5) : CI(bs, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(a, r1), e1) : Laws.Both({_ == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.le(4n, b), r2), e2) : Laws.Both({Btc.cat(a, _) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varbytes(c), r3), e3) : Laws.Both({Btc.cat(a, Btc.cat(Btc.le(4n, b), _)) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.le(4n, d), r4), e4) : Laws.Both({Btc.cat(a, Btc.cat(Btc.le(4n, b), Btc.cat(Btc.varbytes(c), _))) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  (assoc4(a, Btc.le(4n, b), Btc.varbytes(c), Btc.le(4n, d), r4), ({==}, o4))

def cn_txin.s3(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +c: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +cv: CVB(r2, c, r3),
  +e: {Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, seq, Nil{}}, r4)) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e3, +o3) = cv
  unbind(Nat, Btc.TxIn, CI(bs, i, r), Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, seq, Nil{}}, r4), Btc.Got{i, r}, e,
    +d => +r4 => +ea => +eb => cn_txin.s4(bs, a, b, c, d, r1, r2, r3, r4, i, r, e1, e2, e3, cn_le(4n, r3, d, r4, o3, ea), eb))

def cn_txin.s2(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +cl: CNLE(4n, r1, b, r2),
  +e: {Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, script, seq, Nil{}}, r4))) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e2, +rest) = cl
  (+hb, +o2) = rest
  unbind(List<&2, Nat>, Btc.TxIn, CI(bs, i, r), Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, script, seq, Nil{}}, r4)), Btc.Got{i, r}, e,
    +c => +r3 => +ea => +eb => cn_txin.s3(bs, a, b, c, r1, r2, r3, i, r, e1, e2, cn_varbytes(r2, c, r3, o2, ea), eb))

def cn_txin.s1(+bs: List<&2, Nat>, +a: List<&2, Nat>, +r1: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +cb: CB(32n, bs, a, r1),
  +e: {Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, vout}, script, seq, Nil{}}, r4)))) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e1, +rest) = cb
  (+el, +o1) = rest
  unbind(Nat, Btc.TxIn, CI(bs, i, r), Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, vout}, script, seq, Nil{}}, r4))), Btc.Got{i, r}, e,
    +b => +r2 => +ea => +eb => cn_txin.s2(bs, a, b, r1, r2, i, r, e1, cn_le(4n, r1, b, r2, o1, ea), eb))

def cn_txin(+bs: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rtxin(bs) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  unbind(List<&2, Nat>, Btc.TxIn, CI(bs, i, r), Btc.rbytes(32n, bs), +txid => +r1 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, seq, Nil{}}, r4)))), Btc.Got{i, r}, e,
    +a => +r1 => +ea => +eb => cn_txin.s1(bs, a, r1, i, r, cn_bytes(32n, bs, a, r1, o, ea), eb))

def CO(+bs: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.txout(y), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_txout.s3(+bs: List<&2, Nat>, +a: Nat, +b: Nat, +c: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.le(4n, a), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +cv: CVB(r2, c, r3),
  +e: {Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, r3) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e3, +o3) = cv
  %got_val(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, Btc.TxOut{Btc.Sats{b, a}, c}, r3, y, r, e) : CO(bs, _, r)
  %got_rest(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, Btc.TxOut{Btc.Sats{b, a}, c}, r3, y, r, e) : CO(bs, Btc.TxOut{Btc.Sats{b, a}, c}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.le(4n, a), r1), e1) : Laws.Both({_ == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.le(4n, b), r2), e2) : Laws.Both({Btc.cat(Btc.le(4n, a), _) == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varbytes(c), r3), e3) : Laws.Both({Btc.cat(Btc.le(4n, a), Btc.cat(Btc.le(4n, b), _)) == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  (assoc3(Btc.le(4n, a), Btc.le(4n, b), Btc.varbytes(c), r3), o3)

def cn_txout.s2(+bs: List<&2, Nat>, +a: Nat, +b: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +e1: {bs == Btc.cat(Btc.le(4n, a), r1) : List<&2, Nat>}, +cl: CNLE(4n, r1, b, r2),
  +e: {Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, script}, r3)) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e2, +rest) = cl
  (+hb, +o2) = rest
  unbind(List<&2, Nat>, Btc.TxOut, CO(bs, y, r), Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, script}, r3), Btc.Got{y, r}, e,
    +c => +r3 => +ea => +eb => cn_txout.s3(bs, a, b, c, r1, r2, r3, y, r, e1, e2, cn_varbytes(r2, c, r3, o2, ea), eb))

def cn_txout.s1(+bs: List<&2, Nat>, +a: Nat, +r1: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +cl: CNLE(4n, bs, a, r1),
  +e: {Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, a}, script}, r3))) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e1, +rest) = cl
  (+ha, +o1) = rest
  unbind(Nat, Btc.TxOut, CO(bs, y, r), Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, a}, script}, r3)), Btc.Got{y, r}, e,
    +b => +r2 => +ea => +eb => cn_txout.s2(bs, a, b, r1, r2, y, r, e1, cn_le(4n, r1, b, r2, o1, ea), eb))

def cn_txout(+bs: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rtxout(bs) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  unbind(Nat, Btc.TxOut, CO(bs, y, r), Btc.rle(4n, bs), +lo => +r1 => Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, script}, r3))), Btc.Got{y, r}, e,
    +a => +r1 => +ea => +eb => cn_txout.s1(bs, a, r1, y, r, cn_le(4n, bs, a, r1, o, ea), eb))


# bs is the inputs xs, then r; there are n of them, and none carries a witness.
def CIS(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.ins(xs), r) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, xs) == n : Nat}, Laws.Both({strip(xs) == xs : List<&2, Btc.TxIn>}, Laws.Octets(r))))

def cn_ins.b(+j: Nat, +bs: List<&2, Nat>, +x: Btc.TxIn, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxIn>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.txin(x), r1) : List<&2, Nat>},
  +es: {strip.one(x) == x : Btc.TxIn}, +cs: CIS(j, r1, ys, r2), +e: {Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CIS(1n+j, bs, xs, r):
  (+e1, +rest) = cs
  (+ec, +rest2) = rest
  (+ess, +os) = rest2
  %got_val(List<&2, Btc.TxIn>, Nil{}, Con{x, ys}, r2, xs, r, e) : CIS(1n+j, bs, _, r)
  %got_rest(List<&2, Btc.TxIn>, Nil{}, Con{x, ys}, r2, xs, r, e) : CIS(1n+j, bs, Con{x, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.txin(x), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+j : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.ins(ys), r2), e1) : Laws.Both({Btc.cat(Btc.txin(x), _) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+j : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %ec : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+_ : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(Btc.TxIn, strip.one(x), x, es) : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+Btc.count(Btc.TxIn, ys) : Nat}, Laws.Both({Con{_, strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Btc.TxIn>, strip(ys), ys, ess) : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+Btc.count(Btc.TxIn, ys) : Nat}, Laws.Both({Con{x, _} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  (ssoc(Btc.txin(x), Btc.ins(ys), r2), ({==}, ({==}, os)))

def cn_ins.a(+j: Nat, +bs: List<&2, Nat>, +x: Btc.TxIn, +r1: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +ci: CI(bs, x, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(j, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2)) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, Btc.TxIn> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rins(j, c) == G(List<&2, Btc.TxIn>, ys, s) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>} -> CIS(j, c, ys, s)) -> CIS(1n+j, bs, xs, r):
  (+eb, +rest) = ci
  (+es, +o1) = rest
  unbind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, CIS(1n+j, bs, xs, r), Btc.rins(j, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2), Btc.Got{xs, r}, e,
    +ys => +r2 => +ea => +ec => cn_ins.b(j, bs, x, r1, ys, r2, xs, r, eb, es, ih(r1, ys, r2, o1, ea), ec))

def cn_ins(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rins(n, bs) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CIS(n, bs, xs, r):
  match n:
    case 0n:
      %got_val(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CIS(0n, bs, _, r)
      %got_rest(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CIS(0n, bs, Nil{}, _)
      ({==}, ({==}, ({==}, o)))
    case 1n+j:
      unbind(Btc.TxIn, List<&2, Btc.TxIn>, CIS(1n+j, bs, xs, r), Btc.rtxin(bs), +x => +r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(j, r), +xs => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, xs}, r2)), Btc.Got{xs, r}, e,
        +x => +r1 => +ea => +eb => cn_ins.a(j, bs, x, r1, xs, r, cn_txin(bs, x, r1, o, ea), eb, +c => +ys => +s => +oc => +ec => cn_ins(j, c, ys, s, oc, ec)))

def COS(+n: Nat, +bs: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.outs(ys), r) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxOut, ys) == n : Nat}, Laws.Octets(r)))

def cn_outs.b(+j: Nat, +bs: List<&2, Nat>, +y: Btc.TxOut, +r1: List<&2, Nat>, +zs: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.txout(y), r1) : List<&2, Nat>},
  +cs: COS(j, r1, zs, r2), +e: {Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}) -> COS(1n+j, bs, ys, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %got_val(List<&2, Btc.TxOut>, Nil{}, Con{y, zs}, r2, ys, r, e) : COS(1n+j, bs, _, r)
  %got_rest(List<&2, Btc.TxOut>, Nil{}, Con{y, zs}, r2, ys, r, e) : COS(1n+j, bs, Con{y, zs}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.txout(y), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+j : Nat}, Laws.Octets(r2)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.outs(zs), r2), e1) : Laws.Both({Btc.cat(Btc.txout(y), _) == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+j : Nat}, Laws.Octets(r2)))
  %ec : Laws.Both({Btc.cat(Btc.txout(y), Btc.cat(Btc.outs(zs), r2)) == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+_ : Nat}, Laws.Octets(r2)))
  (ssoc(Btc.txout(y), Btc.outs(zs), r2), ({==}, os))

def cn_outs.a(+j: Nat, +bs: List<&2, Nat>, +y: Btc.TxOut, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +co: CO(bs, y, r1),
  +e: {Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(j, r1), +zs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2)) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>},
  ih: @c:List<&2, Nat> -> @zs:List<&2, Btc.TxOut> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.routs(j, c) == G(List<&2, Btc.TxOut>, zs, s) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>} -> COS(j, c, zs, s)) -> COS(1n+j, bs, ys, r):
  (+eb, +o1) = co
  unbind(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, COS(1n+j, bs, ys, r), Btc.routs(j, r1), +zs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2), Btc.Got{ys, r}, e,
    +zs => +r2 => +ea => +ec => cn_outs.b(j, bs, y, r1, zs, r2, ys, r, eb, ih(r1, zs, r2, o1, ea), ec))

def cn_outs(+n: Nat, +bs: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.routs(n, bs) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}) -> COS(n, bs, ys, r):
  match n:
    case 0n:
      %got_val(List<&2, Btc.TxOut>, Nil{}, Nil{}, bs, ys, r, e) : COS(0n, bs, _, r)
      %got_rest(List<&2, Btc.TxOut>, Nil{}, Nil{}, bs, ys, r, e) : COS(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j:
      unbind(Btc.TxOut, List<&2, Btc.TxOut>, COS(1n+j, bs, ys, r), Btc.rtxout(bs), +x => +r => Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(j, r), +xs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{x, xs}, r2)), Btc.Got{ys, r}, e,
        +y => +r1 => +ea => +eb => cn_outs.a(j, bs, y, r1, ys, r, cn_txout(bs, y, r1, o, ea), eb, +c => +zs => +s => +oc => +ec => cn_outs(j, c, zs, s, oc, ec)))

# bs is the witnesses of xs, then r, and xs differs from xs0 only in witnesses.
def CWS(+xs0: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.witnesses(xs), r) : List<&2, Nat>}, Laws.Both({Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat}, Laws.Octets(r))))

def cn_wits.b(+txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w0: List<&2, List<&2, Nat>>, +t: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +w: List<&2, List<&2, Nat>>, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxIn>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>,
  +eb: {bs == Btc.cat(Btc.witness(w), r1) : List<&2, Nat>}, +cw: CWS(t, r1, ys, r2), +e: {Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r):
  (+e1, +rest) = cw
  (+ei, +rest2) = rest
  (+ec, +os) = rest2
  %got_val(List<&2, Btc.TxIn>, Nil{}, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2, xs, r, e) : CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, _, r)
  %got_rest(List<&2, Btc.TxIn>, Nil{}, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2, xs, r, e) : CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.witness(w), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.witnesses(ys), r2), e1) : Laws.Both({Btc.cat(Btc.witness(w), _) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, Btc.ins(ys), Btc.ins(t), ei) : Laws.Both({Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(ys), r2)) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}), _) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(Nat, Btc.count(Btc.TxIn, ys), Btc.count(Btc.TxIn, t), ec) : Laws.Both({Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(ys), r2)) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({1n+_ == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  (ssoc(Btc.witness(w), Btc.witnesses(ys), r2), ({==}, ({==}, os)))

def cn_wits.a(+txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w0: List<&2, List<&2, Nat>>, +t: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +w: List<&2, List<&2, Nat>>, +r1: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +cw: CW(bs, w, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(t, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2)) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, Btc.TxIn> -> @s2:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rwits(t, c) == G(List<&2, Btc.TxIn>, ys, s2) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>} -> CWS(t, c, ys, s2)) -> CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r):
  (+eb, +o1) = cw
  unbind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r), Btc.rwits(t, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2), Btc.Got{xs, r}, e,
    +ys => +r2 => +ea => +ec => cn_wits.b(txid, vout, s, q, w0, t, bs, w, r1, ys, r2, xs, r, eb, ih(r1, ys, r2, o1, ea), ec))

def cn_wits(+xs0: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rwits(xs0, bs) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CWS(xs0, bs, xs, r):
  match xs0:
    case Nil{}:
      %got_val(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CWS(Nil{}, bs, _, r)
      %got_rest(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CWS(Nil{}, bs, Nil{}, _)
      ({==}, ({==}, ({==}, o)))
    case Con{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w0}, +t}:
      unbind(List<&2, List<&2, Nat>>, List<&2, Btc.TxIn>, CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r), Btc.rwitness(bs), +w => +r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(t, r), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2)), Btc.Got{xs, r}, e,
        +w => +r1 => +ea => +eb => cn_wits.a(txid, vout, s, q, w0, t, bs, w, r1, xs, r, cn_witness(bs, w, r1, o, ea), eb, +c => +ys => +s2 => +oc => +ec => cn_wits(t, c, ys, s2, oc, ec)))

# bs is the body of b, then r, and its inputs carry no witnesses.
def CBD(+bs: List<&2, Nat>, b: Btc.Body, +r: List<&2, Nat>) -> Data:
  match b:
    case Btc.Body{+xs, +ys}:
      Laws.Both({bs == Btc.cat(Btc.body(xs, ys), r) : List<&2, Nat>}, Laws.Both({strip(xs) == xs : List<&2, Btc.TxIn>}, Laws.Octets(r)))

def cn_body.s4(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +m: Nat, +ys: List<&2, Btc.TxOut>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +r4: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.ins(a), r2) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, a) == n : Nat}, +es: {strip(a) == a : List<&2, Btc.TxIn>},
  +e3: {r2 == Btc.cat(Btc.varint(m), r3) : List<&2, Nat>}, +co: COS(m, r3, ys, r4), +e: {Btc.give(Btc.Body, Btc.Body{a, ys}, r4) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e4, +rest) = co
  (+ed, +o4) = rest
  %got_val(Btc.Body, Btc.Body{a, ys}, Btc.Body{a, ys}, r4, b, r, e) : CBD(bs, _, r)
  %got_rest(Btc.Body, Btc.Body{a, ys}, Btc.Body{a, ys}, r4, b, r, e) : CBD(bs, Btc.Body{a, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), e1) : Laws.Both({_ == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.ins(a), r2), e2) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varint(m), r3), e3) : Laws.Both({Btc.cat(Btc.varint(n), Btc.cat(Btc.ins(a), _)) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.outs(ys), r4), e4) : Laws.Both({Btc.cat(Btc.varint(n), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(m), _))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %ec : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(m), Btc.cat(Btc.outs(ys), r4)))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %ed : Laws.Both({Btc.cat(Btc.varint(Btc.count(Btc.TxIn, a)), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(_), Btc.cat(Btc.outs(ys), r4)))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  (assoc4(Btc.varint(Btc.count(Btc.TxIn, a)), Btc.ins(a), Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys), r4), (es, o4))

def cn_body.s3(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +m: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.ins(a), r2) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, a) == n : Nat}, +es: {strip(a) == a : List<&2, Btc.TxIn>},
  +cv: CV(r2, m, r3), +e: {Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4)) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e3, +o3) = cv
  unbind(List<&2, Btc.TxOut>, Btc.Body, CBD(bs, b, r), Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4), Btc.Got{b, r}, e,
    +ys => +r4 => +ea => +eb => cn_body.s4(bs, n, a, m, ys, r1, r2, r3, r4, b, r, e1, e2, ec, es, e3, cn_outs(m, r3, ys, r4, o3, ea), eb))

def cn_body.s2(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +ci: CIS(n, r1, a, r2),
  +e: {Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4))) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e2, +rest) = ci
  (+ec, +rest2) = rest
  (+es, +o2) = rest2
  unbind(Nat, Btc.Body, CBD(bs, b, r), Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4)), Btc.Got{b, r}, e,
    +m => +r3 => +ea => +eb => cn_body.s3(bs, n, a, m, r1, r2, r3, b, r, e1, e2, ec, es, cn_varint(r2, m, r3, o2, ea), eb))

def cn_body.s1(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +cv: CV(bs, n, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4)))) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e1, +o1) = cv
  unbind(List<&2, Btc.TxIn>, Btc.Body, CBD(bs, b, r), Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4))), Btc.Got{b, r}, e,
    +a => +r2 => +ea => +eb => cn_body.s2(bs, n, a, r1, r2, b, r, e1, cn_ins(n, r1, a, r2, o1, ea), eb))

def cn_body(+bs: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rbody(bs) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  unbind(Nat, Btc.Body, CBD(bs, b, r), Btc.rvarint(bs), +n => +r1 => Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4)))), Btc.Got{b, r}, e,
    +n => +r1 => +ea => +eb => cn_body.s1(bs, n, r1, b, r, cn_varint(bs, n, r1, o, ea), eb))

def rt_tx(+tx: Btc.Tx, +ok: Laws.Valid(tx)) -> {Btc.parse(Btc.serialize(tx)) == Some{tx} : Maybe<&2, Btc.Tx>}:
  match tx:
    case Btc.Tx{+v, Nil{}, +ys, +lt}:
      Empty.absurd({Btc.parse(Btc.serialize(Btc.Tx{v, Nil{}, ys, lt})) == Some{Btc.Tx{v, Nil{}, ys, lt}} : Maybe<&2, Btc.Tx>}, ok)
    case Btc.Tx{+v, Con{+x, +xs}, +ys, +lt}:
      (+hv, +h1) = ok
      (+hl, +h2) = h1
      (+hi, +h3) = h2
      (+hc, +h4) = h3
      (+ho, +hd) = h4
      rt_form(Btc.segwit(Con{x, xs}), v, x, xs, ys, lt, hv, hl, hi, hc, ho, hd, {==})

def Laws.roundtrip(tx, ok):
  rt_tx(tx, ok)

def segwit_strip(+xs: List<&2, Btc.TxIn>) -> {Btc.segwit(strip(xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{+p, +s, +q, +w}, +t}:
      segwit_strip(t)

def no_wit(+xs: List<&2, Btc.TxIn>, +es: {strip(xs) == xs : List<&2, Btc.TxIn>}) -> {Btc.segwit(xs) == False{} : Bool}:
  %es : {Btc.segwit(_) == False{} : Bool}
  segwit_strip(xs)

# Bodies agree when the inputs agree apart from witnesses.
def body_eq(+xs: List<&2, Btc.TxIn>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat}) ->
  {Btc.body(xs, ys) == Btc.body(xs0, ys) : List<&2, Nat>}:
  %ei : {Btc.body(xs, ys) == Btc.cat(Btc.varint(Btc.count(Btc.TxIn, xs0)), Btc.cat(_, Btc.cat(Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys)))) : List<&2, Nat>}
  %ec : {Btc.body(xs, ys) == Btc.cat(Btc.varint(_), Btc.cat(Btc.ins(xs), Btc.cat(Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys)))) : List<&2, Nat>}
  {==}

def canon.leg.d(+v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx,
  +eb: {r == Btc.cat(Btc.body(Con{x, xs}, ys), r2) : List<&2, Nat>}, +es: {strip(Con{x, xs}) == Con{x, xs} : List<&2, Btc.TxIn>},
  +cl: CNLE(4n, r2, lt, Nil{}), +h: {Some{Btc.Tx{v, Con{x, xs}, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  (+el, +rest) = cl
  %some_inj(Btc.Tx, tx, Btc.Tx{v, Con{x, xs}, ys, lt}, tx, h) : {Btc.serialize(_) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}
  %Equal.sym(Bool, Btc.segwit(Con{x, xs}), False{}, no_wit(Con{x, xs}, es)) : {Btc.serialize.form(_, Btc.Tx{v, Con{x, xs}, ys, lt}) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r, Btc.cat(Btc.body(Con{x, xs}, ys), r2), eb) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), _) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.le(4n, lt), Nil{}), el) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), _)) : List<&2, Nat>}
  %MList.append_nil_sym(&2, Nat, Btc.le(4n, lt)) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), _)) : List<&2, Nat>}
  {==}

def canon.leg.c(+v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx, +cb: CBD(r, Btc.Body{Con{x, xs}, ys}, r2),
  +em: {Btc.rle(4n, r2) == G(Nat, lt, Nil{}) : Maybe<&2, Btc.Got<Nat>>}, +h: {Some{Btc.Tx{v, Con{x, xs}, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  (+eb, +rest) = cb
  (+es, +o2) = rest
  canon.leg.d(v, r, x, xs, ys, r2, lt, tx, eb, es, cn_le(4n, r2, lt, Nil{}, o2, em), h)

def canon.leg.b(m: Maybe<&2, Btc.Got<Nat>>, +v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +cb: CBD(r, Btc.Body{Con{x, xs}, ys}, r2),
  +em: {Btc.rle(4n, r2) == m : Maybe<&2, Btc.Got<Nat>>}, +h: {Btc.final(v, Con{x, xs}, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+lt, Nil{}}}:
      canon.leg.c(v, r, x, xs, ys, r2, lt, tx, cb, em, h)
    case Some{Btc.Got{+lt, Con{+b, +bs}}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.leg.a(m: Maybe<&2, Btc.Got<Btc.Body>>, +v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(r), +em: {Btc.rbody(r) == m : Maybe<&2, Btc.Got<Btc.Body>>},
  +h: {Btc.rlegacy(v, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{Nil{}, +ys}, +r2}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{Con{+x, +xs}, +ys}, +r2}}:
      canon.leg.b(Btc.rle(4n, r2), v, r, x, xs, ys, r2, tx, cn_body(r, Btc.Body{Con{x, xs}, ys}, r2, o, em), {==}, h)

def canon.leg(+v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(r), +h: {Btc.rlegacy(v, Btc.rbody(r)) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  canon.leg.a(Btc.rbody(r), v, r, tx, o, {==}, h)

def canon.sw.f(+v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +ew: {r2 == Btc.cat(Btc.witnesses(xs), r3) : List<&2, Nat>},
  +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ecnt: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat},
  +ec: {Btc.segwit(xs) == True{} : Bool}, +cl: CNLE(4n, r3, lt, Nil{}), +h: {Some{Btc.Tx{v, xs, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  (+el, +rest) = cl
  %some_inj(Btc.Tx, tx, Btc.Tx{v, xs, ys, lt}, tx, h) : {Btc.serialize(_) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}
  %Equal.sym(Bool, Btc.segwit(xs), True{}, ec) : {Btc.serialize.form(_, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.body(xs0, ys), r2), eb) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, _}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.witnesses(xs), r3), ew) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), _)}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.le(4n, lt), Nil{}), el) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), Btc.cat(Btc.witnesses(xs), _))}}) : List<&2, Nat>}
  %MList.append_nil_sym(&2, Nat, Btc.le(4n, lt)) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), Btc.cat(Btc.witnesses(xs), _))}}) : List<&2, Nat>}
  %body_eq(xs, xs0, ys, ei, ecnt) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(_, Btc.cat(Btc.witnesses(xs), Btc.le(4n, lt)))}}) : List<&2, Nat>}
  {==}

def canon.sw.e(m: Maybe<&2, Btc.Got<Nat>>, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +ew: {r2 == Btc.cat(Btc.witnesses(xs), r3) : List<&2, Nat>},
  +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ecnt: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat},
  +ec: {Btc.segwit(xs) == True{} : Bool}, +o3: Laws.Octets(r3), +em: {Btc.rle(4n, r3) == m : Maybe<&2, Btc.Got<Nat>>},
  +h: {Btc.final(v, xs, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+lt, Nil{}}}:
      canon.sw.f(v, t, xs0, ys, r2, xs, r3, lt, tx, eb, ew, ei, ecnt, ec, cn_le(4n, r3, lt, Nil{}, o3, em), h)
    case Some{Btc.Got{+lt, Con{+b, +bs}}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.sw.d(c: Bool, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +cw: CWS(xs0, r2, xs, r3), +ec: {Btc.segwit(xs) == c : Bool},
  +h: {Bool.pick(Maybe<&2, Btc.Tx>, c, Btc.final(v, xs, ys, Btc.rle(4n, r3)), None{}) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match c:
    case True{}:
      (+ew, +rest) = cw
      (+ei, +rest2) = rest
      (+ecnt, +o3) = rest2
      canon.sw.e(Btc.rle(4n, r3), v, t, xs0, ys, r2, xs, r3, tx, eb, ew, ei, ecnt, ec, o3, {==}, h)
    case False{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.sw.c(m: Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>},
  +o2: Laws.Octets(r2), +em: {Btc.rwits(xs0, r2) == m : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}, +h: {Btc.rsegwit.wits(v, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+xs, +r3}}:
      canon.sw.d(Btc.segwit(xs), v, t, xs0, ys, r2, xs, r3, tx, eb, cn_wits(xs0, r2, xs, r3, o2, em), {==}, h)

def canon.sw.b(+v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +cb: CBD(t, Btc.Body{xs0, ys}, r2),
  +h: {Btc.rsegwit.wits(v, ys, Btc.rwits(xs0, r2)) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  (+eb, +rest) = cb
  (+es, +o2) = rest
  canon.sw.c(Btc.rwits(xs0, r2), v, t, xs0, ys, r2, tx, eb, o2, {==}, h)

def canon.sw.a(m: Maybe<&2, Btc.Got<Btc.Body>>, +v: Nat, +t: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(t), +em: {Btc.rbody(t) == m : Maybe<&2, Btc.Got<Btc.Body>>},
  +h: {Btc.rsegwit(v, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{+xs0, +ys}, +r2}}:
      canon.sw.b(v, t, xs0, ys, r2, tx, cn_body(t, Btc.Body{xs0, ys}, r2, o, em), h)

def canon.form(+r: List<&2, Nat>, +v: Nat, +tx: Btc.Tx, +o: Laws.Octets(r), +h: {Btc.rtx.form(v, r) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match r:
    case Nil{}:
      canon.leg(v, Nil{}, tx, o, h)
    case Con{0n, Nil{}}:
      canon.leg(v, Con{0n, Nil{}}, tx, o, h)
    case Con{0n, Con{0n, +t}}:
      canon.leg(v, Con{0n, Con{0n, t}}, tx, o, h)
    case Con{0n, Con{1n, +t}}:
      (+h0, +o1) = o
      (+h1, +ot) = o1
      canon.sw.a(Btc.rbody(t), v, t, tx, ot, {==}, h)
    case Con{0n, Con{2n+c, +t}}:
      canon.leg(v, Con{0n, Con{2n+c, t}}, tx, o, h)
    case Con{1n+c, +t}:
      canon.leg(v, Con{1n+c, t}, tx, o, h)

def canon.b(+bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +c: CNLE(4n, bs, v, r), +h: {Btc.rtx.form(v, r) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == bs : List<&2, Nat>}:
  (+eb, +rest) = c
  (+hv, +o) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.le(4n, v), r), eb) : {Btc.serialize(tx) == _ : List<&2, Nat>}
  canon.form(r, v, tx, o, h)

def canon.a(m: Maybe<&2, Btc.Got<Nat>>, +bs: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(bs), +em: {Btc.rle(4n, bs) == m : Maybe<&2, Btc.Got<Nat>>}, +h: {Btc.rtx(m) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == bs : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+v, +r}}:
      canon.b(bs, v, r, tx, cn_le(4n, bs, v, r, o, em), h)

def canon(+bs: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(bs), +h: {Btc.parse(bs) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == bs : List<&2, Nat>}:
  canon.a(Btc.rle(4n, bs), bs, tx, o, {==}, h)

def Laws.canonical(bs, tx, oct, h):
  canon(bs, tx, oct, h)

def at_mid(-A: Data, +pre: List<&2, A>, +x: A, +post: List<&2, A>) -> {Sig.at(A, List.append(&2, A, pre, Con{x, post}), Btc.count(A, pre)) == Some{x} : Maybe<&2, A>}:
  match pre:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      at_mid(A, t, x, post)

def at_mid_i(-A: Data, +pre: List<&2, A>, +x: A, +post: List<&2, A>, +i: Nat, +e: {Btc.count(A, pre) == i : Nat}) ->
  {Sig.at(A, List.append(&2, A, pre, Con{x, post}), i) == Some{x} : Maybe<&2, A>}:
  %e : {Sig.at(A, List.append(&2, A, pre, Con{x, post}), _) == Some{x} : Maybe<&2, A>}
  at_mid(A, pre, x, post)

def acp143.b(+x: Btc.TxIn, +o: Maybe<&2, Sig.Piece>, +b: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat) ->
  {Sig.bip143.go(Some{x}, o, True{}, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, True{}, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match x o:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} None{}:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Some{+op}:
      {==}

def acp143.a(+m1: Maybe<&2, Btc.TxIn>, +m2: Maybe<&2, Btc.TxIn>, +o: Maybe<&2, Sig.Piece>, +c: Bool, +x: Btc.TxIn, +b: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +e1: {m1 == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {m2 == Some{x} : Maybe<&2, Btc.TxIn>}, +hc: {c == True{} : Bool}) ->
  {Sig.bip143.go(m1, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(m2, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  %Equal.sym(Maybe<&2, Btc.TxIn>, m1, Some{x}, e1) : {Sig.bip143.go(_, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(m2, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxIn>, m2, Some{x}, e2) : {Sig.bip143.go(Some{x}, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(_, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Bool, c, True{}, hc) : {Sig.bip143.go(Some{x}, o, _, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Bool, c, True{}, hc) : {Sig.bip143.go(Some{x}, o, True{}, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, _, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  acp143.b(x, o, b, v, i1, i2, lt, sc, a, t)

def Laws.acp_143(v, pre, pre2, x, post, post2, outs, lt, i, sc, a, t, e1, e2, h):
  acp143.a(Sig.at(Btc.TxIn, List.append(&2, Btc.TxIn, pre, Con{x, post}), i), Sig.at(Btc.TxIn, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), i),
    Sig.outs143(Sig.base143(t), outs, i), Sig.acp(t), x, Sig.base143(t), v, List.append(&2, Btc.TxIn, pre, Con{x, post}), List.append(&2, Btc.TxIn, pre2, Con{x, post2}),
    lt, sc, a, t, at_mid_i(Btc.TxIn, pre, x, post, i, e1), at_mid_i(Btc.TxIn, pre2, x, post2, i, e2), h)

def acp341.b(+x: Btc.TxIn, +p: Btc.TxOut, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +b: Nat, +t: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat) ->
  {Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  match x p xx k:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} None{} _:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} Some{Sig.Ext{+sp, +xp}} None{}:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      {==}

def acp341.go(+m1: Maybe<&2, Btc.TxIn>, +m2: Maybe<&2, Btc.TxIn>, +q1: Maybe<&2, Btc.TxOut>, +q2: Maybe<&2, Btc.TxOut>, +x: Btc.TxIn, +p: Btc.TxOut, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +b: Nat, +t: Nat, +v: Nat,
  +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +e1: {m1 == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {m2 == Some{x} : Maybe<&2, Btc.TxIn>}, +e3: {q1 == Some{p} : Maybe<&2, Btc.TxOut>}, +e4: {q2 == Some{p} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip341.go(m1, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(m2, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  %Equal.sym(Maybe<&2, Btc.TxIn>, m1, Some{x}, e1) : {Sig.bip341.go(_, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(m2, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxIn>, m2, Some{x}, e2) : {Sig.bip341.go(Some{x}, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(_, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxOut>, q1, Some{p}, e3) : {Sig.bip341.go(Some{x}, _, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxOut>, q2, Some{p}, e4) : {Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, _, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  acp341.b(x, p, xx, k, b, t, v, i1, i2, outs, p1, p2, lt, i)

def acp341.ok(c: Bool, va: Bool, +x: Btc.TxIn, +p: Btc.TxOut, +b: Nat, +t: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>,
  +lt: Nat, +i: Nat, +ax: Maybe<&2, List<&2, Nat>>, +e1: {Sig.at(Btc.TxIn, i1, i) == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {Sig.at(Btc.TxIn, i2, i) == Some{x} : Maybe<&2, Btc.TxIn>},
  +e3: {Sig.at(Btc.TxOut, p1, i) == Some{p} : Maybe<&2, Btc.TxOut>}, +e4: {Sig.at(Btc.TxOut, p2, i) == Some{p} : Maybe<&2, Btc.TxOut>}, +hc: {c == True{} : Bool}) ->
  {Sig.bip341.ok(Bool.and(va, Bool.or(c, Nat.is_eq(Btc.count(Btc.TxIn, i1), Btc.count(Btc.TxOut, p1)))), c, b, t, v, i1, outs, p1, lt, i, ax) == Sig.bip341.ok(Bool.and(va, Bool.or(c, Nat.is_eq(Btc.count(Btc.TxIn, i2), Btc.count(Btc.TxOut, p2)))), c, b, t, v, i2, outs, p2, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match c va:
    case False{} _:
      Empty.absurd({Sig.bip341.ok(Bool.and(va, Bool.or(False{}, Nat.is_eq(Btc.count(Btc.TxIn, i1), Btc.count(Btc.TxOut, p1)))), False{}, b, t, v, i1, outs, p1, lt, i, ax) == Sig.bip341.ok(Bool.and(va, Bool.or(False{}, Nat.is_eq(Btc.count(Btc.TxIn, i2), Btc.count(Btc.TxOut, p2)))), False{}, b, t, v, i2, outs, p2, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, no(hc))
    case True{} False{}:
      {==}
    case True{} True{}:
      acp341.go(Sig.at(Btc.TxIn, i1, i), Sig.at(Btc.TxIn, i2, i), Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), x, p, Sig.annex(ax), Sig.back341(b, outs, i),
        b, t, v, i1, i2, outs, p1, p2, lt, i, e1, e2, e3, e4)

def Laws.acp_341(v, pre, pre2, x, post, post2, ppre, ppre2, p, ppost, ppost2, outs, lt, i, t, ax, e1, e2, e3, e4, h):
  acp341.ok(Sig.acp(t), Sig.valid341(t), x, p, Nat.mod(t, 4n), t, v, List.append(&2, Btc.TxIn, pre, Con{x, post}), List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs,
    List.append(&2, Btc.TxOut, ppre, Con{p, ppost}), List.append(&2, Btc.TxOut, ppre2, Con{p, ppost2}), lt, i, ax,
    at_mid_i(Btc.TxIn, pre, x, post, i, e1), at_mid_i(Btc.TxIn, pre2, x, post2, i, e2),
    at_mid_i(Btc.TxOut, ppre, p, ppost, i, e3), at_mid_i(Btc.TxOut, ppre2, p, ppost2, i, e4), h)

# A numeral that differs from n gives no proof of equality.
def ne_lit(+a: Nat, +n: Nat, +e: {a == n : Nat}, +d: {Nat.is_eq(a, n) == False{} : Bool}) -> Empty:
  no(Equal.trans(Bool, False{}, Nat.is_eq(a, n), True{}, Equal.sym(Bool, Nat.is_eq(a, n), False{}, d),
    %e : {Nat.is_eq(a, _) == True{} : Bool}
    MNat.is_eq_refl(a)))

def none143.a(+b: Nat, +m: Maybe<&2, Btc.TxIn>, +c: Bool, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +eb: {b == 2n : Nat}) ->
  {Sig.bip143.go(m, Sig.outs143(b, outs, i), c, b, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(b, outs2, i), c, b, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b:
    case 2n:
      {==}
    case 0n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(0n, outs, i), c, 0n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(0n, outs2, i), c, 0n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 2n, eb, {==}))
    case 1n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(1n, outs, i), c, 1n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(1n, outs2, i), c, 1n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 2n, eb, {==}))
    case 3n+k:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(3n+k, outs, i), c, 3n+k, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(3n+k, outs2, i), c, 3n+k, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(3n+k, 2n, eb, {==}))

def Laws.none_143(v, ins, outs, outs2, lt, i, sc, a, t, h):
  none143.a(Sig.base143(t), Sig.at(Btc.TxIn, ins, i), Sig.acp(t), v, ins, outs, outs2, lt, i, sc, a, t, h)

def single143.a(+b: Nat, +m: Maybe<&2, Btc.TxIn>, +c: Bool, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +o: Btc.TxOut, +lt: Nat, +i: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +eb: {b == 3n : Nat}, +e1: {Sig.at(Btc.TxOut, outs, i) == Some{o} : Maybe<&2, Btc.TxOut>}, +e2: {Sig.at(Btc.TxOut, outs2, i) == Some{o} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip143.go(m, Sig.outs143(b, outs, i), c, b, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(b, outs2, i), c, b, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b:
    case 3n:
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs, i), Some{o}, e1) : {Sig.bip143.go(m, Sig.single2(_), c, 3n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.single2(Sig.at(Btc.TxOut, outs2, i)), c, 3n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs2, i), Some{o}, e2) : {Sig.bip143.go(m, Sig.single2(Some{o}), c, 3n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.single2(_), c, 3n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
      {==}
    case 0n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(0n, outs, i), c, 0n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(0n, outs2, i), c, 0n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 3n, eb, {==}))
    case 1n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(1n, outs, i), c, 1n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(1n, outs2, i), c, 1n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 3n, eb, {==}))
    case 2n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(2n, outs, i), c, 2n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(2n, outs2, i), c, 2n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(2n, 3n, eb, {==}))
    case 4n+k:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(4n+k, outs, i), c, 4n+k, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(4n+k, outs2, i), c, 4n+k, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(4n+k, 3n, eb, {==}))

def Laws.single_143(v, ins, pre, pre2, o, post, post2, lt, i, sc, a, t, e1, e2, h):
  single143.a(Sig.base143(t), Sig.at(Btc.TxIn, ins, i), Sig.acp(t), v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), List.append(&2, Btc.TxOut, pre2, Con{o, post2}), o,
    lt, i, sc, a, t, h, at_mid_i(Btc.TxOut, pre, o, post, i, e1), at_mid_i(Btc.TxOut, pre2, o, post2, i, e2))

# The outputs reach a BIP341 message only through front341, so equal fronts give equal messages.
def go_outs(+m: Maybe<&2, Btc.TxIn>, +p: Maybe<&2, Btc.TxOut>, +x: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +o1: List<&2, Btc.TxOut>, +o2: List<&2, Btc.TxOut>, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ef: {Sig.front341(b, o1) == Sig.front341(b, o2) : List<&2, Sig.Piece>}) ->
  {Sig.bip341.go(m, p, x, k, c, b, t, v, ins, o1, prevs, lt, i) == Sig.bip341.go(m, p, x, k, c, b, t, v, ins, o2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  match m p x k:
    case None{} _ _ _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} None{} _ _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} None{} _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} Some{Sig.Ext{+sp, +xp}} None{}:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      %ef : {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{amt, spk}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, o1, prevs, lt, i) == Some{Sig.pcat([Sig.Raw{[0n, t]}, Sig.Raw{Btc.le(4n, v)}, Sig.Raw{Btc.le(4n, lt)}],
        Sig.pcat(Bool.pick(List<&2, Sig.Piece>, c, Nil{}, [Sig.Hashed{Sig.outpoints(ins)}, Sig.Hashed{Sig.amounts(prevs)}, Sig.Hashed{Sig.scripts(prevs)}, Sig.Hashed{Sig.sequences(ins)}]),
        Sig.pcat(_,
        Sig.pcat([Sig.Raw{[sp]}],
        Sig.pcat(Bool.pick(List<&2, Sig.Piece>, c,
            [Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(amt), Btc.cat(Btc.varbytes(spk), Btc.le(4n, q))))}],
            [Sig.Raw{Btc.le(4n, i)}]),
        Sig.pcat(xp, bk))))))} : Maybe<&2, List<&2, Sig.Piece>>}
      {==}

def none341.a(+b: Nat, +ok: Bool, +c: Bool, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +ax: Maybe<&2, List<&2, Nat>>,
  +eb: {b == 2n : Nat}) -> {Sig.bip341.ok(ok, c, b, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, b, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b ok:
    case 2n False{}:
      {==}
    case 2n True{}:
      go_outs(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Some{Nil{}}, c, 2n, t, v, ins, outs, outs2, prevs, lt, i, {==})
    case 0n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 0n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 0n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 2n, eb, {==}))
    case 1n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 1n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 1n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 2n, eb, {==}))
    case 3n+k _:
      Empty.absurd({Sig.bip341.ok(ok, c, 3n+k, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 3n+k, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(3n+k, 2n, eb, {==}))

def Laws.none_341(v, ins, outs, outs2, lt, i, prevs, t, ax, h):
  none341.a(Nat.mod(t, 4n), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, prevs)))), Sig.acp(t), t, v, ins, outs, outs2, prevs, lt, i, ax, h)

def single341.a(+b: Nat, +ok: Bool, +c: Bool, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +o: Btc.TxOut, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ax: Maybe<&2, List<&2, Nat>>, +eb: {b == 3n : Nat}, +e1: {Sig.at(Btc.TxOut, outs, i) == Some{o} : Maybe<&2, Btc.TxOut>}, +e2: {Sig.at(Btc.TxOut, outs2, i) == Some{o} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip341.ok(ok, c, b, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, b, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b ok:
    case 3n False{}:
      {==}
    case 3n True{}:
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs, i), Some{o}, e1) :
        {Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(_)), c, 3n, t, v, ins, outs, prevs, lt, i) == Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Sig.at(Btc.TxOut, outs2, i))), c, 3n, t, v, ins, outs2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs2, i), Some{o}, e2) :
        {Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Some{o})), c, 3n, t, v, ins, outs, prevs, lt, i) == Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(_)), c, 3n, t, v, ins, outs2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
      go_outs(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Some{o})), c, 3n, t, v, ins, outs, outs2, prevs, lt, i, {==})
    case 0n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 0n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 0n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 3n, eb, {==}))
    case 1n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 1n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 1n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 3n, eb, {==}))
    case 2n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 2n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 2n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(2n, 3n, eb, {==}))
    case 4n+k _:
      Empty.absurd({Sig.bip341.ok(ok, c, 4n+k, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 4n+k, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(4n+k, 3n, eb, {==}))

def Laws.single_341(v, ins, pre, pre2, o, post, post2, lt, i, prevs, t, ax, e1, e2, h):
  single341.a(Nat.mod(t, 4n), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, prevs)))), Sig.acp(t), t, v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}),
    List.append(&2, Btc.TxOut, pre2, Con{o, post2}), o, prevs, lt, i, ax, h, at_mid_i(Btc.TxOut, pre, o, post, i, e1), at_mid_i(Btc.TxOut, pre2, o, post2, i, e2))

def nonempty(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      True{}

def tail_of(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      t

def drop_n(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  match n:
    case 0n:
      xs
    case 1n+k:
      drop_n(A, k, tail_of(A, xs))

def app_cancel(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>,
  +e: {List.append(&2, A, xs, ys) == List.append(&2, A, xs, zs) : List<&2, A>}) -> {ys == zs : List<&2, A>}:
  match xs:
    case Nil{}:
      e
    case Con{+x, +t}:
      app_cancel(A, t, ys, zs, Equal.cong(List<&2, A>, List<&2, A>, l => tail_of(A, l), Con{x, List.append(&2, A, t, ys)}, Con{x, List.append(&2, A, t, zs)}, e))

def oct_of(p: Sig.Piece) -> List<&2, Nat>:
  match p:
    case Sig.Raw{+xs}:
      xs
    case Sig.Hashed{+xs}:
      xs
    case Sig.Hashed2{+xs}:
      xs

# The octets of piece n of a message, or nothing.
def oct_at(ps: List<&2, Sig.Piece>, n: Nat) -> List<&2, Nat>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, +t}:
      match n:
        case 0n:
          oct_of(p)
        case 1n+k:
          oct_at(t, k)

def msg_of(mm: Maybe<&2, List<&2, Sig.Piece>>) -> List<&2, Sig.Piece>:
  match mm:
    case None{}:
      Nil{}
    case Some{+ps}:
      ps

def same_msg(+x: Maybe<&2, List<&2, Sig.Piece>>, +y: Maybe<&2, List<&2, Sig.Piece>>, +m: List<&2, Sig.Piece>, +h1: {x == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {y == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) -> {x == y : Maybe<&2, List<&2, Sig.Piece>>}:
  Equal.trans(Maybe<&2, List<&2, Sig.Piece>>, x, Some{m}, y, h1, Equal.sym(Maybe<&2, List<&2, Sig.Piece>>, y, Some{m}, h2))

def vb_rest_inj(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +hx: Laws.W32(Btc.len(xs)), +hy: Laws.W32(Btc.len(ys)),
  +e: {Btc.cat(Btc.varbytes(xs), r1) == Btc.cat(Btc.varbytes(ys), r2) : List<&2, Nat>}) -> Laws.Both({xs == ys : List<&2, Nat>}, {r1 == r2 : List<&2, Nat>}):
  +g = Equal.trans(Maybe<&2, Btc.Got<List<&2, Nat>>>, G(List<&2, Nat>, xs, r1), Btc.rvarbytes(Btc.cat(Btc.varbytes(ys), r2)), G(List<&2, Nat>, ys, r2),
    Equal.trans(Maybe<&2, Btc.Got<List<&2, Nat>>>, G(List<&2, Nat>, xs, r1), Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), r1)), Btc.rvarbytes(Btc.cat(Btc.varbytes(ys), r2)),
      Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), r1)), G(List<&2, Nat>, xs, r1), rt_varbytes(xs, r1, hx)),
      Equal.cong(List<&2, Nat>, Maybe<&2, Btc.Got<List<&2, Nat>>>, z => Btc.rvarbytes(z), Btc.cat(Btc.varbytes(xs), r1), Btc.cat(Btc.varbytes(ys), r2), e)),
    rt_varbytes(ys, r2, hy))
  (got_val(List<&2, Nat>, Nil{}, xs, r1, ys, r2, g), got_rest(List<&2, Nat>, Nil{}, xs, r1, ys, r2, g))

def le_rest_inj(+x: Nat, +y: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +hx: Laws.W32(x), +hy: Laws.W32(y),
  +e: {Btc.cat(Btc.le(4n, x), r1) == Btc.cat(Btc.le(4n, y), r2) : List<&2, Nat>}) -> Laws.Both({x == y : Nat}, {r1 == r2 : List<&2, Nat>}):
  +g = Equal.trans(Maybe<&2, Btc.Got<Nat>>, G(Nat, x, r1), Btc.rle(4n, Btc.cat(Btc.le(4n, y), r2)), G(Nat, y, r2),
    Equal.trans(Maybe<&2, Btc.Got<Nat>>, G(Nat, x, r1), Btc.rle(4n, Btc.cat(Btc.le(4n, x), r1)), Btc.rle(4n, Btc.cat(Btc.le(4n, y), r2)),
      Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, x), r1)), G(Nat, x, r1), rt_le(4n, x, r1, fits_lt(4n, x, hx))),
      Equal.cong(List<&2, Nat>, Maybe<&2, Btc.Got<Nat>>, z => Btc.rle(4n, z), Btc.cat(Btc.le(4n, x), r1), Btc.cat(Btc.le(4n, y), r2), e)),
    rt_le(4n, y, r2, fits_lt(4n, y, hy)))
  (got_val(Nat, 0n, x, r1, y, r2, g), got_rest(Nat, 0n, x, r1, y, r2, g))

def sats_eq(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +eh: {hi == hi2 : Nat}, +el: {lo == lo2 : Nat}) -> {Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}:
  %el : {Btc.Sats{hi, lo} == Btc.Sats{hi2, _} : Btc.Sats}
  %eh : {Btc.Sats{hi, lo} == Btc.Sats{_, lo} : Btc.Sats}
  {==}

def amt.b(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +bh: Laws.W32(hi), +bh2: Laws.W32(hi2), +el: {lo == lo2 : Nat},
  +c: Laws.Both({hi == hi2 : Nat}, {r1 == r2 : List<&2, Nat>})) -> Laws.Both({Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  (+eh, +er) = c
  (sats_eq(hi, lo, hi2, lo2, eh, el), er)

def amt.a(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +bh: Laws.W32(hi), +bh2: Laws.W32(hi2),
  +c: Laws.Both({lo == lo2 : Nat}, {Btc.cat(Btc.le(4n, hi), r1) == Btc.cat(Btc.le(4n, hi2), r2) : List<&2, Nat>})) ->
  Laws.Both({Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  (+el, +eR) = c
  amt.b(hi, lo, hi2, lo2, r1, r2, bh, bh2, el, le_rest_inj(hi, hi2, r1, r2, bh, bh2, eR))

# An amount and what follows it read back uniquely.
def amt_rest_inj(+a: Btc.Sats, +a2: Btc.Sats, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +ha: Laws.Amt(a), +ha2: Laws.Amt(a2),
  +e: {Btc.cat(Sig.amount(a), r1) == Btc.cat(Sig.amount(a2), r2) : List<&2, Nat>}) -> Laws.Both({a == a2 : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  match a a2:
    case Btc.Sats{+hi, +lo} Btc.Sats{+hi2, +lo2}:
      (+bh, +bl) = ha
      (+bh2, +bl2) = ha2
      +e2 = Equal.trans(List<&2, Nat>, Btc.cat(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), r1)), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2), Btc.cat(Btc.le(4n, lo2), Btc.cat(Btc.le(4n, hi2), r2)),
        Equal.trans(List<&2, Nat>, Btc.cat(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), r1)), Btc.cat(Btc.cat(Btc.le(4n, lo), Btc.le(4n, hi)), r1), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2),
          ssoc(Btc.le(4n, lo), Btc.le(4n, hi), r1), e),
        Equal.sym(List<&2, Nat>, Btc.cat(Btc.le(4n, lo2), Btc.cat(Btc.le(4n, hi2), r2)), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2), ssoc(Btc.le(4n, lo2), Btc.le(4n, hi2), r2)))
      amt.a(hi, lo, hi2, lo2, r1, r2, bh, bh2, le_rest_inj(lo, lo2, Btc.cat(Btc.le(4n, hi), r1), Btc.cat(Btc.le(4n, hi2), r2), bl, bl2, e2))

def nil_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +e: {xs == ys : List<&2, Nat>}) -> {Btc.cat(xs, Nil{}) == Btc.cat(ys, Nil{}) : List<&2, Nat>}:
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, Nil{}), xs, ys, e)

def c143.both(+sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +p: Laws.Both({sc == sc2 : List<&2, Nat>}, {Nil{} == Nil{} : List<&2, Nat>}),
  +q: Laws.Both({a == a2 : Btc.Sats}, {Nil{} == Nil{} : List<&2, Nat>})) -> Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  (+es, +rs) = p
  (+ea, +ra) = q
  (es, ea)

def c143.fin(+a: Btc.Sats, +a2: Btc.Sats, +sc: List<&2, Nat>, +sc2: List<&2, Nat>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +ev: {Btc.varbytes(sc) == Btc.varbytes(sc2) : List<&2, Nat>}, +ea: {Sig.amount(a) == Sig.amount(a2) : List<&2, Nat>}) -> Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  (+h1, +r1) = ok
  (+h2, +r2) = r1
  (+ha, +ha2) = r2
  c143.both(sc, sc2, a, a2, vb_rest_inj(sc, sc2, Nil{}, Nil{}, h1, h2, nil_r(Btc.varbytes(sc), Btc.varbytes(sc2), ev)),
    amt_rest_inj(a, a2, Nil{}, Nil{}, ha, ha2, nil_r(Sig.amount(a), Sig.amount(a2), ea)))

def c143.go(+mi: Maybe<&2, Btc.TxIn>, +o: Maybe<&2, Sig.Piece>, +c: Bool, +b: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +t: Nat, +m: List<&2, Sig.Piece>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +h1: {Sig.bip143.go(mi, o, c, b, v, ins, lt, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip143.go(mi, o, c, b, v, ins, lt, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  match mi o:
    case None{} _:
      Empty.absurd(Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}), none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} None{}:
      Empty.absurd(Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}), none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{+op}:
      +eq = same_msg(Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), m, h1, h2)
      c143.fin(a, a2, sc, sc2, ok,
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 4n), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), eq),
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 5n), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), eq))

def c143.top(+tx: Btc.Tx, +i: Nat, +sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +t: Nat, +m: List<&2, Sig.Piece>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +h1: {Sig.bip143(tx, i, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip143(tx, i, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  match tx:
    case Btc.Tx{+v, +ins, +outs, +lt}:
      c143.go(Sig.at(Btc.TxIn, ins, i), Sig.outs143(Sig.base143(t), outs, i), Sig.acp(t), Sig.base143(t), v, ins, lt, sc, sc2, a, a2, t, m, ok, h1, h2)

def Laws.commits_143(tx, i, sc, sc2, a, a2, t, m, ok, h1, h2):
  c143.top(tx, i, sc, sc2, a, a2, t, m, ok, h1, h2)

def both_l(-A: Data, -B: Data, +p: Laws.Both(A, B)) -> A:
  (+x, +y) = p
  x

def both_r(-A: Data, -B: Data, +p: Laws.Both(A, B)) -> B:
  (+x, +y) = p
  y

def out_at(+ys: List<&2, Btc.TxOut>, +i: Nat, +o: Btc.TxOut, +h: Laws.Outs(ys), +e: {Sig.at(Btc.TxOut, ys, i) == Some{o} : Maybe<&2, Btc.TxOut>}) -> Laws.Out(o):
  match ys i:
    case Nil{} _:
      Empty.absurd(Laws.Out(o), none_some(Btc.TxOut, o, e))
    case Con{+y, +t} 0n:
      (+hy, +ht) = h
      %some_inj(Btc.TxOut, y, y, o, e) : Laws.Out(_)
      hy
    case Con{+y, +t} 1n+j:
      (+hy, +ht) = h
      out_at(t, j, o, ht, e)

# Outputs whose amounts and scripts serialize the same are the same outputs.
def outs_inj(+p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +h1: Laws.Outs(p1), +h2: Laws.Outs(p2), +ea: {Sig.amounts(p1) == Sig.amounts(p2) : List<&2, Nat>},
  +es: {Sig.scripts(p1) == Sig.scripts(p2) : List<&2, Nat>}) -> {p1 == p2 : List<&2, Btc.TxOut>}:
  match p1 p2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Btc.TxOut{Btc.Sats{+hi, +lo}, +s}, +t}:
      Empty.absurd({Nil{} == Con{Btc.TxOut{Btc.Sats{hi, lo}, s}, t} : List<&2, Btc.TxOut>},
        no(Equal.cong(List<&2, Nat>, Bool, z => nonempty(Nat, z), Nil{}, Btc.cat(Sig.amount(Btc.Sats{hi, lo}), Sig.amounts(t)), ea)))
    case Con{Btc.TxOut{Btc.Sats{+hi, +lo}, +s}, +t} Nil{}:
      Empty.absurd({Con{Btc.TxOut{Btc.Sats{hi, lo}, s}, t} == Nil{} : List<&2, Btc.TxOut>},
        no2(Equal.cong(List<&2, Nat>, Bool, z => nonempty(Nat, z), Btc.cat(Sig.amount(Btc.Sats{hi, lo}), Sig.amounts(t)), Nil{}, ea)))
    case Con{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +s1}, +t1} Con{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +s2}, +t2}:
      (+o1, +r1) = h1
      (+bh1, +x1) = o1
      (+bl1, +sz1) = x1
      (+oc1, +hs1) = sz1
      (+o2, +r2) = h2
      (+bh2, +x2) = o2
      (+bl2, +sz2) = x2
      (+oc2, +hs2) = sz2
      +ar = amt_rest_inj(Btc.Sats{hi1, lo1}, Btc.Sats{hi2, lo2}, Sig.amounts(t1), Sig.amounts(t2), (bh1, bl1), (bh2, bl2), ea)
      +vr = vb_rest_inj(s1, s2, Sig.scripts(t1), Sig.scripts(t2), hs1, hs2, es)
      +ih = outs_inj(t1, t2, r1, r2, both_r({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Sig.amounts(t1) == Sig.amounts(t2) : List<&2, Nat>}, ar),
        both_r({s1 == s2 : List<&2, Nat>}, {Sig.scripts(t1) == Sig.scripts(t2) : List<&2, Nat>}, vr))
      %both_l({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Sig.amounts(t1) == Sig.amounts(t2) : List<&2, Nat>}, ar) :
        {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{_, s2}, t2} : List<&2, Btc.TxOut>}
      %both_l({s1 == s2 : List<&2, Nat>}, {Sig.scripts(t1) == Sig.scripts(t2) : List<&2, Nat>}, vr) :
        {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{Btc.Sats{hi1, lo1}, _}, t2} : List<&2, Btc.TxOut>}
      %ih : {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, _} : List<&2, Btc.TxOut>}
      {==}

def c341.acp(+txid: List<&2, Nat>, +vout: Nat, +q: Nat, +hi1: Nat, +lo1: Nat, +spk1: List<&2, Nat>, +hi2: Nat, +lo2: Nat, +spk2: List<&2, Nat>, +o1: Laws.Out(Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}), +o2: Laws.Out(Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}),
  +ei: {Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)))) == Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)))) : List<&2, Nat>}) -> {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}:
  (+bh1, +x1) = o1
  (+bl1, +sz1) = x1
  (+oc1, +hs1) = sz1
  (+bh2, +x2) = o2
  (+bl2, +sz2) = x2
  (+oc2, +hs2) = sz2
  +eo = app_cancel(Nat, Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))),
    Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))), ei)
  +ar = amt_rest_inj(Btc.Sats{hi1, lo1}, Btc.Sats{hi2, lo2}, Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)), (bh1, bl1), (bh2, bl2), eo)
  +vr = vb_rest_inj(spk1, spk2, Btc.le(4n, q), Btc.le(4n, q), hs1, hs2,
    both_r({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)) == Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)) : List<&2, Nat>}, ar))
  %both_l({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)) == Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)) : List<&2, Nat>}, ar) :
    {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{_, spk2}} : Maybe<&2, Btc.TxOut>}
  %both_l({spk1 == spk2 : List<&2, Nat>}, {Btc.le(4n, q) == Btc.le(4n, q) : List<&2, Nat>}, vr) : {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi1, lo1}, _}} : Maybe<&2, Btc.TxOut>}
  {==}

def c341.main(c: Bool, +txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w: List<&2, List<&2, Nat>>, +hi1: Nat, +lo1: Nat, +spk1: List<&2, Nat>, +hi2: Nat, +lo2: Nat, +spk2: List<&2, Nat>,
  +sp: Nat, +xp: List<&2, Sig.Piece>, +bk: List<&2, Sig.Piece>, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +ep1: {Sig.at(Btc.TxOut, p1, i) == Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} : Maybe<&2, Btc.TxOut>}, +ep2: {Sig.at(Btc.TxOut, p2, i) == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>},
  +h1: {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, outs, p1, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, outs, p2, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) -> {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}:
  match c:
    case True{}:
      (+hp1, +hp2) = ok
      +eq = same_msg(Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p2, lt, i), m, h1, h2)
      +ed = Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Sig.Piece>, mm => drop_n(Sig.Piece, 3n, msg_of(mm)), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p2, lt, i), eq)
      +ec = app_cancel(Sig.Piece, Sig.front341(b, outs), Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, ed)
      c341.acp(txid, vout, q, hi1, lo1, spk1, hi2, lo2, spk2, out_at(p1, i, Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}, hp1, ep1), out_at(p2, i, Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}, hp2, ep2),
        Equal.cong(List<&2, Sig.Piece>, List<&2, Nat>, l => oct_at(l, 1n), Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, ec))
    case False{}:
      (+hp1, +hp2) = ok
      +eq = same_msg(Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), m, h1, h2)
      +ep = outs_inj(p1, p2, hp1, hp2,
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 4n), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), eq),
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 5n), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), eq))
      Equal.trans(Maybe<&2, Btc.TxOut>, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Sig.at(Btc.TxOut, p2, i), Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}},
        Equal.trans(Maybe<&2, Btc.TxOut>, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, p1, i), Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, ep1),
          Equal.cong(List<&2, Btc.TxOut>, Maybe<&2, Btc.TxOut>, l => Sig.at(Btc.TxOut, l, i), p1, p2, ep)),
        ep2)

def c341.go(+mi: Maybe<&2, Btc.TxIn>, +q1: Maybe<&2, Btc.TxOut>, +q2: Maybe<&2, Btc.TxOut>, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>,
  +lt: Nat, +i: Nat, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)), +ep1: {Sig.at(Btc.TxOut, p1, i) == q1 : Maybe<&2, Btc.TxOut>}, +ep2: {Sig.at(Btc.TxOut, p2, i) == q2 : Maybe<&2, Btc.TxOut>},
  +h1: {Sig.bip341.go(mi, q1, xx, k, c, b, t, v, ins, outs, p1, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.go(mi, q2, xx, k, c, b, t, v, ins, outs, p2, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {q1 == q2 : Maybe<&2, Btc.TxOut>}:
  match mi q1 q2 xx k:
    case None{} _ _ _ _:
      Empty.absurd({q1 == q2 : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} None{} _ _ _:
      Empty.absurd({None{} == q2 : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} None{} _ _:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == None{} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h2))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} None{} _:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} Some{Sig.Ext{+sp, +xp}} None{}:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      c341.main(c, txid, vout, s, q, w, hi1, lo1, spk1, hi2, lo2, spk2, sp, xp, bk, b, t, v, ins, outs, p1, p2, lt, i, m, ok, ep1, ep2, h1, h2)

def c341.ok(ok1: Bool, ok2: Bool, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ax: Maybe<&2, List<&2, Nat>>, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +h1: {Sig.bip341.ok(ok1, c, b, t, v, ins, outs, p1, lt, i, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.ok(ok2, c, b, t, v, ins, outs, p2, lt, i, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}:
  match ok1 ok2:
    case False{} _:
      Empty.absurd({Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case True{} False{}:
      Empty.absurd({Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h2))
    case True{} True{}:
      c341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), Sig.annex(ax), Sig.back341(b, outs, i), c, b, t, v, ins, outs, p1, p2,
        lt, i, m, ok, {==}, {==}, h1, h2)

def c341.top(+tx: Btc.Tx, +i: Nat, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +t: Nat, +ax: Maybe<&2, List<&2, Nat>>, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +h1: {Sig.bip341(tx, i, p1, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341(tx, i, p2, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}:
  match tx:
    case Btc.Tx{+v, +ins, +outs, +lt}:
      c341.ok(Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, p1)))), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, p2)))), Sig.acp(t), Nat.mod(t, 4n), t, v, ins, outs, p1, p2,
        lt, i, ax, m, ok, h1, h2)

def Laws.commits_341(tx, i, prevs, prevs2, t, ax, m, ok, h1, h2):
  c341.top(tx, i, prevs, prevs2, t, ax, m, ok, h1, h2)

def len_app_l(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> MNat.le(Btc.len(xs), Btc.len(Btc.cat(xs, ys))):
  %MList.length_append_sym(&2, Nat, xs, ys) : MNat.le(Btc.len(xs), _)
  MNat.le_add_right(Btc.len(xs), Btc.len(ys))

def len_app_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> MNat.le(Btc.len(ys), Btc.len(Btc.cat(xs, ys))):
  %MList.length_append_sym(&2, Nat, xs, ys) : MNat.le(Btc.len(ys), _)
  MNat.le_add_left(Btc.len(ys), Btc.len(xs))

def one_le_entry(+x: Nat, +ks: List<&2, Nat>, +v: List<&2, Nat>) -> MNat.le(1n, Btc.len(Psbt.entry(Psbt.Entry{Con{x, ks}, v}))):
  +vk = Btc.varbytes(Con{x, ks})
  MNat.le_trans(1n, Btc.len(vk), Btc.len(Btc.cat(vk, Btc.varbytes(v))),
    MNat.le_trans(1n, Btc.len(Con{x, ks}), Btc.len(vk), MNat.succ_le_succ(0n, Btc.len(ks), MNat.zero_le(Btc.len(ks))),
      len_app_r(Btc.varint(Btc.len(Con{x, ks})), Con{x, ks})),
    len_app_l(vk, Btc.varbytes(v)))

# A map has fewer entries than octets.
def map_len(+m: List<&2, Psbt.Entry>, +ok: Laws.MapOK(m)) -> MNat.le(1n+Btc.count(Psbt.Entry, m), Btc.len(Psbt.map(m))):
  match m:
    case Nil{}:
      {==}
    case Con{Psbt.Entry{Nil{}, +v}, +t}:
      (+he, +ht) = ok
      (+hk, +hr) = he
      Empty.absurd(MNat.le(1n+Btc.count(Psbt.Entry, Con{Psbt.Entry{Nil{}, v}, t}), Btc.len(Psbt.map(Con{Psbt.Entry{Nil{}, v}, t}))), hk)
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t}:
      (+he, +ht) = ok
      %MList.length_append_sym(&2, Nat, Psbt.entry(Psbt.Entry{Con{x, ks}, v}), Psbt.map(t)) : MNat.le(1n+(1n+Btc.count(Psbt.Entry, t)), _)
      MNat.add_le_add(1n, 1n+Btc.count(Psbt.Entry, t), Btc.len(Psbt.entry(Psbt.Entry{Con{x, ks}, v})), Btc.len(Psbt.map(t)), one_le_entry(x, ks, v), map_len(t, ht))

def map_lt(+m: List<&2, Psbt.Entry>, +rest: List<&2, Nat>, +ok: Laws.MapOK(m)) -> MNat.lt(Btc.count(Psbt.Entry, m), Btc.len(Btc.cat(Psbt.map(m), rest))):
  %MNat.is_lt_eq_succ_le_sym(Btc.count(Psbt.Entry, m), Btc.len(Btc.cat(Psbt.map(m), rest))) : {_ == True{} : Bool}
  MNat.le_trans(1n+Btc.count(Psbt.Entry, m), Btc.len(Psbt.map(m)), Btc.len(Btc.cat(Psbt.map(m), rest)), map_len(m, ok), len_app_l(Psbt.map(m), rest))

def rt_map(+m: List<&2, Psbt.Entry>, +rest: List<&2, Nat>, +f: Nat, +ok: Laws.MapOK(m), +hf: MNat.lt(Btc.count(Psbt.Entry, m), f)) ->
  {Psbt.rmap(f, Btc.cat(Psbt.map(m), rest)) == G(List<&2, Psbt.Entry>, m, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}:
  match m f:
    case Nil{} 0n:
      Empty.absurd({Psbt.rmap(0n, Btc.cat(Psbt.map(Nil{}), rest)) == G(List<&2, Psbt.Entry>, Nil{}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, MNat.lt_irrefl(0n, hf))
    case Nil{} 1n+g:
      {==}
    case Con{Psbt.Entry{Nil{}, +v}, +t} _:
      (+he, +ht) = ok
      (+hk, +hr) = he
      Empty.absurd({Psbt.rmap(f, Btc.cat(Psbt.map(Con{Psbt.Entry{Nil{}, v}, t}), rest)) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Nil{}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, hk)
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t} 0n:
      Empty.absurd({Psbt.rmap(0n, Btc.cat(Psbt.map(Con{Psbt.Entry{Con{x, ks}, v}, t}), rest)) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, MNat.lt_zero(1n+Btc.count(Psbt.Entry, t), hf))
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t} 1n+g:
      (+he, +ht) = ok
      (+hk, +hr) = he
      (+hkl, +hvl) = hr
      +vk = Btc.varbytes(Con{x, ks})
      +vv = Btc.varbytes(v)
      +mt = Psbt.map(t)
      +R2 = Btc.cat(mt, rest)
      +R1 = Btc.cat(vv, R2)
      %Equal.trans(List<&2, Nat>, Btc.cat(vk, R1), Btc.cat(Btc.cat(vk, vv), R2), Btc.cat(Btc.cat(Btc.cat(vk, vv), mt), rest), ssoc(vk, vv, R2), ssoc(Btc.cat(vk, vv), mt, rest)) :
        {Psbt.rmap(1n+g, _) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}
      bind(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(Btc.cat(vk, R1)), Con{x, ks}, R1, +k => +r => Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_varbytes(Con{x, ks}, R1, hkl),
        bind(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(Btc.cat(vv, R2)), v, R2, +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v2}, es}, r3)), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_varbytes(v, R2, hvl),
          bind(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, R2), t, rest, +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_map(t, rest, g, ht, MNat.lt_of_succ_lt_succ(Btc.count(Psbt.Entry, t), g, hf)), {==})))

def rt_maps(+ms: List<&2, List<&2, Psbt.Entry>>, +rest: List<&2, Nat>, +ok: Laws.MapsOK(ms)) -> {Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, ms), Btc.cat(Psbt.maps(ms), rest)) == G(List<&2, List<&2, Psbt.Entry>>, ms, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      (+hm, +ht) = ok
      +R = Btc.cat(Psbt.maps(t), rest)
      +B = Btc.cat(Psbt.map(m), R)
      %ssoc(Psbt.map(m), Psbt.maps(t), rest) : {Psbt.rmaps(1n+Btc.count(List<&2, Psbt.Entry>, t), _) == G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}
      bind(List<&2, Psbt.Entry>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmap(Btc.len(B), B), m, R,
        +m2 => +r => Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, t), r), +ms2 => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m2, ms2}, r2)), G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest),
        rt_map(m, R, Btc.len(B), hm, map_lt(m, R, hm)),
        bind(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, t), R), t, rest, +ms2 => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms2}, r2), G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest),
          rt_maps(t, rest, ht), {==}))

def rt_psbt(+p: Psbt.Psbt, +ok: Laws.PsbtOK(p)) -> {Psbt.parse(Psbt.serialize(p)) == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      (+hg, +r1) = ok
      (+hi, +r2) = r1
      (+ho, +r3) = r2
      (+hs, +hv) = r3
      +P : Psbt.Psbt = Psbt.Psbt{g, ins, outs}
      +mo = Psbt.maps(outs)
      +R2 = Btc.cat(Psbt.maps(ins), mo)
      +R = Btc.cat(Psbt.map(g), R2)
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>, Psbt.rmap(Btc.len(R), R), G(List<&2, Psbt.Entry>, g, R2), rt_map(g, R2, Btc.len(R), hg, map_lt(g, R2, hg))) : {Psbt.keep(Psbt.body(_)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Psbt.Shape>, Psbt.shape(g), Some{Psbt.Shape{Btc.count(List<&2, Psbt.Entry>, ins), Btc.count(List<&2, Psbt.Entry>, outs)}}, hs) :
        {Psbt.keep(Psbt.body.shape(_, g, R2)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, ins), R2), G(List<&2, List<&2, Psbt.Entry>>, ins, mo), rt_maps(ins, mo, hi)) :
        {Psbt.keep(Psbt.final.ins(g, Btc.count(List<&2, Psbt.Entry>, outs), _)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %MList.append_nil(&2, Nat, mo) : {Psbt.keep(Psbt.final.outs(g, ins, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, outs), _))) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, outs), Btc.cat(mo, Nil{})), G(List<&2, List<&2, Psbt.Entry>>, outs, Nil{}), rt_maps(outs, Nil{}, ho)) :
        {Psbt.keep(Psbt.final.outs(g, ins, _)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Bool, Psbt.valid(P), True{}, hv) : {Bool.pick(Maybe<&2, Psbt.Psbt>, _, Some{P}, None{}) == Some{P} : Maybe<&2, Psbt.Psbt>}
      {==}

def Laws.psbt_roundtrip(p, ok):
  rt_psbt(p, ok)

def cn_map.e(+bs: List<&2, Nat>, +x: Nat, +ks: List<&2, Nat>, +r1: List<&2, Nat>, +v: List<&2, Nat>, +r2: List<&2, Nat>, +es: List<&2, Psbt.Entry>, +r3: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varbytes(Con{x, ks}), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.varbytes(v), r2) : List<&2, Nat>}, +c3: Laws.Both({r2 == Btc.cat(Psbt.map(es), r3) : List<&2, Nat>}, Laws.Octets(r3)),
  +e: {Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e3, +o3) = c3
  +E : List<&2, Psbt.Entry> = Con{Psbt.Entry{Con{x, ks}, v}, es}
  %got_val(List<&2, Psbt.Entry>, Nil{}, E, r3, m, r, e) : Laws.Both({bs == Btc.cat(Psbt.map(_), r) : List<&2, Nat>}, Laws.Octets(r))
  %got_rest(List<&2, Psbt.Entry>, Nil{}, E, r3, m, r, e) : Laws.Both({bs == Btc.cat(Psbt.map(E), _) : List<&2, Nat>}, Laws.Octets(_))
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varbytes(Con{x, ks}), r1), e1) : Laws.Both({_ == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.varbytes(v), r2), e2) : Laws.Both({Btc.cat(Btc.varbytes(Con{x, ks}), _) == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Psbt.map(es), r3), e3) : Laws.Both({Btc.cat(Btc.varbytes(Con{x, ks}), Btc.cat(Btc.varbytes(v), _)) == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, Btc.cat(Btc.varbytes(Con{x, ks}), Btc.cat(Btc.varbytes(v), Btc.cat(Psbt.map(es), r3))), Btc.cat(Btc.cat(Btc.varbytes(Con{x, ks}), Btc.varbytes(v)), Btc.cat(Psbt.map(es), r3)),
    ssoc(Btc.varbytes(Con{x, ks}), Btc.varbytes(v), Btc.cat(Psbt.map(es), r3))) :
    Laws.Both({_ == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  (ssoc(Btc.cat(Btc.varbytes(Con{x, ks}), Btc.varbytes(v)), Psbt.map(es), r3), o3)

def cn_map.v(+g: Nat, +bs: List<&2, Nat>, +x: Nat, +ks: List<&2, Nat>, +r1: List<&2, Nat>, +v: List<&2, Nat>, +r2: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varbytes(Con{x, ks}), r1) : List<&2, Nat>}, +cv: CVB(r1, v, r2),
  +e: {Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3)) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, ih: @c:List<&2, Nat> -> @es:List<&2, Psbt.Entry> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmap(g, c) == G(List<&2, Psbt.Entry>, es, s) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>} -> Laws.Both({c == Btc.cat(Psbt.map(es), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e2, +o2) = cv
  unbind(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3), Btc.Got{m, r}, e,
    +es => +r3 => +ea => +eb => cn_map.e(bs, x, ks, r1, v, r2, es, r3, m, r, e1, e2, ih(r2, es, r3, o2, ea), eb))

def cn_map.k(+g: Nat, +bs: List<&2, Nat>, +k: List<&2, Nat>, +r: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +rr: List<&2, Nat>, +cv: CVB(bs, k, r),
  +e: {Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))) == G(List<&2, Psbt.Entry>, m, rr) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, ih: @c:List<&2, Nat> -> @es:List<&2, Psbt.Entry> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmap(g, c) == G(List<&2, Psbt.Entry>, es, s) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>} -> Laws.Both({c == Btc.cat(Psbt.map(es), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.map(m), rr) : List<&2, Nat>}, Laws.Octets(rr)):
  match k:
    case Nil{}:
      %got_val(List<&2, Psbt.Entry>, Nil{}, Nil{}, r, m, rr, e) : Laws.Both({bs == Btc.cat(Psbt.map(_), rr) : List<&2, Nat>}, Laws.Octets(rr))
      %got_rest(List<&2, Psbt.Entry>, Nil{}, Nil{}, r, m, rr, e) : Laws.Both({bs == Btc.cat(Psbt.map(Nil{}), _) : List<&2, Nat>}, Laws.Octets(_))
      cv
    case Con{+x, +ks}:
      (+e1, +o1) = cv
      unbind(List<&2, Nat>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), rr) : List<&2, Nat>}, Laws.Octets(rr)), Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v2}, es}, r3)), Btc.Got{m, rr}, e,
        +v => +r2 => +ea => +eb => cn_map.v(g, bs, x, ks, r, v, r2, m, rr, e1, cn_varbytes(r, v, r2, o1, ea), eb, ih))

# A map that parses is the map's own octets, then the rest.
def cn_map(+f: Nat, +bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Psbt.rmap(f, bs) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  match f:
    case 0n:
      Empty.absurd(Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), none_some(Btc.Got<List<&2, Psbt.Entry>>, Btc.Got{m, r}, e))
    case 1n+g:
      unbind(List<&2, Nat>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), Btc.rvarbytes(bs), +k => +r => Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))), Btc.Got{m, r}, e,
        +k => +r1 => +ea => +eb => cn_map.k(g, bs, k, r1, m, r, cn_varbytes(bs, k, r1, o, ea), eb,
          +c => +es => +s => +oc => +ec => cn_map(g, c, es, s, oc, ec)))

def cn_maps.e(+bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r1: List<&2, Nat>, +ms: List<&2, List<&2, Psbt.Entry>>, +r2: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +c1: Laws.Both({bs == Btc.cat(Psbt.map(m), r1) : List<&2, Nat>}, Laws.Octets(r1)), +c2: Laws.Both({r1 == Btc.cat(Psbt.maps(ms), r2) : List<&2, Nat>}, Laws.Octets(r2)),
  +e: {Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e1, +o1) = c1
  (+e2, +o2) = c2
  %got_val(List<&2, List<&2, Psbt.Entry>>, Nil{}, Con{m, ms}, r2, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(_), r) : List<&2, Nat>}, Laws.Octets(r))
  %got_rest(List<&2, List<&2, Psbt.Entry>>, Nil{}, Con{m, ms}, r2, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(Con{m, ms}), _) : List<&2, Nat>}, Laws.Octets(_))
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Psbt.map(m), r1), e1) : Laws.Both({_ == Btc.cat(Psbt.maps(Con{m, ms}), r2) : List<&2, Nat>}, Laws.Octets(r2))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Psbt.maps(ms), r2), e2) : Laws.Both({Btc.cat(Psbt.map(m), _) == Btc.cat(Psbt.maps(Con{m, ms}), r2) : List<&2, Nat>}, Laws.Octets(r2))
  (ssoc(Psbt.map(m), Psbt.maps(ms), r2), o2)

def cn_maps.b(+j: Nat, +bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r1: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +c1: Laws.Both({bs == Btc.cat(Psbt.map(m), r1) : List<&2, Nat>}, Laws.Octets(r1)),
  +e: {Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(j, r1), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2)) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, ih: @c:List<&2, Nat> -> @ys:List<&2, List<&2, Psbt.Entry>> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmaps(j, c) == G(List<&2, List<&2, Psbt.Entry>>, ys, s) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>} -> Laws.Both({c == Btc.cat(Psbt.maps(ys), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e1, +o1) = c1
  unbind(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmaps(j, r1), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2), Btc.Got{xs, r}, e,
    +ms => +r2 => +ea => +eb => cn_maps.e(bs, m, r1, ms, r2, xs, r, (e1, o1), ih(r1, ms, r2, o1, ea), eb))

def cn_maps(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Psbt.rmaps(n, bs) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  match n:
    case 0n:
      %got_val(List<&2, List<&2, Psbt.Entry>>, Nil{}, Nil{}, bs, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(_), r) : List<&2, Nat>}, Laws.Octets(r))
      %got_rest(List<&2, List<&2, Psbt.Entry>>, Nil{}, Nil{}, bs, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(Nil{}), _) : List<&2, Nat>}, Laws.Octets(_))
      ({==}, o)
    case 1n+j:
      unbind(List<&2, Psbt.Entry>, List<&2, List<&2, Psbt.Entry>>, Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmap(Btc.len(bs), bs),
        +m => +r => Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(j, r), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2)), Btc.Got{xs, r}, e,
        +m => +r1 => +ea => +eb => cn_maps.b(j, bs, m, r1, xs, r, cn_map(Btc.len(bs), bs, m, r1, o, ea), eb,
          +c => +ys => +s => +oc => +ec => cn_maps(j, c, ys, s, oc, ec)))

def and_true(c: Bool, +d: Bool, +e: {Bool.and(c, d) == True{} : Bool}) -> Laws.Both({c == True{} : Bool}, {d == True{} : Bool}):
  match c:
    case True{}:
      ({==}, e)
    case False{}:
      Empty.absurd(Laws.Both({False{} == True{} : Bool}, {d == True{} : Bool}), no(e))

def same_eq(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {Psbt.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +t}:
      Empty.absurd({Nil{} == Con{y, t} : List<&2, Nat>}, no(e))
    case Con{+x, +s} Nil{}:
      Empty.absurd({Con{x, s} == Nil{} : List<&2, Nat>}, no(e))
    case Con{+x, +s} Con{+y, +t}:
      +ab = and_true(Nat.is_eq(x, y), Psbt.same(s, t), e)
      %MNat.eq_of_is_eq(x, y, both_l({Nat.is_eq(x, y) == True{} : Bool}, {Psbt.same(s, t) == True{} : Bool}, ab)) : {Con{x, s} == Con{_, t} : List<&2, Nat>}
      %same_eq(s, t, both_r({Nat.is_eq(x, y) == True{} : Bool}, {Psbt.same(s, t) == True{} : Bool}, ab)) : {Con{x, s} == Con{x, _} : List<&2, Nat>}
      {==}

def keep.k(c: Bool, +q: Psbt.Psbt, +p: Psbt.Psbt, +e: {Bool.pick(Maybe<&2, Psbt.Psbt>, c, Some{q}, None{}) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Some{q} == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd({Some{q} == Some{p} : Maybe<&2, Psbt.Psbt>}, none_some(Psbt.Psbt, p, e))

def keep_some(+m: Maybe<&2, Psbt.Psbt>, +p: Psbt.Psbt, +e: {Psbt.keep(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {m == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{p} : Maybe<&2, Psbt.Psbt>}, none_some(Psbt.Psbt, p, e))
    case Some{+q}:
      keep.k(Psbt.valid(q), q, p, e)

def c.outs(+m: Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +ins: List<&2, List<&2, Psbt.Entry>>, +r3: List<&2, Nat>, +no: Nat, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +eR2: {r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, +o3: Laws.Octets(r3),
  +em: {Psbt.rmaps(no, r3) == m : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, +e: {Psbt.final.outs(g, ins, m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+outs, Con{+b, +t}}}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+outs, Nil{}}}:
      +eR3 = both_l({r3 == Btc.cat(Psbt.maps(outs), Nil{}) : List<&2, Nat>}, Laws.Octets(Nil{}), cn_maps(no, r3, outs, Nil{}, o3, em))
      +P : Psbt.Psbt = Psbt.Psbt{g, ins, outs}
      %some_inj(Psbt.Psbt, P, P, p, e) : {Psbt.serialize(_) == bs : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, bs, Btc.cat(pre, r), eA) : {Psbt.serialize(P) == _ : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, pre, Psbt.magic(), eP) : {Psbt.serialize(P) == Btc.cat(_, r) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r, Btc.cat(Psbt.map(g), r2), eR) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), _) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r2, Btc.cat(Psbt.maps(ins), r3), eR2) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), _)) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r3, Btc.cat(Psbt.maps(outs), Nil{}), eR3) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), Btc.cat(Psbt.maps(ins), _))) : List<&2, Nat>}
      %MList.append_nil_sym(&2, Nat, Psbt.maps(outs)) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), Btc.cat(Psbt.maps(ins), _))) : List<&2, Nat>}
      {==}

def c.ins(+m: Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +ni: Nat, +no: Nat, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +o2: Laws.Octets(r2),
  +em: {Psbt.rmaps(ni, r2) == m : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, +e: {Psbt.final.ins(g, no, m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+ins, +r3}}:
      +cs = cn_maps(ni, r2, ins, r3, o2, em)
      c.outs(Psbt.rmaps(no, r3), bs, pre, r, g, r2, ins, r3, no, p, eA, eP, eR,
        both_l({r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, Laws.Octets(r3), cs), both_r({r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, Laws.Octets(r3), cs), {==}, e)

def c.shape(+s: Maybe<&2, Psbt.Shape>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +o2: Laws.Octets(r2), +e: {Psbt.body.shape(s, g, r2) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match s:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Psbt.Shape{+ni, +no}}:
      c.ins(Psbt.rmaps(ni, r2), bs, pre, r, g, r2, ni, no, p, eA, eP, eR, o2, {==}, e)

def c.body(+m: Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>}, +o: Laws.Octets(r),
  +em: {Psbt.rmap(Btc.len(r), r) == m : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, +e: {Psbt.body(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+g, +r2}}:
      +cm = cn_map(Btc.len(r), r, g, r2, o, em)
      c.shape(Psbt.shape(g), bs, pre, r, g, r2, p, eA, eP,
        both_l({r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, Laws.Octets(r2), cm), both_r({r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, Laws.Octets(r2), cm), e)

def c.magic(ok: Bool, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +o: Laws.Octets(r),
  +es: {Psbt.same(pre, Psbt.magic()) == ok : Bool}, +e: {Psbt.rawparse.magic(ok, r) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match ok:
    case False{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case True{}:
      c.body(Psbt.rmap(Btc.len(r), r), bs, pre, r, p, eA, same_eq(pre, Psbt.magic(), es), o, {==}, e)

def c.cb(+bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +cb: Laws.Both({bs == Btc.cat(pre, r) : List<&2, Nat>}, Laws.Both({Btc.len(pre) == 5n : Nat}, Laws.Octets(r))),
  +e: {Psbt.rawparse.magic(Psbt.same(pre, Psbt.magic()), r) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  (+eA, +rest) = cb
  (+el, +or) = rest
  c.magic(Psbt.same(pre, Psbt.magic()), bs, pre, r, p, eA, or, {==}, e)

def c.pre(+m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +bs: List<&2, Nat>, +p: Psbt.Psbt, +o: Laws.Octets(bs), +em: {Btc.rbytes(5n, bs) == m : Maybe<&2, Btc.Got<List<&2, Nat>>>}, +e: {Psbt.rawparse.pre(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+pre, +r}}:
      c.cb(bs, pre, r, p, cn_bytes(5n, bs, pre, r, o, em), e)

def Laws.psbt_canonical(bs, p, oct, h):
  c.pre(Btc.rbytes(5n, bs), bs, p, oct, {==}, keep_some(Psbt.rawparse(bs), p, h))

def not_true(c: Bool, +e: {Bool.not(c) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(e))

def or_false(c: Bool, +d: Bool, +e: {Bool.or(c, d) == False{} : Bool}) -> Laws.Both({c == False{} : Bool}, {d == False{} : Bool}):
  match c:
    case False{}:
      ({==}, e)
    case True{}:
      Empty.absurd(Laws.Both({True{} == False{} : Bool}, {d == False{} : Bool}), no2(e))

def same_refl(+a: List<&2, Nat>) -> {Psbt.same(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +s}:
      %MNat.is_eq_refl_sym(x) : {Bool.and(_, Psbt.same(s, s)) == True{} : Bool}
      same_refl(s)

def keep.v(c: Bool, +q: Psbt.Psbt, +p: Psbt.Psbt, +ec: {Psbt.valid(q) == c : Bool}, +e: {Bool.pick(Maybe<&2, Psbt.Psbt>, c, Some{q}, None{}) == Some{p} : Maybe<&2, Psbt.Psbt>}) ->
  {Psbt.valid(p) == True{} : Bool}:
  match c:
    case True{}:
      %some_inj(Psbt.Psbt, q, q, p, e) : {Psbt.valid(_) == True{} : Bool}
      ec
    case False{}:
      Empty.absurd({Psbt.valid(p) == True{} : Bool}, none_some(Psbt.Psbt, p, e))

def keep_valid(+m: Maybe<&2, Psbt.Psbt>, +p: Psbt.Psbt, +e: {Psbt.keep(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.valid(p) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({Psbt.valid(p) == True{} : Bool}, none_some(Psbt.Psbt, p, e))
    case Some{+q}:
      keep.v(Psbt.valid(q), q, p, {==}, e)

def fresh.neq(+k: List<&2, Nat>, +k2: List<&2, Nat>, +e: {Psbt.same(k2, k) == False{} : Bool}) -> {k == k2 : List<&2, Nat>} -> Empty:
  +eq => no(Equal.trans(Bool, False{}, Psbt.same(k2, k2), True{},
    Equal.trans(Bool, False{}, Psbt.same(k2, k), Psbt.same(k2, k2), Equal.sym(Bool, Psbt.same(k2, k), False{}, e),
      Equal.cong(List<&2, Nat>, Bool, z => Psbt.same(k2, z), k, k2, eq)),
    same_refl(k2)))

def has_fresh(+k: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +e: {Psbt.has(m, k) == False{} : Bool}) -> Laws.Fresh(k, m):
  match m:
    case Nil{}:
      Unit{}
    case Con{Psbt.Entry{+k2, +v}, +t}:
      +of = or_false(Psbt.same(k2, k), Psbt.has(t, k), e)
      (fresh.neq(k, k2, both_l({Psbt.same(k2, k) == False{} : Bool}, {Psbt.has(t, k) == False{} : Bool}, of)),
        has_fresh(k, t, both_r({Psbt.same(k2, k) == False{} : Bool}, {Psbt.has(t, k) == False{} : Bool}, of)))

def ok_distinct(+w: Nat, +m: List<&2, Psbt.Entry>, +e: {Psbt.map.ok(w, m) == True{} : Bool}) -> Laws.Distinct(m):
  match m:
    case Nil{}:
      Unit{}
    case Con{Psbt.Entry{Nil{}, +v}, +t}:
      Empty.absurd(Laws.Distinct(Con{Psbt.Entry{Nil{}, v}, t}), no(e))
    case Con{Psbt.Entry{Con{+ty, +kd}, +v}, +t}:
      +a = and_true(Bool.not(Psbt.has(t, Con{ty, kd})), Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)), e)
      +b = and_true(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t),
        both_r({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)) == True{} : Bool}, a))
      (has_fresh(Con{ty, kd}, t, not_true(Psbt.has(t, Con{ty, kd}),
          both_l({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)) == True{} : Bool}, a))),
        ok_distinct(w, t, both_r({Psbt.typed.ok(w, ty, kd, v) == True{} : Bool}, {Psbt.map.ok(w, t) == True{} : Bool}, b)))

def oks_distinct(+w: Nat, +ms: List<&2, List<&2, Psbt.Entry>>, +e: {Psbt.maps.ok(w, ms) == True{} : Bool}) -> Laws.AllDistinct(ms):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+m, +t}:
      +a = and_true(Psbt.map.ok(w, m), Psbt.maps.ok(w, t), e)
      (ok_distinct(w, m, both_l({Psbt.map.ok(w, m) == True{} : Bool}, {Psbt.maps.ok(w, t) == True{} : Bool}, a)),
        oks_distinct(w, t, both_r({Psbt.map.ok(w, m) == True{} : Bool}, {Psbt.maps.ok(w, t) == True{} : Bool}, a)))

def valid_parts(+g: List<&2, Psbt.Entry>, +ins: List<&2, List<&2, Psbt.Entry>>, +outs: List<&2, List<&2, Psbt.Entry>>, +e: {Psbt.valid(Psbt.Psbt{g, ins, outs}) == True{} : Bool}) ->
  Laws.Both({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool})):
  +a = and_true(Psbt.has(g, [0n]), Bool.and(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs))), e)
  +r1 = both_r({Psbt.has(g, [0n]) == True{} : Bool}, {Bool.and(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs))) == True{} : Bool}, a)
  +b = and_true(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)), r1)
  +r2 = both_r({Psbt.map.ok(0n, g) == True{} : Bool}, {Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)) == True{} : Bool}, b)
  (both_l({Psbt.map.ok(0n, g) == True{} : Bool}, {Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)) == True{} : Bool}, b),
    and_true(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs), r2))

def distinct.parts(+g: List<&2, Psbt.Entry>, +ins: List<&2, List<&2, Psbt.Entry>>, +outs: List<&2, List<&2, Psbt.Entry>>, +v: Laws.Both({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool}))) -> Laws.PsbtDistinct(Psbt.Psbt{g, ins, outs}):
  (+eg, +rest) = v
  (+ei, +eo) = rest
  (ok_distinct(0n, g, eg), oks_distinct(1n, ins, ei), oks_distinct(2n, outs, eo))

def distinct.top(+p: Psbt.Psbt, +e: {Psbt.valid(p) == True{} : Bool}) -> Laws.PsbtDistinct(p):
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      distinct.parts(g, ins, outs, valid_parts(g, ins, outs, e))

def Laws.psbt_distinct(bs, p, h):
  distinct.top(p, keep_valid(Psbt.rawparse(bs), p, h))

def no_scripts_bare(+xs: List<&2, Btc.TxIn>, +e: {Psbt.no_scripts(xs) == True{} : Bool}) -> Laws.Bare(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Btc.TxIn{+o, Nil{}, +q, Nil{}}, +t}:
      ({==}, {==}, no_scripts_bare(t, e))
    case Con{Btc.TxIn{+o, Nil{}, +q, Con{+w, +ws}}, +t}:
      Empty.absurd(Laws.Bare(Con{Btc.TxIn{o, Nil{}, q, Con{w, ws}}, t}), no(e))
    case Con{Btc.TxIn{+o, Con{+a, +as}, +q, +w}, +t}:
      Empty.absurd(Laws.Bare(Con{Btc.TxIn{o, Con{a, as}, q, w}, t}), no(e))

def map_tail_ok(+ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>, +t: List<&2, Psbt.Entry>, +e: {Psbt.map.ok(0n, Con{Psbt.Entry{Con{ty, kd}, v}, t}) == True{} : Bool}) ->
  Laws.Both({Psbt.typed.ok(0n, ty, kd, v) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}):
  +a = and_true(Bool.not(Psbt.has(t, Con{ty, kd})), Bool.and(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t)), e)
  and_true(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t),
    both_r({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t)) == True{} : Bool}, a))

# The global entry with key 0x00 holds an unsigned transaction that passed the checks.
def get_ok(+g: List<&2, Psbt.Entry>, +v: List<&2, Nat>, +ok: {Psbt.map.ok(0n, g) == True{} : Bool}, +e: {Psbt.get(g, [0n]) == Some{v} : Maybe<&2, List<&2, Nat>>}) -> {Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}:
  match g:
    case Nil{}:
      Empty.absurd({Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}, none_some(List<&2, Nat>, v, e))
    case Con{Psbt.Entry{Nil{}, +v2}, +t}:
      Empty.absurd({Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}, no(ok))
    case Con{Psbt.Entry{Con{0n, Nil{}}, +v2}, +t}:
      %some_inj(List<&2, Nat>, v2, v2, v, e) : {Psbt.unsigned.ok(Psbt.unsigned(_)) == True{} : Bool}
      both_l({Psbt.typed.ok(0n, 0n, Nil{}, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(0n, Nil{}, v2, t, ok))
    case Con{Psbt.Entry{Con{0n, Con{+y, +kt}}, +v2}, +t}:
      get_ok(t, v, both_r({Psbt.typed.ok(0n, 0n, Con{y, kt}, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(0n, Con{y, kt}, v2, t, ok)), e)
    case Con{Psbt.Entry{Con{1n+z, +kd}, +v2}, +t}:
      get_ok(t, v, both_r({Psbt.typed.ok(0n, 1n+z, kd, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(1n+z, kd, v2, t, ok)), e)

def unsigned.tx_bare(+tx: Btc.Tx, +h: {Psbt.unsigned.ok(Some{tx}) == True{} : Bool}) -> Laws.Bare(Btc.inputs(tx)):
  match tx:
    case Btc.Tx{+ver, +xs, +ys, +lt}:
      no_scripts_bare(xs, h)

def unsigned.fin(+m: Maybe<&2, Btc.Tx>, +tx: Btc.Tx, +h1: {Psbt.unsigned.ok(m) == True{} : Bool}, +h2: {m == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  +h3 = Equal.trans(Bool, Psbt.unsigned.ok(Some{tx}), Psbt.unsigned.ok(m), True{},
    Equal.cong(Maybe<&2, Btc.Tx>, Bool, z => Psbt.unsigned.ok(z), Some{tx}, m, Equal.sym(Maybe<&2, Btc.Tx>, m, Some{tx}, h2)), h1)
  unsigned.tx_bare(tx, h3)

def unsigned.m(+m: Maybe<&2, List<&2, Nat>>, +g: List<&2, Psbt.Entry>, +tx: Btc.Tx, +okg: {Psbt.map.ok(0n, g) == True{} : Bool}, +em: {Psbt.get(g, [0n]) == m : Maybe<&2, List<&2, Nat>>},
  +e: {Psbt.tx.of(m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  match m:
    case None{}:
      Empty.absurd(Laws.Bare(Btc.inputs(tx)), none_some(Btc.Tx, tx, e))
    case Some{+v}:
      unsigned.fin(Psbt.unsigned(v), tx, get_ok(g, v, okg, em), e)

def unsigned.top(+p: Psbt.Psbt, +tx: Btc.Tx, +ev: {Psbt.valid(p) == True{} : Bool}, +e: {Psbt.tx(p) == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      unsigned.m(Psbt.get(g, [0n]), g, tx,
        both_l({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool}), valid_parts(g, ins, outs, ev)),
        {==}, e)

def Laws.psbt_unsigned(bs, p, tx, h, e):
  unsigned.top(p, tx, keep_valid(Psbt.rawparse(bs), p, h), e)
