# Generated from int/halves-text-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ../int.bend as Own
import ../word-model.bend as M
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ./halves-div-proof.bend as D
import ./halves-ops-proof.bend as O
import ../radixw-proof.bend as Radix
import ../../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The model takes its digits from the local int.bend, and New can be the published one.
def digit_if(b: Bool, d: U32) -> {New.Radix.digit.if(b, d) == Own.Radix.digit.if(b, d) : Char}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def digit(+d: U32) -> {New.Radix.digit(d) == Own.Radix.digit(d) : Char}:
  digit_if(U32.is_lt(d, 10), d)

def value_lower(b: Bool, c: U32) -> {New.Radix.value.lower(b, c) == Own.Radix.value.lower(b, c) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def value_upper(b: Bool, +c: U32) -> {New.Radix.value.upper(b, c) == Own.Radix.value.upper(b, c) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      value_lower(New.Radix.in(c, 97, 122), c)

def value_if(b: Bool, +c: U32) -> {New.Radix.value.if(b, c) == Own.Radix.value.if(b, c) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      value_upper(New.Radix.in(c, 65, 90), c)

def value(+c: U32) -> {New.Radix.value(c) == Own.Radix.value(c) : U32}:
  value_if(New.Radix.in(c, 48, 57), c)

def sign_if(neg: Bool, pos: Bool, c: Char, t: String) -> {New.Radix.sign.if(neg, pos, c, t) == Own.Radix.sign.if(neg, pos, c, t) : Bool & String}:
  match neg pos:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def sign(s: String) -> {New.Radix.sign(s) == Own.Radix.sign(s) : Bool & String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, t}:
      sign_if(U32.is_eq(x, 45), U32.is_eq(x, 43), Chr{x}, t)

# Text in radix r: both sides print and parse the same digits.
def small_value(+r: U32) -> {Word.to_nat(64n, H.word(New.W64{0, r})) == U32.to_nat(r) : Nat}:
  %Shift.ref_to_nat(New.W64{0, r}) : {_ == U32.to_nat(r) : Nat}
  N.add_zero(U32.to_nat(r))

def ref_small(+r: U32) -> {H.word(New.W64{0, r}) == M.Int.bits(64n, U32.to_nat(r)) : Word(64n)}:
  L.word_to_nat_inj(64n, H.word(New.W64{0, r}), M.Int.bits(64n, U32.to_nat(r)),
    Equal.trans(Nat, Word.to_nat(64n, H.word(New.W64{0, r})), U32.to_nat(r), Word.to_nat(64n, M.Int.bits(64n, U32.to_nat(r))), small_value(r),
      Equal.sym(Nat, Word.to_nat(64n, M.Int.bits(64n, U32.to_nat(r))), U32.to_nat(r),
        Radix.bits_small(64n, U32.to_nat(r), Radix.lift_f(63n, 32n, U32.to_nat(r), L.u32_to_nat_lt(r), {==})))))

def show_go(f: Nat, +b: New.W64, +acc: String, z: Bool, qr: New.W64 & New.W64) ->
  {New.W64.show.go(f, b, acc, z, qr) == M.Int.show.go(f, 64n, H.word(b), acc, z, D.pair(qr)) : String}:
  match f z:
    case 0n _:
      {==}
    case 1n+g True{}:
      {==}
    case 1n+ +g False{}:
      (+q, +r) = qr
      +acc2 = {SCon{New.Radix.digit(U32.from_nat(New.W64.to_nat(r))), acc} : String}
      +l = New.W64.show.go(g, b, acc2, New.W64.is_zero(q), New.W64.udivmod(64n, q, b))
      %Shift.ref_to_nat(r) : {l == M.Int.show.go(g, 64n, H.word(b), SCon{Own.Radix.digit(U32.from_nat(_)), acc},
        M.Int.is_zero(64n, H.word(q)), M.Int.udivmod.go(64n, H.word(q), 64n, H.word(b))) : String}
      %digit(U32.from_nat(New.W64.to_nat(r))) : {l == M.Int.show.go(g, 64n, H.word(b), SCon{_, acc}, M.Int.is_zero(64n, H.word(q)), M.Int.udivmod.go(64n, H.word(q), 64n, H.word(b))) : String}
      %O.ref_is_zero(q) : {l == M.Int.show.go(g, 64n, H.word(b), acc2, _, M.Int.udivmod.go(64n, H.word(q), 64n, H.word(b))) : String}
      %D.ref_udivmod(q, b) : {l == M.Int.show.go(g, 64n, H.word(b), acc2, New.W64.is_zero(q), _) : String}
      show_go(g, b, acc2, New.W64.is_zero(q), New.W64.udivmod(64n, q, b))

def show_u(+b: New.W64, +w: New.W64) -> {New.W64.show.u(b, w) == M.Int.show.u(64n, H.word(b), H.word(w)) : String}:
  %D.ref_udivmod(w, b) : {New.W64.show.u(b, w) == M.Int.show.go(64n, 64n, H.word(b), SNil{}, False{}, _) : String}
  show_go(64n, b, SNil{}, False{}, New.W64.udivmod(64n, w, b))

def show_if(neg: Bool, +b: New.W64, +w: New.W64) -> {New.W64.show.if(neg, b, w) == M.Int.show.if(neg, 64n, H.word(b), H.word(w)) : String}:
  match neg:
    case True{}:
      %H.ref_neg(w) : {New.W64.show.if(True{}, b, w) == SCon{Chr{45}, M.Int.show.u(64n, H.word(b), _)} : String}
      Equal.cong(String, String, s => SCon{Chr{45}, s}, New.W64.show.u(b, New.W64.neg(w)), M.Int.show.u(64n, H.word(b), H.word(New.W64.neg(w))),
        show_u(b, New.W64.neg(w)))
    case False{}:
      show_u(b, w)

def ref_show(s: Bool, +r: U32, +w: New.W64) -> {New.W64.show(s, r, w) == M.Int.show(64n, s, r, H.word(w)) : String}:
  match s:
    case True{}:
      %ref_small(New.Radix.clamp(r)) : {New.W64.show(True{}, r, w) == M.Int.show.if(M.Int.msb(64n, H.word(w)), 64n, _, H.word(w)) : String}
      %Shift.ref_msb(w) : {New.W64.show(True{}, r, w) == M.Int.show.if(_, 64n, H.word(New.W64{0, New.Radix.clamp(r)}), H.word(w)) : String}
      show_if(New.W64.msb(w), New.W64{0, New.Radix.clamp(r)}, w)
    case False{}:
      %ref_small(New.Radix.clamp(r)) : {New.W64.show(False{}, r, w) == M.Int.show.u(64n, _, H.word(w)) : String}
      show_u(New.W64{0, New.Radix.clamp(r)}, w)

# Parsing
# -------

def read_add(+d: New.W64, o: Bool & New.W64) -> {O.bits_maybe(New.W64.read.add(d, o)) == M.Int.read.add(64n, H.word(d), O.bits(o)) : Maybe<&2, Word(64n)>}:
  (ov, +m) = o
  match ov:
    case True{}:
      {==}
    case False{}:
      O.ref_checked_add(False{}, m, d)

def read_dig(ok: Bool, +b: New.W64, +acc: New.W64, +d: U32) ->
  {O.bits_maybe(New.W64.read.dig(ok, b, acc, d)) == M.Int.read.dig(ok, 64n, H.word(b), H.word(acc), d) : Maybe<&2, Word(64n)>}:
  match ok:
    case True{}:
      +l = O.bits_maybe(New.W64.read.add(New.W64{0, d}, New.W64.mul_ov(False{}, acc, b)))
      %ref_small(d) : {l == M.Int.read.add(64n, _, M.Int.mul_ov(64n, False{}, H.word(acc), H.word(b))) : Maybe<&2, Word(64n)>}
      %O.ref_mul_ov(False{}, acc, b) : {l == M.Int.read.add(64n, H.word(New.W64{0, d}), _) : Maybe<&2, Word(64n)>}
      read_add(New.W64{0, d}, New.W64.mul_ov(False{}, acc, b))
    case False{}:
      {==}

def read_step(+b: New.W64, +r: U32, st: Maybe<&2, New.W64>, +x: U32) ->
  {O.bits_maybe(New.W64.read.step(b, r, st, x)) == M.Int.read.step(64n, H.word(b), r, O.bits_maybe(st), x) : Maybe<&2, Word(64n)>}:
  match st:
    case None{}:
      {==}
    case Some{+acc}:
      %value(x) : {O.bits_maybe(New.W64.read.step(b, r, Some{acc}, x)) == M.Int.read.dig(U32.is_lt(_, r), 64n, H.word(b), H.word(acc), _) : Maybe<&2, Word(64n)>}
      read_dig(U32.is_lt(New.Radix.value(x), r), b, acc, New.Radix.value(x))

def read_go(s: String, +b: New.W64, +r: U32, +st: Maybe<&2, New.W64>) ->
  {O.bits_maybe(New.W64.read.go(s, b, r, st)) == M.Int.read.go(s, 64n, H.word(b), r, O.bits_maybe(st)) : Maybe<&2, Word(64n)>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      %read_step(b, r, st, x) : {O.bits_maybe(New.W64.read.go(t, b, r, New.W64.read.step(b, r, st, x))) == M.Int.read.go(t, 64n, H.word(b), r, _) : Maybe<&2, Word(64n)>}
      read_go(t, b, r, New.W64.read.step(b, r, st, x))

def read_u(+b: New.W64, +r: U32, s: String) -> {O.bits_maybe(New.W64.read.u(b, r, s)) == M.Int.read.u(64n, H.word(b), r, s) : Maybe<&2, Word(64n)>}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      read_go(SCon{h, t}, b, r, Some{New.W64{0, 0}})

def read_fit(bad: Bool, +w: New.W64) -> {O.bits_maybe(New.W64.read.fit(bad, w)) == M.Int.read.fit(bad, 64n, H.word(w)) : Maybe<&2, Word(64n)>}:
  match bad:
    case True{}:
      {==}
    case False{}:
      {==}

def read_pos(m: Maybe<&2, New.W64>) -> {O.bits_maybe(New.W64.read.pos(m)) == M.Int.read.pos(64n, O.bits_maybe(m)) : Maybe<&2, Word(64n)>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      %Shift.ref_msb(w) : {O.bits_maybe(New.W64.read.pos(Some{w})) == M.Int.read.fit(_, 64n, H.word(w)) : Maybe<&2, Word(64n)>}
      read_fit(New.W64.msb(w), w)

def read_neg(m: Maybe<&2, New.W64>) -> {O.bits_maybe(New.W64.read.neg(m)) == M.Int.read.neg(64n, O.bits_maybe(m)) : Maybe<&2, Word(64n)>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      +h = New.W64.min(True{})
      %H.ref_ucmp(w, h) : {O.bits_maybe(New.W64.read.neg(Some{w})) == M.Int.read.fit(Cmp.is_gt(_), 64n, M.Int.neg(64n, H.word(w))) : Maybe<&2, Word(64n)>}
      %H.ref_neg(w) : {O.bits_maybe(New.W64.read.neg(Some{w})) == M.Int.read.fit(Cmp.is_gt(New.W64.ucmp(w, h)), 64n, _) : Maybe<&2, Word(64n)>}
      read_fit(Cmp.is_gt(New.W64.ucmp(w, h)), New.W64.neg(w))

def read_sign(s: Bool, neg: Bool, +b: New.W64, +r: U32, +t: String) ->
  {O.bits_maybe(New.W64.read.sign(s, neg, b, r, t)) == M.Int.read.sign(s, neg, 64n, H.word(b), r, t) : Maybe<&2, Word(64n)>}:
  match s neg:
    case True{} True{}:
      %read_u(b, r, t) : {O.bits_maybe(New.W64.read.neg(New.W64.read.u(b, r, t))) == M.Int.read.neg(64n, _) : Maybe<&2, Word(64n)>}
      read_neg(New.W64.read.u(b, r, t))
    case True{} False{}:
      %read_u(b, r, t) : {O.bits_maybe(New.W64.read.pos(New.W64.read.u(b, r, t))) == M.Int.read.pos(64n, _) : Maybe<&2, Word(64n)>}
      read_pos(New.W64.read.u(b, r, t))
    case False{} True{}:
      {==}
    case False{} False{}:
      read_u(b, r, t)

def read_split(+s: Bool, +r: U32, p: Bool & String) -> {O.bits_maybe(New.W64.read.split(s, r, p)) == M.Int.read.split(s, 64n, r, p) : Maybe<&2, Word(64n)>}:
  (+neg, +t) = p
  %ref_small(r) : {O.bits_maybe(New.W64.read.sign(s, neg, New.W64{0, r}, r, t)) == M.Int.read.sign(s, neg, 64n, _, r, t) : Maybe<&2, Word(64n)>}
  read_sign(s, neg, New.W64{0, r}, r, t)

def read_if(ok: Bool, +s: Bool, +r: U32, +t: String) -> {O.bits_maybe(New.W64.read.if(ok, s, r, t)) == M.Int.read.if(ok, 64n, s, r, t) : Maybe<&2, Word(64n)>}:
  match ok:
    case True{}:
      %sign(t) : {O.bits_maybe(New.W64.read.if(True{}, s, r, t)) == M.Int.read.split(s, 64n, r, _) : Maybe<&2, Word(64n)>}
      read_split(s, r, New.Radix.sign(t))
    case False{}:
      {==}

def ref_read(+s: Bool, +r: U32, +t: String) -> {O.bits_maybe(New.W64.read(s, r, t)) == M.Int.read(64n, s, r, t) : Maybe<&2, Word(64n)>}:
  read_if(New.Radix.ok(r), s, r, t)
