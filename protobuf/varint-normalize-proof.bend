import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bits/field-proof.bend as F
import ./protobuf.bend as P
import ./tag-proof.bend as Tag
import ./varint-split-proof.bend as Split
import ./varint-width-proof.bend as Width
import ./varint-lane-proof.bend as Lane
import ./varint-acc-proof.bend as A
import ./varint-octet-proof.bend as Octet
import ./varint-join-proof.bend as J
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ./varint-wire-write-proof.bend as W
import ./varint-wire-read-proof.bend as Read
import ./varint-roundtrip-proof.bend as Varint
import ./field-wire-proof.bend as Field
import ../bytes/lane-proof.bend as BytesLane
import ./byte-append-proof.bend as Byte

def shr_left(+w: U32) -> {U32.shrn(U32.shln(w, 7n), 7n) == U32.and(w, 33554431) : U32}:
  +x = U32.shrn(U32.shln(w, 7n), 7n)
  +bits = F.word(w)
  Tag.word_eq(x, U32.and(w, 33554431),
    (%Equal.sym(Word(32n), F.word(x), F.wshr(7n, 32n, F.wshl(7n, 32n, bits)), F.word_shr_shl(7n, 7n, w)) : {_ == F.word(U32.and(w, 33554431)) : Word(32n)};
     %Equal.sym(Word(32n), F.wshr(7n, 32n, F.wshl(7n, 32n, bits)), F.low(32n, 25n, bits), F.shr_shl(32n, 7n, 25n, bits, {==})) : {_ == F.word(U32.and(w, 33554431)) : Word(32n)};
     Equal.cong(U32, Word(32n), F.word, U32{F.low(32n, 25n, bits)}, U32.and(w, 33554431),
       Equal.sym(U32, U32.and(w, 33554431), U32{F.low(32n, 25n, bits)}, F.and_mask_word(w, 25)))))

def masked25(+w: U32, fit: Width.Fits(25n, w)) -> {U32.and(w, 33554431) == w : U32}:
  %Equal.sym(U32, U32.and(w, 33554431), U32{F.low(32n, 25n, F.word(w))}, F.and_mask_word(w, 25)) : {_ == w : U32}
  Tag.word_eq(U32{F.low(32n, 25n, F.word(w))}, w, fit)

def high(+h: U32, +l: U32, fit: Width.Fits(25n, h)) ->
    {U32.shrn(U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), 7n) == h : U32}:
  +x = U32.shln(h, 7n)
  +y = U32.shrn(l, 25n)
  %Equal.sym(U32, U32.shrn(U32.or(x, y), 7n), U32.or(U32.shrn(x, 7n), U32.shrn(y, 7n)), F.shrn_or(7n, x, y)) : {_ == h : U32}
  %Equal.sym(U32, U32.shrn(y, 7n), 0, F.shrn_shrn_zero(25n, 7n, l, {==})) : {U32.or(U32.shrn(x, 7n), _) == h : U32}
  %Equal.sym(U32, U32.or(U32.shrn(x, 7n), 0), U32.shrn(x, 7n), Tag.or_zero(U32.shrn(x, 7n))) : {_ == h : U32}
  Equal.trans(U32, U32.shrn(x, 7n), U32.and(h, 33554431), h, shr_left(h), masked25(h, fit))

def low_shift(+l: U32, +b: U32) ->
    {U32.shrn(U32.or(U32.shln(l, 7n), J.mask(b)), 7n) == U32.and(l, 33554431) : U32}:
  +x = U32.shln(l, 7n)
  +y = J.mask(b)
  %Equal.sym(U32, U32.shrn(U32.or(x, y), 7n), U32.or(U32.shrn(x, 7n), U32.shrn(y, 7n)), F.shrn_or(7n, x, y)) : {_ == U32.and(l, 33554431) : U32}
  %Equal.sym(U32, U32.shrn(y, 7n), 0, F.prefix_shr_zero(y, 7, F.prefix_clean(y, 7, Tag.low_fit(y, 7, Octet.normal(b))))) :
    {U32.or(U32.shrn(x, 7n), _) == U32.and(l, 33554431) : U32}
  Equal.trans(U32, U32.or(U32.shrn(x, 7n), 0), U32.shrn(x, 7n), U32.and(l, 33554431), Tag.or_zero(U32.shrn(x, 7n)), shr_left(l))

def carry(+h: U32, +l: U32) ->
    {U32.shln(U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), 25n) == U32.shln(U32.shrn(l, 25n), 25n) : U32}:
  +x = U32.shln(h, 7n)
  +y = U32.shrn(l, 25n)
  +z = U32.shln(y, 25n)
  +zero = Tag.word_eq(U32.shln(x, 25n), 0,
    (%Equal.sym(Word(32n), F.word(U32.shln(x, 25n)), F.wshl(25n, 32n, F.wshl(7n, 32n, F.word(h))), F.word_shl_shl(7n, 25n, h)) : {_ == Word.zero(32n) : Word(32n)};
     %Equal.sym(Word(32n), F.wshl(25n, 32n, F.wshl(7n, 32n, F.word(h))), F.wshl(32n, 32n, F.word(h)), Split.shl_add(25n, 7n, 32n, F.word(h))) : {_ == Word.zero(32n) : Word(32n)};
     %F.low_all(32n, F.wshl(32n, 32n, F.word(h))) : {_ == Word.zero(32n) : Word(32n)};
     F.low_shift_zero(32n, 32n, F.word(h))))
  %Equal.sym(U32, U32.shln(U32.or(x, y), 25n), U32.or(U32.shln(x, 25n), z), F.shln_or(25n, x, y)) : {_ == z : U32}
  %Equal.sym(U32, U32.shln(x, 25n), 0, zero) : {U32.or(_, z) == z : U32}
  Lane.zero_left(z)

def low(+h: U32, +l: U32, +b: U32) ->
    {U32.or(U32.shrn(U32.or(U32.shln(l, 7n), J.mask(b)), 7n), U32.shln(U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), 25n)) == l : U32}:
  +x = U32.shrn(U32.or(U32.shln(l, 7n), J.mask(b)), 7n)
  +y = U32.shln(U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), 25n)
  +top = U32.shln(U32.shrn(l, 25n), 25n)
  %Equal.sym(U32, x, U32.and(l, 33554431), low_shift(l, b)) : {U32.or(_, y) == l : U32}
  %Equal.sym(U32, y, top, carry(h, l)) : {U32.or(U32.and(l, 33554431), _) == l : U32}
  %F.high_field(25, l, {==}) : {U32.or(_, top) == l : U32}
  F.u32_recombine_left(7n, 25n, l, {==})

def shift_join(+h: U32, +l: U32, +b: U32, fit: Width.Fits(25n, h)) ->
    {P.Word64.shr7(Split.join(P.Word64{h, l}, J.mask(b))) == P.Word64{h, l} : P.Word64}:
  +x = U32.or(U32.shln(h, 7n), U32.shrn(l, 25n))
  +y = U32.or(U32.shrn(U32.or(U32.shln(l, 7n), J.mask(b)), 7n), U32.shln(x, 25n))
  A.pair_eq(U32.shrn(x, 7n), h, y, l, high(h, l, fit), low(h, l, b))

def left_fit(+s: Nat, +k: Nat, +w: U32, fit: Width.Fits(k, w)) -> Width.Fits(Nat.add(s, k), U32.shln(w, s)):
  %Equal.sym(Word(32n), F.word(U32.shln(w, s)), F.wshl(s, 32n, F.word(w)), F.word_shln(s, w)) : {F.low(32n, Nat.add(s, k), _) == _ : Word(32n)}
  %fit : {F.low(32n, Nat.add(s, k), F.wshl(s, 32n, _)) == F.wshl(s, 32n, _) : Word(32n)}
  F.shifted_low_prefix(32n, s, k, F.word(w))

def right_fit(+s: Nat, +k: Nat, +w: U32, fit: Width.Fits(k, w)) -> Width.Fits(Nat.sub(k, s), U32.shrn(w, s)):
  %Equal.sym(Word(32n), F.word(U32.shrn(w, s)), F.wshr(s, 32n, F.word(w)), F.word_shrn(s, w)) : {F.low(32n, Nat.sub(k, s), _) == _ : Word(32n)}
  %fit : {F.low(32n, Nat.sub(k, s), F.wshr(s, 32n, _)) == F.wshr(s, 32n, _) : Word(32n)}
  F.spilled_low_prefix(32n, k, s, F.word(w))

def bits(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 7n+bits(p)

def high_bits(n: Nat) -> Nat:
  match n:
    case 5n+p: 3n+bits(p)
    case _: 0n

def Fits(+n: Nat, +w: P.Word64) -> Type:
  Width.Fits(high_bits(n), Width.hi(w)) & Width.Fits(bits(n), Width.lo(w))

def high_no_carry(+k: Nat, +h: U32, +l: U32, hz: Width.Fits(0n, h), low: Width.Fits(k, l)) ->
    Width.Fits(Nat.sub(k, 25n), U32.or(U32.shln(h, 7n), U32.shrn(l, 25n))):
  %Tag.word_eq(0, h, hz) : Width.Fits(Nat.sub(k, 25n), U32.or(U32.shln(_, 7n), U32.shrn(l, 25n)))
  %Equal.sym(U32, U32.or(0, U32.shrn(l, 25n)), U32.shrn(l, 25n), Lane.zero_left(U32.shrn(l, 25n))) : Width.Fits(Nat.sub(k, 25n), _)
  right_fit(25n, k, l, low)

def high_fits(n: Nat, +h: U32, +l: U32, hf: Width.Fits(high_bits(n), h), lf: Width.Fits(bits(n), l)) ->
    Width.Fits(high_bits(1n+n), U32.or(U32.shln(h, 7n), U32.shrn(l, 25n))):
  match n:
    case 0n: high_no_carry(0n, h, l, hf, lf)
    case 1n: high_no_carry(7n, h, l, hf, lf)
    case 2n: high_no_carry(14n, h, l, hf, lf)
    case 3n: high_no_carry(21n, h, l, hf, lf)
    case 4n: high_no_carry(28n, h, l, hf, lf)
    case 5n+ +p:
      +width : Nat = 7n+high_bits(5n+p)
      +out = U32.shrn(l, 25n)
      Width.joined(width, U32.shln(h, 7n), out, left_fit(7n, high_bits(5n+p), h, hf),
        Width.grow(7n, width, out, N.le_add_right(7n, high_bits(5n+p)), right_fit(25n, 32n, l, F.low_all(32n, F.word(l)))))

def joined_fit(+n: Nat, w: P.Word64, +b: U32, fit: Fits(n, w)) -> Fits(1n+n, Split.join(w, J.mask(b))):
  P.Word64{+h, +l} = w
  (hf, +lf) = fit
  +k = bits(n)
  +c = J.mask(b)
  (high_fits(n, h, l, hf, lf), Width.joined(7n+k, U32.shln(l, 7n), c, left_fit(7n, k, l, lf),
    Width.grow(7n, 7n+k, c, N.le_add_right(7n, k), Tag.low_fit(c, 7, Octet.normal(b)))))

def joins_fit(s: String) -> Fits(String.length(s), J.join(s)):
  match s:
    case SNil{}: ({==}, {==})
    case SCon{Chr{+b}, +tail}:
      joined_fit(String.length(tail), J.join(tail), b, joins_fit(tail))

def hi_bound(n: Nat, h: N.le(n, 8n)) -> N.le(high_bits(n), 25n):
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+p: Empty.absurd(N.le(high_bits(9n+p), 25n), BoolProof.false_ne_true()(h))

def hi_fit(+n: Nat, +w: P.Word64, b: N.le(n, 8n), h: Fits(n, w)) -> Width.Fits(25n, Width.hi(w)):
  (hi, low) = h
  Width.grow(high_bits(n), 25n, Width.hi(w), hi_bound(n, b), hi)

def shifted(+b: U32, w: P.Word64, fit: Width.Fits(25n, Width.hi(w))) ->
    {P.Word64.shr7(Split.join(w, J.mask(b))) == w : P.Word64}:
  P.Word64{h, l} = w
  shift_join(h, l, b, fit)

def done_one(w: P.Word64, fit: Fits(1n, w)) -> {P.write_varint.done(w) == True{} : Bool}:
  P.Word64{h, +l} = w
  (hz, small) = fit
  Width.done_on_last(l, h, 7n, hz, Width.lt_pow(7n, l, small), {==})

def single_octet(+b: U32, +fuel: Nat, stop: Bool, e: {P.write_varint.done(J.join(SCon{Chr{b}, SNil{}})) == stop : Bool}) ->
    N.le(String.length(W.octets(1n+fuel, stop, J.join(SCon{Chr{b}, SNil{}}))), 1n):
  match stop:
    case True{}: {==}
    case False{}:
      +s : String = SCon{Chr{b}, SNil{}}
      +w = J.join(s)
      Empty.absurd(N.le(String.length(W.octets(1n+fuel, False{}, w)), 1n),
        BoolProof.false_ne_true()(Equal.trans(Bool, False{}, P.write_varint.done(w), True{}, Equal.sym(Bool, P.write_varint.done(w), False{}, e), done_one(w, joins_fit(s)))))

def advance_size(stop: Bool, +p: Nat, +b: U32, +tail: String, h: N.le(String.length(tail), 8n),
    later: N.le(String.length(W.octets(p, P.write_varint.done(J.join(tail)), J.join(tail))), String.length(tail))) ->
    N.le(String.length(W.octets(1n+p, stop, J.join(SCon{Chr{b}, tail}))), 1n+String.length(tail)):
  match stop:
    case True{}: N.succ_le_succ(0n, String.length(tail), N.zero_le(String.length(tail)))
    case False{}:
      +w = J.join(tail)
      +step = P.Word64.shr7(Split.join(w, J.mask(b)))
      %Equal.sym(P.Word64, step, w, shifted(b, w, hi_fit(String.length(tail), w, h, joins_fit(tail)))) :
        N.le(1n+String.length(W.octets(p, P.write_varint.done(_), _)), 1n+String.length(tail))
      N.succ_le_succ(String.length(W.octets(p, P.write_varint.done(w), w)), String.length(tail), later)

def short(s: String, +fuel: Nat, +h: N.le(String.length(s), 9n), nonempty: N.lt(0n, String.length(s))) ->
    N.le(String.length(W.octets(fuel, P.write_varint.done(J.join(s)), J.join(s))), String.length(s)):
  match s fuel:
    case _ 0n: N.zero_le(String.length(s))
    case SNil{} 1n+p:
      Empty.absurd(N.le(String.length(W.octets(1n+p, P.write_varint.done(J.join(SNil{})), J.join(SNil{}))), 0n),
        BoolProof.false_ne_true()(nonempty))
    case SCon{Chr{+b}, SNil{}} 1n+p:
      single_octet(b, p, P.write_varint.done(J.join(SCon{Chr{b}, SNil{}})), {==})
    case SCon{Chr{+b}, SCon{Chr{+c}, +tail}} 1n+ +p:
      +more : String = SCon{Chr{c}, tail}
      +n = String.length(more)
      +room = N.le_trans(n, 8n, 9n, h, {==})
      advance_size(P.write_varint.done(J.join(SCon{Chr{b}, more})), p, b, more, h,
        short(more, p, room, N.lt_of_succ_le(0n, n, N.succ_le_succ(0n, String.length(tail), N.zero_le(String.length(tail))))))

def normalize_length(small: Bool, +s: String, e: {Nat.is_le(String.length(s), 9n) == small : Bool}, nonempty: N.lt(0n, String.length(s))) ->
    N.le(String.length(Varint.wire(J.join(s))), String.length(s)):
  match small:
    case True{}:
      short(s, 10n, e, nonempty)
    case False{}:
      +n = String.length(s)
      +w = J.join(s)
      N.le_trans(String.length(Varint.wire(w)), 10n, n, Varint.length(10n, P.write_varint.done(w), w),
        N.succ_le_of_lt(9n, n, N.lt_of_not_le(n, 9n, e)))

# Re-emitting a decoded digit sequence cannot consume more octets than the
# reader did, even when the incoming sequence has redundant zero digits.
def no_longer(+s: String, +width: N.le(String.length(s), 10n), nonempty: N.lt(0n, String.length(s))) ->
    N.le(String.length(Varint.wire(Read.digits(s, 0, P.Word64{0, 0}))), String.length(s)):
  %Equal.sym(P.Word64, Read.digits(s, 0, P.Word64{0, 0}), J.join(s), J.read_is_join(s, width)) :
    N.le(String.length(Varint.wire(_)), String.length(s))
  normalize_length(Nat.is_le(String.length(s), 9n), s, {==}, nonempty)

def tag_word(+h: U32, +l: U32, zero: {U32.is_zero(h) == True{} : Bool}) ->
    {Field.tag_word(U32.shrn(l, 3n), U32.and(l, 7)) == P.Word64{h, l} : P.Word64}:
  +a = U32.shln(U32.shrn(l, 3n), 3n)
  +b = U32.and(l, 7)
  +e : {U32.or(a, b) == l : U32} =
    %Equal.sym(U32, U32.or(a, b), U32.or(b, a), Byte.or_comm(a, b)) : {_ == l : U32}
    %F.high_field(3, l, {==}) : {U32.or(_, a) == l : U32}
    F.u32_recombine_left(29n, 3n, l, {==})
  A.pair_eq(0, h, U32.or(a, b), l, Equal.sym(U32, h, 0, BytesLane.is_eq_true(h, 0, zero)), e)
