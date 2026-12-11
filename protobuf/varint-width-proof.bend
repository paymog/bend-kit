import Base
import ./protobuf.bend as P
import ./tag-proof.bend as Tag
import ../bits/field-proof.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Fits(+k: Nat, +w: U32) -> Data:
  {F.low(32n, k, F.word(w)) == F.word(w) : Word(32n)}

def shr(+k: Nat, +w: U32, clean: Fits(k, w)) -> Fits(Nat.sub(k, 7n), U32.shrn(w, 7n)):
  +bits = F.word(w)
  %Equal.sym(Word(32n), F.word(U32.shrn(w, 7n)), F.wshr(7n, 32n, bits), F.word_shrn(7n, w)) : {F.low(32n, Nat.sub(k, 7n), _) == _ : Word(32n)}
  %clean : {F.low(32n, Nat.sub(k, 7n), F.wshr(7n, 32n, _)) == F.wshr(7n, 32n, _) : Word(32n)}
  F.spilled_low_prefix(32n, k, 7n, bits)

def spill(+k: Nat, +w: U32, clean: Fits(k, w)) -> Fits(Nat.add(25n, k), U32.shln(w, 25n)):
  +bits = F.word(w)
  %Equal.sym(Word(32n), F.word(U32.shln(w, 25n)), F.wshl(25n, 32n, bits), F.word_shln(25n, w)) : {F.low(32n, Nat.add(25n, k), _) == _ : Word(32n)}
  %clean : {F.low(32n, Nat.add(25n, k), F.wshl(25n, 32n, _)) == F.wshl(25n, 32n, _) : Word(32n)}
  F.shifted_low_prefix(32n, 25n, k, bits)

def joined(+k: Nat, +a: U32, +b: U32, x: Fits(k, a), y: Fits(k, b)) -> Fits(k, U32.or(a, b)):
  %Equal.sym(Word(32n), F.word(U32.or(a, b)), Word.or(32n, F.word(a), F.word(b)), F.word_or(a, b)) : {F.low(32n, k, _) == _ : Word(32n)}
  F.prefix_or(32n, k, F.word(a), F.word(b), x, y)

def grow(+a: Nat, +b: Nat, +w: U32, h: N.le(a, b), fits: Fits(a, w)) -> Fits(b, w):
  F.prefix_grow(32n, a, b, F.word(w), h, fits)

def hi(w: P.Word64) -> U32:
  P.Word64{h, l} = w
  h

def lo(w: P.Word64) -> U32:
  P.Word64{h, l} = w
  l

def iterate(fuel: Nat, w: P.Word64) -> P.Word64:
  match fuel:
    case 0n: w
    case 1n+p: iterate(p, P.Word64.shr7(w))

def remaining(fuel: Nat, +k: Nat) -> Nat:
  match fuel:
    case 0n: k
    case 1n+p: remaining(p, Nat.sub(k, 7n))

def high(fuel: Nat, +k: Nat, w: P.Word64, clean: Fits(k, hi(w))) -> Fits(remaining(fuel, k), hi(iterate(fuel, w))):
  match fuel w:
    case 0n _: clean
    case 1n+ +p P.Word64{+h, l}:
      high(p, Nat.sub(k, 7n), P.Word64.shr7(P.Word64{h, l}), shr(k, h, clean))

def narrow_step(+k: Nat, +h: U32, +l: U32, hz: Fits(0n, h), clean: Fits(k, l)) ->
    Fits(Nat.sub(k, 7n), lo(P.Word64.shr7(P.Word64{h, l}))):
  %Tag.word_eq(0, h, hz) : Fits(Nat.sub(k, 7n), U32.or(U32.shrn(l, 7n), U32.shln(_, 25n)))
  %Equal.sym(U32, U32.or(U32.shrn(l, 7n), 0), U32.shrn(l, 7n), Tag.or_zero(U32.shrn(l, 7n))) : Fits(Nat.sub(k, 7n), _)
  shr(k, l, clean)

def narrow(fuel: Nat, +k: Nat, w: P.Word64, +hz: Fits(0n, hi(w)), clean: Fits(k, lo(w))) ->
    Fits(remaining(fuel, k), lo(iterate(fuel, w))):
  match fuel w:
    case 0n _: clean
    case 1n+ +p P.Word64{+h, +l}:
      narrow(p, Nat.sub(k, 7n), P.Word64.shr7(P.Word64{h, l}), shr(0n, h, hz), narrow_step(k, h, l, hz, clean))

def cross(w: P.Word64, clean: Fits(4n, hi(w))) -> Fits(29n, lo(P.Word64.shr7(w))):
  P.Word64{+h, +l} = w
  joined(29n, U32.shrn(l, 7n), U32.shln(h, 25n),
    grow(25n, 29n, U32.shrn(l, 7n), {==}, shr(32n, l, F.low_all(32n, F.word(l)))),
    spill(4n, h, clean))

def after_four(+l: U32) -> Fits(0n, hi(iterate(4n, P.Word64{0, l}))) & Fits(4n, lo(iterate(4n, P.Word64{0, l}))):
  (high(4n, 0n, P.Word64{0, l}, {==}), narrow(4n, 32n, P.Word64{0, l}, {==}, F.low_all(32n, F.word(l))))

def after_nine(+w: P.Word64) -> Fits(0n, hi(iterate(9n, w))) & Fits(1n, lo(iterate(9n, w))):
  +before = iterate(4n, w)
  +after = P.Word64.shr7(before)
  +hc = high(4n, 32n, w, F.low_all(32n, F.word(hi(w))))
  (high(9n, 32n, w, F.low_all(32n, F.word(hi(w)))),
    narrow(4n, 29n, after, high(1n, 4n, before, hc), cross(before, hc)))

def lt_pow(+k: Nat, w: U32, fit: Fits(k, w)) -> N.lt(U32.to_nat(w), L.pow2(k)):
  match w:
    case U32{+bits}:
      %fit : N.lt(Word.to_nat(32n, _), L.pow2(k))
      F.low_lt(32n, k, bits)

def done_on_last(+low: U32, +high: U32, +k: Nat, hz: Fits(0n, high), fit: N.lt(U32.to_nat(low), L.pow2(k)), room: N.le(L.pow2(k), 128n)) ->
    {P.write_varint.done(P.Word64{high, low}) == True{} : Bool}:
  %Tag.word_eq(0, high, hz) : {P.write_varint.done(P.Word64{_, low}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(low, 128), Nat.is_lt(U32.to_nat(low), 128n), L.u32_is_lt_nat(low, 128)) : {_ == True{} : Bool}
  N.lt_of_lt_of_le(U32.to_nat(low), L.pow2(k), 128n, fit, room)

def last_compare(+k: Nat, +low: U32, +max: U32, e: {L.pow2(k) == 1n+U32.to_nat(max) : Nat}, fit: N.lt(U32.to_nat(low), L.pow2(k))) -> {U32.is_le(low, max) == True{} : Bool}:
  %L.u32_le_nat_sym(low, max) : {_ == True{} : Bool}
  N.le_of_lt_succ(U32.to_nat(low), U32.to_nat(max), (%e : N.lt(U32.to_nat(low), _); fit))
def on_last(+k: Nat, +max: U32, w: P.Word64, e: {L.pow2(k) == 1n+U32.to_nat(max) : Nat}, room: N.le(L.pow2(k), 128n),
    h: Fits(0n, hi(w)) & Fits(k, lo(w))) ->
    {P.write_varint.done(w) == True{} : Bool} & {U32.is_le(lo(w), max) == True{} : Bool}:
  P.Word64{+high, +low} = w
  (hz, lw) = h
  +fit = lt_pow(k, low, lw)
  (done_on_last(low, high, k, hz, fit, room), last_compare(k, low, max, e, fit))


def final32(+l: U32) -> {P.write_varint.done(iterate(4n, P.Word64{0, l})) == True{} : Bool} & {U32.is_le(lo(iterate(4n, P.Word64{0, l})), 15) == True{} : Bool}:
  on_last(4n, 15, iterate(4n, P.Word64{0, l}), {==}, {==}, after_four(l))

def final64(+w: P.Word64) -> {P.write_varint.done(iterate(9n, w)) == True{} : Bool} & {U32.is_le(lo(iterate(9n, w)), 1) == True{} : Bool}:
  on_last(1n, 1, iterate(9n, w), {==}, {==}, after_nine(w))
