import Base
import ./hpack.bend as Hp
import ./hpack-integer-span.bend as Int
import ./hpack-prefix-proof.bend as Prefix
import ../bits/bits.bend as Mask
import ../bits/field-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def assoc.bit(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def assoc.word(+d: Nat, +a: Word(d), +b: Word(d), +c: Word(d)) ->
    {Word.and(d, Word.and(d, a, b), c) == Word.and(d, a, Word.and(d, b, c)) : Word(d)}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      match a b c:
        case WCon{+x, +xs} WCon{+y, +ys} WCon{+z, +zs}:
          %assoc.bit(x, y, z) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, xs, ys), zs)} == WCon{_, Word.and(p, xs, Word.and(p, ys, zs))} : Word(1n+p)}
          %assoc.word(p, xs, ys, zs) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, xs, ys), zs)} == WCon{Bool.and(Bool.and(x, y), z), _} : Word(1n+p)}
          {==}

def assoc(+a: U32, +b: U32, +c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, x, y), z), Word.and(32n, x, Word.and(32n, y, z)), assoc.word(32n, x, y, z))

def and.zero(+w: U32) -> {U32.and(w, 0) == 0 : U32}:
  match w:
    case U32{+v}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, v, Word.zero(32n)), Word.zero(32n), Bits.word_and_zero(32n, v))

def high.zero(+part: U32, +mask: U32, +bit: U32, low: {U32.and(part, mask) == part : U32}, disjoint: {U32.and(mask, bit) == 0 : U32}) ->
    {U32.and(part, bit) == 0 : U32}:
  %low : {U32.and(_, bit) == 0 : U32}
  %Equal.sym(U32, U32.and(U32.and(part, mask), bit), U32.and(part, U32.and(mask, bit)), assoc(part, mask, bit)) : {_ == 0 : U32}
  %Equal.sym(U32, U32.and(mask, bit), 0, disjoint) : {U32.and(part, _) == 0 : U32}
  and.zero(part)

def keep(+prefix: U32, +part: U32, +mask: U32, +bit: U32, low: {U32.and(part, mask) == part : U32}, disjoint: {U32.and(mask, bit) == 0 : U32}) ->
    {U32.is_ne(U32.and(U32.or(prefix, part), bit), 0) == U32.is_ne(U32.and(prefix, bit), 0) : Bool}:
  %Equal.sym(U32, U32.and(U32.or(prefix, part), bit), U32.or(U32.and(prefix, bit), U32.and(part, bit)), Prefix.distribute(prefix, part, bit)) :
    {U32.is_ne(_, 0) == U32.is_ne(U32.and(prefix, bit), 0) : Bool}
  %Equal.sym(U32, U32.and(part, bit), 0, high.zero(part, mask, bit, low, disjoint)) :
    {U32.is_ne(U32.or(U32.and(prefix, bit), _), 0) == U32.is_ne(U32.and(prefix, bit), 0) : Bool}
  %Equal.sym(U32, U32.or(U32.and(prefix, bit), 0), U32.or(0, U32.and(prefix, bit)), Bits.u32_or_comm(U32.and(prefix, bit), 0)) :
    {U32.is_ne(_, 0) == U32.is_ne(U32.and(prefix, bit), 0) : Bool}
  %Equal.sym(U32, U32.or(0, U32.and(prefix, bit)), U32.and(prefix, bit), Bits.u32_zero_or(U32.and(prefix, bit))) :
    {U32.is_ne(_, 0) == U32.is_ne(U32.and(prefix, bit), 0) : Bool}
  {==}

def part.fits(small: Bool, +mask: U32, +value: U32, +k: Nat, route: {U32.is_lt(value, mask) == small : Bool},
    top: MNat.lt(U32.to_nat(mask), Lemmas.pow2(k))) -> MNat.lt(U32.to_nat(Int.part(small, mask, value)), Lemmas.pow2(k)):
  match small:
    case True{}:
      MNat.lt_trans(U32.to_nat(value), U32.to_nat(mask), Lemmas.pow2(k), (%Lemmas.u32_is_lt_nat(value, mask) : {_ == True{} : Bool}; route), top)
    case False{}: top

def low(+small: Bool, +k: U32, +mask: U32, +value: U32, mask_eq: {Mask.mask(k) == mask : U32},
    route: {U32.is_lt(value, mask) == small : Bool}, width: MNat.le(U32.to_nat(k), 32n),
    top: MNat.lt(U32.to_nat(mask), Lemmas.pow2(U32.to_nat(k)))) ->
    {U32.and(Int.part(small, mask, value), mask) == Int.part(small, mask, value) : U32}:
  %mask_eq : {U32.and(Int.part(small, mask, value), _) == Int.part(small, mask, value) : U32}
  Bits.and_mask_small(Int.part(small, mask, value), k, width, part.fits(small, mask, value, U32.to_nat(k), route, top))

def kind(+byte: U32, +b7: Bool, +b6: Bool, +b5: Bool,
    bit7: {U32.is_ne(U32.and(byte, 128), 0) == b7 : Bool}, bit6: {U32.is_ne(U32.and(byte, 64), 0) == b6 : Bool},
    bit5: {U32.is_ne(U32.and(byte, 32), 0) == b5 : Bool}) ->
    {Hp.decode.kind(byte) == Bool.pick(U32, b7, 0, Bool.pick(U32, b6, 1, Bool.pick(U32, b5, 2, 3))) : U32}:
  %bit7 : {Hp.decode.kind(byte) == Bool.pick(U32, _, 0, Bool.pick(U32, b6, 1, Bool.pick(U32, b5, 2, 3))) : U32}
  %bit6 : {Hp.decode.kind(byte) == Bool.pick(U32, U32.is_ne(U32.and(byte, 128), 0), 0, Bool.pick(U32, _, 1, Bool.pick(U32, b5, 2, 3))) : U32}
  %bit5 : {Hp.decode.kind(byte) == Bool.pick(U32, U32.is_ne(U32.and(byte, 128), 0), 0, Bool.pick(U32, U32.is_ne(U32.and(byte, 64), 0), 1, Bool.pick(U32, _, 2, 3))) : U32}
  {==}
