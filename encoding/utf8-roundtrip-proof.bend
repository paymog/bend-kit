import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ../bytes/append-proof.bend as Packed
import ../bits/field-proof.bend as F
import ./encoding.bend as Enc
import ./utf8-spec.bend as S
import ./utf8-arithmetic-proof.bend as A
import ./utf8-point-proof.bend as Point
import ./utf8-decode-proof.bend as Decode
import ./utf8-encode-proof.bend as Encode
import ./utf8-read-proof.bend as Read

def mask.cons(+c: U32, +s: String, h: {U32.is_lt(c, 256) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.emit(c, s)) == S.emit(c, s) : String}:
  %Equal.sym(U32, Bytes.b8(c), c, F.and_mask_small(c, 8, {==}, A.lt.nat(c, 256, h))) :
    {S.emit(_, Packed.mask(s)) == S.emit(c, s) : String}
  Equal.cong(String, String, t => S.emit(c, t), Packed.mask(s), s, e)

def mask.digit(+c: U32, +s: String, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.emit(S.digit(c, 0n), s)) == S.emit(S.digit(c, 0n), s) : String}:
  +d = S.digit(c, 0n)
  +p = U32.is_le(128, d)
  +q = U32.is_le(d, 191)
  mask.cons(d, s, A.le.under(d, 191, 256, B.eq_true_of_and_right(p, q, A.digit.ok(c)), {==}), e)

def tag.byte(+tag: U32, +q: U32, +m: U32, +b: U32, +hq: {U32.is_le(q, m) == True{} : Bool},
    e: {U32.to_nat(b) == Nat.add(U32.to_nat(tag), U32.to_nat(m)) : Nat}, hb: {U32.is_lt(b, 256) == True{} : Bool},
    small: N.le(Nat.add(U32.to_nat(tag), U32.to_nat(m)), Lemmas.pow2(8n))) ->
    {U32.is_lt((tag + q : U32), 256) == True{} : Bool}:
  A.le.under((tag + q : U32), b, 256, A.tag.le(tag, q, m, b, hq, e, A.tag.nat(tag, q, m, hq, small)), hb)

def mask.two(+c: U32, +s: String, h: {U32.is_lt(c, 2048) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.two(c, s)) == S.two(c, s) : String}:
  +q = U32.shrn(c, 6n)
  +lt = tag.byte(192, q, 31, 223, A.shift6.le(c, 2047, A.lt.prev(c, 2048, 2047, {==}, {==}, h)), {==}, {==}, {==})
  mask.cons((192 + q : U32), S.emit(S.digit(c, 0n), s), lt, mask.digit(c, s, e))

def mask.three(+c: U32, +s: String, h: {U32.is_lt(c, 65536) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.three(c, s)) == S.three(c, s) : String}:
  +q = U32.shrn(c, 12n)
  +x = U32.shrn(c, 6n)
  +r = S.emit(S.digit(c, 0n), s)
  +lt = tag.byte(224, q, 15, 239, A.shift12.le(c, 65535, A.lt.prev(c, 65536, 65535, {==}, {==}, h)), {==}, {==}, {==})
  mask.cons((224 + q : U32), S.emit(S.digit(x, 0n), r), lt, mask.digit(x, r, mask.digit(c, s, e)))

def mask.four(+c: U32, +s: String, h: {U32.is_le(c, 1114111) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.four(c, s)) == S.four(c, s) : String}:
  +q = U32.shrn(c, 18n)
  +x = U32.shrn(c, 12n)
  +y = U32.shrn(c, 6n)
  +r = S.emit(S.digit(c, 0n), s)
  +t = S.emit(S.digit(y, 0n), r)
  +lt = tag.byte(240, q, 4, 244, A.shift18.le(c, 1114111, h), {==}, {==}, {==})
  mask.cons((240 + q : U32), S.emit(S.digit(x, 0n), t), lt, mask.digit(x, t, mask.digit(y, r, mask.digit(c, s, e))))

def mask.point.three(small: Bool, +c: U32, +s: String, eq: {U32.is_lt(c, 65536) == small : Bool},
    h: {U32.is_le(c, 1114111) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.point.three(small, c, s)) == S.point.three(small, c, s) : String}:
  match small:
    case True{}:
      mask.three(c, s, eq, e)
    case False{}:
      mask.four(c, s, h, e)

def mask.point.two(small: Bool, +c: U32, +s: String, eq: {U32.is_lt(c, 2048) == small : Bool},
    h: {U32.is_le(c, 1114111) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.point.two(small, c, s)) == S.point.two(small, c, s) : String}:
  match small:
    case True{}:
      mask.two(c, s, eq, e)
    case False{}:
      mask.point.three(U32.is_lt(c, 65536), c, s, {==}, h, e)

def mask.point(ascii: Bool, +c: U32, +s: String, eq: {U32.is_lt(c, 128) == ascii : Bool},
    h: {U32.is_le(c, 1114111) == True{} : Bool}, e: {Packed.mask(s) == s : String}) ->
    {Packed.mask(S.point(ascii, c, s)) == S.point(ascii, c, s) : String}:
  match ascii:
    case True{}:
      mask.cons(c, s, A.le.under(c, 128, 256, A.lt.le(c, 128, eq), {==}), e)
    case False{}:
      mask.point.two(U32.is_lt(c, 2048), c, s, {==}, h, e)

def mask(+s: String, valid: S.scalars(s)) -> {Packed.mask(S.encode(s)) == S.encode(s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (hc, rest) = valid
      (bound, ns) = hc
      mask.point(U32.is_lt(c, 128), c, S.encode(t), {==}, bound, mask(t, rest))

def reverse(+s: String, +out: String) -> {String.reverse(String.reverse.go(s, out)) == String.reverse.go(out, s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      reverse(t, SCon{c, out})

def model.go(+s: String, +out: String, valid: S.scalars(s)) ->
    {S.decode.from(S.encode(s), S.idle(out)) == String.reverse(String.reverse.go(s, out)) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (p, rest) = valid
      +r = S.encode(t)
      %Equal.sym(String, S.decode.from(S.point(U32.is_lt(c, 128), c, r), S.idle(out)), S.decode.from(r, S.idle(S.emit(c, out))), Point.point(U32.is_lt(c, 128), c, out, r, {==}, p)) :
        {_ == String.reverse(String.reverse.go(s, out)) : String}
      model.go(t, S.emit(c, out), rest)

def model(+s: String, valid: S.scalars(s)) -> {S.decode(S.encode(s)) == s : String}:
  Equal.trans(String, S.decode(S.encode(s)), String.reverse(String.reverse(s)), s, model.go(s, SNil{}, valid), reverse(s, SNil{}))

def encode.octets(+s: String, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), valid: S.scalars(s)) ->
    {S.octets(Enc.utf8.encode(s)) == S.encode(s) : String}:
  +r = S.encode(s)
  +n = String.length(r)
  +small : N.lt(Nat.add(n, 0n), limit) = (
    %Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, limit)
    N.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n), bound))
  %Equal.sym(Bytes.Bytes, Enc.utf8.encode(s), Bytes.from_string(r), Encode.agrees(s, limit, fit, small)) : {S.octets(_) == r : String}
  %Equal.sym(String, S.octets(Bytes.from_string(r)), Packed.mask(r), Read.from_string(r, limit, fit, bound)) : {_ == r : String}
  mask(s, valid)

def roundtrip(+s: String, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), +valid: S.scalars(s)) ->
    {Enc.utf8.decode(Enc.utf8.encode(s)) == s : String}:
  %Equal.sym(String, Enc.utf8.decode(Enc.utf8.encode(s)), S.decode(S.octets(Enc.utf8.encode(s))), Decode.agrees(Enc.utf8.encode(s))) : {_ == s : String}
  %Equal.sym(String, S.octets(Enc.utf8.encode(s)), S.encode(s), encode.octets(s, limit, fit, bound, valid)) : {S.decode(_) == s : String}
  model(s, valid)
