import Base
import ./http2.bend as H
import ./frame-buf.bend as Buf
import ./frame-buf-canon.bend as Header
import ./frame-bytes-proof.bend as Wire
import ./frame-encode-checked.bend as Encode
import ./frame-header-proof.bend as Head
import ./frame-parse-refine.bend as Read
import ./frame-payload-proof.bend as Copy
import ./frame-round-buffer.bend as Payload
import ./frame-round-parse.bend as Parse
import ./frame-round-suffix.bend as Suffix
import ./frame-window-proof.bend as Window
import ../lemmas/array.bend as Tree
import ./frame-send-domain.bend as Domain
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def frame(+kind: U32, +flags: U32, +id: U32, +len: U32, +src: Tree.Tree<U32>) -> H.Frame:
  H.Frame{kind, flags, id, Head.buf(len, src)}

def exact(+max: U32, +kind: U32, +flags: U32, +id: U32, +len: U32, +src: Tree.Tree<U32>, +t: Tree.Tree<U32>,
    +room: MNat.le(9n, U32.to_nat(U32.add(len, 9))), +inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(U32.add(len, 9))),
    small: {U32.is_gt(len, max) == False{} : Bool}, unmasked: {U32.and(id, 2147483647) == id : U32},
    valid: {H.inspect(max, kind, flags, id, Head.buf(len, src)) == H.Valid{frame(kind, flags, id, len, src)} : H.Checked},
    header: {H.parse(max, Head.buf(U32.add(len, 9), t)) == Head.header_dispatch(max, len, kind, flags, id, Head.buf(U32.add(len, 9), t)) : H.Decode},
    payload: {Window.part(U32.add(len, 9), t, 9, len) == Head.buf(len, src) : Bytes.Bytes}) ->
    {H.parse(max, Head.buf(U32.add(len, 9), t)) == H.Got{frame(kind, flags, id, len, src), Bytes.new(0)} : H.Decode}:
  +n = U32.add(len, 9)
  %Equal.sym(H.Decode, H.parse(max, Head.buf(n, t)), H.parse.payload(max, len, kind, flags, id, Head.buf(n, t)),
      Parse.read(max, len, kind, flags, id, n, t, room, inside, small, unmasked, header)) : {_ == H.Got{frame(kind, flags, id, len, src), Bytes.new(0)} : H.Decode}
  Parse.got(max, len, kind, flags, id, t, Head.buf(len, src), inside, valid, payload)

def assembled(+max: U32, +kind: U32, +flags: U32, +id: U32, +len: U32, +src: Tree.Tree<U32>, +t: Tree.Tree<U32>, rest: Bytes.Bytes, +lim: Nat,
    ct: Wire.Canon(U32.add(len, 9), t), cr: {Wire.canonical(rest) == True{} : Bool},
    fits: MNat.le(lim, Lemmas.pow2(32n)), bound: Window.SumBound(U32.add(len, 9), Wire.size(rest), lim),
    encoded: {H.encode(max, frame(kind, flags, id, len, src)) == Done{Head.buf(U32.add(len, 9), t)} : Result<&1, &1, H.Error, Bytes.Bytes>},
    parsed: {H.parse(max, Head.buf(U32.add(len, 9), t)) == H.Got{frame(kind, flags, id, len, src), Bytes.new(0)} : H.Decode}) ->
    {Domain.after(max, H.encode(max, frame(kind, flags, id, len, src)), rest) == H.Got{frame(kind, flags, id, len, src), rest} : H.Decode}:
  %Equal.sym(Result<&1, &1, H.Error, Bytes.Bytes>, H.encode(max, frame(kind, flags, id, len, src)), Done{Head.buf(U32.add(len, 9), t)}, encoded) :
    {Domain.after(max, _, rest) == H.Got{frame(kind, flags, id, len, src), rest} : H.Decode}
  Suffix.extend(max, U32.add(len, 9), t, rest, frame(kind, flags, id, len, src), lim, ct, cr, bound, fits, parsed)

def modeled(+max: U32, +kind: U32, +flags: U32, +id: U32, +len: U32, +src: Tree.Tree<U32>, rest: Bytes.Bytes, +lim: Nat,
    +cs: Wire.Canon(len, src), cr: {Wire.canonical(rest) == True{} : Bool},
    +fits: MNat.le(lim, Lemmas.pow2(32n)), bound: Window.SumBound(U32.add(len, 9), Wire.size(rest), lim),
    +bs: Wire.Bounded(len, lim), +bn: Wire.Bounded(U32.add(len, 9), lim),
    +room: MNat.le(9n, U32.to_nat(U32.add(len, 9))), +inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(U32.add(len, 9))),
    size: {U32.to_nat(U32.add(len, 9)) == 9n+U32.to_nat(len) : Nat},
    small: {U32.is_gt(len, max) == False{} : Bool}, len_ok: {U32.is_gt(len, 16777215) == False{} : Bool},
    kind_ok: {U32.is_gt(kind, 255) == False{} : Bool}, flags_ok: {U32.is_gt(flags, 255) == False{} : Bool},
    unmasked: {U32.and(id, 2147483647) == id : U32},
    +valid: {H.inspect(max, kind, flags, id, Head.buf(len, src)) == H.Valid{frame(kind, flags, id, len, src)} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}) ->
    {Domain.after(max, H.encode(max, frame(kind, flags, id, len, src)), rest) == H.Got{frame(kind, flags, id, len, src), rest} : H.Decode}:
  +n = U32.add(len, 9)
  +dst = Buf.t9(n, len, kind, flags, id)
  +t = Copy.laid_tree(len, src, dst)
  +cd = Header.canonical(n, len, kind, flags, id, lim, bn, fits, room)
  +ct = Payload.canonical(len, n, src, dst, lim, cs, cd, bs, bn, fits, room, size, inside)
  payload = Payload.slice(len, n, src, dst, lim, cs, cd, ct, bs, bn, fits, inside)
  header = Read.parsed(max, len, n, kind, flags, id, src, lim, bn, fits, room, inside, len_ok, kind_ok, flags_ok)
  parsed = exact(max, kind, flags, id, len, src, t, room, inside, small, unmasked, valid, header, payload)
  encoded = Encode.encode(max, len, kind, flags, id, src, valid, allowed, room)
  assembled(max, kind, flags, id, len, src, t, rest, lim, ct, cr, fits, bound, encoded, parsed)

def sized(+max: U32, +kind: U32, +flags: U32, +id: U32, +len: U32, +src: Tree.Tree<U32>, +m: U32, tail: Array<U32>, +lim: Nat,
    cs: Wire.Canon(len, src), cr: {Wire.canonical(Bytes.Bytes{m, tail}) == True{} : Bool},
    +fits: MNat.le(lim, Lemmas.pow2(32n)), +bound: Domain.FrameFits(len, m, lim),
    small: {U32.is_gt(len, max) == False{} : Bool}, len_ok: {U32.is_gt(len, 16777215) == False{} : Bool},
    kind_ok: {U32.is_gt(kind, 255) == False{} : Bool}, flags_ok: {U32.is_gt(flags, 255) == False{} : Bool},
    unmasked: {U32.and(id, 2147483647) == id : U32},
    valid: {H.inspect(max, kind, flags, id, Head.buf(len, src)) == H.Valid{frame(kind, flags, id, len, src)} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}) ->
    {Domain.after(max, H.encode(max, frame(kind, flags, id, len, src)), Bytes.Bytes{m, tail}) ==
      H.Got{frame(kind, flags, id, len, src), Bytes.Bytes{m, tail}} : H.Decode}:
  +n = U32.add(len, 9)
  +l = U32.to_nat(len)
  +r = U32.to_nat(m)
  +w = Nat.add(l, 9n)
  +shorter : Window.SumBound(len, 9, lim) = MNat.lt_of_le_of_lt(Nat.add(w, 3n), Nat.add(Nat.add(w, r), 3n), lim,
    MNat.add_le_add_right(w, Nat.add(w, r), 3n, MNat.le_add_right(w, r)), bound)
  +en = Window.sum(len, 9, lim, shorter, fits)
  +size = Equal.trans(Nat, U32.to_nat(n), w, 9n+l, en, MNat.add_comm(l, 9n))
  +bn = Window.append_bound(len, 9, lim, shorter, fits)
  +bs = Window.shrink(len, n, lim, Window.left_le(len, 9, lim, shorter, fits), bn)
  inside : MNat.le(9n+l, U32.to_nat(n)) =
    (%Equal.sym(Nat, U32.to_nat(n), 9n+l, size) : MNat.le(9n+l, _); MNat.le_refl(9n+l))
  room : MNat.le(9n, U32.to_nat(n)) =
    (%Equal.sym(Nat, U32.to_nat(n), 9n+l, size) : MNat.le(9n, _); MNat.le_add_right(9n, l))
  sum_bound : Window.SumBound(n, m, lim) =
    (%Equal.sym(Nat, U32.to_nat(n), w, en) : MNat.lt(Nat.add(Nat.add(_, r), 3n), lim); bound)
  modeled(max, kind, flags, id, len, src, Bytes.Bytes{m, tail}, lim, cs, cr, fits, sum_bound, bs, bn, room, inside, size,
    small, len_ok, kind_ok, flags_ok, unmasked, valid, allowed)

def snapshot(+max: U32, +kind: U32, +flags: U32, +id: U32, +len: U32, -buf: Array<U32>, +m: U32, tail: Array<U32>, +lim: Nat,
    cs: {Wire.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}, cr: {Wire.canonical(Bytes.Bytes{m, tail}) == True{} : Bool},
    fits: MNat.le(lim, Lemmas.pow2(32n)), bound: Domain.FrameFits(len, m, lim),
    small: {U32.is_gt(len, max) == False{} : Bool}, len_ok: {U32.is_gt(len, 16777215) == False{} : Bool},
    kind_ok: {U32.is_gt(kind, 255) == False{} : Bool}, flags_ok: {U32.is_gt(flags, 255) == False{} : Bool},
    unmasked: {U32.and(id, 2147483647) == id : U32},
    valid: {H.inspect(max, kind, flags, id, Bytes.Bytes{len, buf}) == H.Valid{H.Frame{kind, flags, id, Bytes.Bytes{len, buf}}} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}, q: Tree.Snapshot(U32, buf)) ->
    {Domain.after(max, H.encode(max, H.Frame{kind, flags, id, Bytes.Bytes{len, buf}}), Bytes.Bytes{m, tail}) ==
      H.Got{H.Frame{kind, flags, id, Bytes.Bytes{len, buf}}, Bytes.Bytes{m, tail}} : H.Decode}:
  match q:
    case Tuple{+src, Tuple{+e, _}}:
      canon : Wire.Canon(len, src) = (%Equal.sym(Array<U32>, Tree.reify(U32, src), buf, e) : {Wire.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; cs)
      seen : {H.inspect(max, kind, flags, id, Head.buf(len, src)) == H.Valid{frame(kind, flags, id, len, src)} : H.Checked} =
        (%Equal.sym(Array<U32>, Tree.reify(U32, src), buf, e) :
          {H.inspect(max, kind, flags, id, Bytes.Bytes{len, _}) == H.Valid{H.Frame{kind, flags, id, Bytes.Bytes{len, _}}} : H.Checked}; valid)
      %e : {Domain.after(max, H.encode(max, H.Frame{kind, flags, id, Bytes.Bytes{len, _}}), Bytes.Bytes{m, tail}) ==
        H.Got{H.Frame{kind, flags, id, Bytes.Bytes{len, _}}, Bytes.Bytes{m, tail}} : H.Decode}
      sized(max, kind, flags, id, len, src, m, tail, lim, canon, cr, fits, bound, small, len_ok, kind_ok, flags_ok, unmasked, seen, allowed)

def round(+max: U32, +kind: U32, +flags: U32, +id: U32, b: Bytes.Bytes, rest: Bytes.Bytes, +lim: Nat,
    cs: {Wire.canonical(b) == True{} : Bool}, cr: {Wire.canonical(rest) == True{} : Bool},
    fits: MNat.le(lim, Lemmas.pow2(32n)), bound: Domain.FrameFits(Wire.size(b), Wire.size(rest), lim),
    small: {U32.is_gt(Wire.size(b), max) == False{} : Bool}, len_ok: {U32.is_gt(Wire.size(b), 16777215) == False{} : Bool},
    kind_ok: {U32.is_gt(kind, 255) == False{} : Bool}, flags_ok: {U32.is_gt(flags, 255) == False{} : Bool},
    unmasked: {U32.and(id, 2147483647) == id : U32},
    valid: {H.inspect(max, kind, flags, id, b) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}) ->
    {Domain.after(max, H.encode(max, H.Frame{kind, flags, id, b}), rest) == H.Got{H.Frame{kind, flags, id, b}, rest} : H.Decode}:
  match b rest:
    case Bytes.Bytes{+len, src} Bytes.Bytes{+m, tail}:
      snapshot(max, kind, flags, id, len, src, m, tail, lim, cs, cr, fits, bound,
        small, len_ok, kind_ok, flags_ok, unmasked, valid, allowed, Tree.snapshot(U32, src))
