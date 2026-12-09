import Base
import ./regex.bend as R
import ./capture-proof.bend as Capture
import ./utf8-cursor-proof.bend as Cursor
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Arith
import ../encoding/utf8-encode-proof.bend as Encode
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def point.three.append(small: Bool, +c: U32, +a: String, +b: String) -> {S.point.three(small, c, a ++ b) == S.point.three(small, c, a) ++ b : String}:
  match small:
    case True{}:
      {==}
    case False{}:
      {==}

def point.two.append(small: Bool, +c: U32, +a: String, +b: String) -> {S.point.two(small, c, a ++ b) == S.point.two(small, c, a) ++ b : String}:
  match small:
    case True{}:
      {==}
    case False{}:
      point.three.append(U32.is_lt(c, 65536), c, a, b)

def point.append(ascii: Bool, +c: U32, +a: String, +b: String) -> {S.point(ascii, c, a ++ b) == S.point(ascii, c, a) ++ b : String}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      point.two.append(U32.is_lt(c, 2048), c, a, b)

def encode.append(+a: String, +b: String) -> {S.encode(a ++ b) == S.encode(a) ++ S.encode(b) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +ascii = U32.is_lt(c, 128)
      %Equal.sym(String, S.encode(t ++ b), S.encode(t) ++ S.encode(b), encode.append(t, b)) :
        {S.point(ascii, c, _) == S.point(ascii, c, S.encode(t)) ++ S.encode(b) : String}
      point.append(ascii, c, S.encode(t), S.encode(b))

def width.three(small: Bool, +c: U32) -> {Bool.pick(U32, small, 3, 4) == U32.from_nat(String.length(S.point.three(small, c, SNil{}))) : U32}:
  match small:
    case True{}:
      {==}
    case False{}:
      {==}

def width.two(+small: Bool, +c: U32) -> {Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)) == U32.from_nat(String.length(S.point.two(small, c, SNil{}))) : U32}:
  match small:
    case True{}:
      {==}
    case False{}:
      width.three(U32.is_lt(c, 65536), c)

def width.one(+ascii: Bool, +c: U32) -> {Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))) == U32.from_nat(String.length(S.point(ascii, c, SNil{}))) : U32}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      width.two(U32.is_lt(c, 2048), c)

def bound.prefix(+pre: String, +suf: String, +limit: Nat, h: N.lt(String.length(pre ++ suf), limit)) -> N.lt(String.length(pre), limit):
  +p = String.length(pre)
  +s = String.length(suf)
  +k : N.lt(Nat.add(p, s), limit) = (%Packed.length_append(pre, suf) : N.lt(_, limit); h)
  N.lt_of_le_of_lt(p, Nat.add(p, s), limit, N.le_add_right(p, s), k)

def cursor.nat(+len: Nat, +limit: Nat, fit: N.le(limit, L.pow2(32n)), bound: N.lt(len, limit)) -> {U32.to_nat(Packed.advance(len, 0)) == len : Nat}:
  +e = Packed.advance_nat(len, 0, limit, fit,
    (%Equal.sym(Nat, Nat.add(len, 0n), len, N.add_zero(len)) : N.lt(_, limit); bound))
  Equal.trans(Nat, U32.to_nat(Packed.advance(len, 0)), Nat.add(len, 0n), len, e, N.add_zero(len))

def decoder.fin(+n: U32, r: Array<U32> & R.Dc) -> Bytes.Bytes & R.Dc:
  (a, d) = r
  (Bytes.Bytes{n, a}, d)

def decoder(+i: U32, b: Bytes.Bytes) -> Bytes.Bytes & R.Dc:
  Bytes.Bytes{+n, a} = b
  decoder.fin(n, R.dec(a, n, i))

# Keep the packed tree symbolic while rewriting the decoder (bendlang/bend#1071).
def transport(+n: U32, +i: U32, +ref: U32, +t: Tree.Tree<U32>, +dc: R.Dc, -b: Bytes.Bytes,
    buf: {Bytes.Bytes{n, Tree.reify(U32, t)} == b : Bytes.Bytes}, off: {i == ref : U32},
    done: {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), dc) : Array<U32> & R.Dc}) ->
    {decoder(ref, b) == (b, dc) : Bytes.Bytes & R.Dc}:
  %buf : {decoder(ref, _) == (_, dc) : Bytes.Bytes & R.Dc}
  %off : {decoder(_, Bytes.Bytes{n, Tree.reify(U32, t)}) == (Bytes.Bytes{n, Tree.reify(U32, t)}, dc) : Bytes.Bytes & R.Dc}
  Equal.cong(Array<U32> & R.Dc, Bytes.Bytes & R.Dc, x => decoder.fin(n, x), R.dec(Tree.reify(U32, t), n, i),
    (Tree.reify(U32, t), dc), done)

def from_scalar(+pre: String, +c: U32, +after: String, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(pre ++ S.encode(SCon{Chr{c}, after})), 3n), limit), +valid: S.scalar(c), after_ok: S.scalars(after)) ->
    {decoder(U32.from_nat(String.length(pre)), Bytes.from_string(pre ++ S.encode(SCon{Chr{c}, after}))) ==
      (Bytes.from_string(pre ++ S.encode(SCon{Chr{c}, after})), R.Dc{c, R.u8w(c)}) : Bytes.Bytes & R.Dc}:
  +suf = S.encode(SCon{Chr{c}, after})
  +s = pre ++ suf
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  +lp = String.length(pre)
  +ls = String.length(s)
  +i = Packed.advance(lp, 0)
  +small = N.lt_of_le_of_lt(ls, Nat.add(ls, 3n), limit, N.le_add_right(ls, 3n), bound)
  +bp = bound.prefix(pre, suf, limit, small)
  +ei = cursor.nat(lp, limit, fit, bp)
  +ref = U32.from_nat(lp)
  +ri = L.u32_to_from_nat(lp, N.lt_of_lt_of_le(lp, limit, L.pow2(32n), bp, fit))
  +ii = L.u32_to_nat_inj(i, ref, Equal.trans(Nat, U32.to_nat(i), lp, U32.to_nat(ref), ei, Equal.sym(Nat, U32.to_nat(ref), lp, ri)))
  +en : {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(suf)) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(i), lp, ei) : {U32.to_nat(n) == Nat.add(_, String.length(suf)) : Nat}
    Equal.trans(Nat, U32.to_nat(n), ls, Nat.add(lp, String.length(suf)), Packed.canonical_length(s, limit, bound, fit), Packed.length_append(pre, suf)))
  reads : Packed.Reads(suf, t, i) = (
    %Round.mask(SCon{Chr{c}, after}, (valid, after_ok)) : Packed.Reads(_, t, i)
    Packed.canonical_reads(suf, pre, limit, bound, fit))
  transport(n, i, ref, t, R.Dc{c, R.u8w(c)}, Bytes.from_string(s),
    Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(s)), ii,
    Cursor.scalar(t, n, i, c, S.encode(after), valid, en, reads))

def transport.encoded(+i: U32, +c: U32, +w: U32, -original: Bytes.Bytes, -packed: Bytes.Bytes,
    wrote: {original == packed : Bytes.Bytes}, width: {R.u8w(c) == w : U32},
    done: {decoder(i, packed) == (packed, R.Dc{c, R.u8w(c)}) : Bytes.Bytes & R.Dc}) ->
    {decoder(i, original) == (original, R.Dc{c, w}) : Bytes.Bytes & R.Dc}:
  %width : {decoder(i, original) == (original, R.Dc{c, _}) : Bytes.Bytes & R.Dc}
  %Equal.sym(Bytes.Bytes, original, packed, wrote) : {decoder(i, _) == (_, R.Dc{c, R.u8w(c)}) : Bytes.Bytes & R.Dc}
  done

def bound.trim(+n: Nat, +limit: Nat, bound: N.lt(Nat.add(n, 3n), limit)) -> N.lt(Nat.add(n, 0n), limit):
  %Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, limit)
  N.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n), bound)

def bound.transport(+a: String, +b: String, +limit: Nat, eq: {a == b : String},
    bound: N.lt(Nat.add(String.length(a), 3n), limit)) -> N.lt(Nat.add(String.length(b), 3n), limit):
  %eq : N.lt(Nat.add(String.length(_), 3n), limit)
  bound

def encode.to(+src: String, +s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(src)), 0n), limit), eq: {S.encode(src) == s : String}) ->
    {E.utf8.encode(src) == Bytes.from_string(s) : Bytes.Bytes}:
  %eq : {E.utf8.encode(src) == Bytes.from_string(_) : Bytes.Bytes}
  Encode.agrees(src, limit, fit, bound)

# At an encoded scalar boundary, the decoder returns that scalar and width.
# Keeping the source and encoded prefix separate avoids unfolding the encoder
# while elaborating the result (bendlang/bend#1071). encode.append supplies es.
def encoded.scalar(+src: String, +pre: String, +c: U32, +after: String, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +es: {S.encode(src) == pre ++ S.encode(SCon{Chr{c}, after}) : String},
    +bound: N.lt(Nat.add(String.length(S.encode(src)), 3n), limit),
    +valid: S.scalar(c), tail_ok: S.scalars(after)) ->
    {decoder(U32.from_nat(String.length(pre)), E.utf8.encode(src)) ==
      (E.utf8.encode(src), R.Dc{c, U32.from_nat(String.length(S.encode(SCon{Chr{c}, SNil{}})))}) : Bytes.Bytes & R.Dc}:
  +r = S.encode(src)
  +i = U32.from_nat(String.length(pre))
  +small = bound.trim(String.length(r), limit, bound)
  +bytes = pre ++ S.encode(SCon{Chr{c}, after})
  +packed_bound = bound.transport(r, bytes, limit, es, bound)
  +packed_eq = encode.to(src, bytes, limit, fit, small, es)
  transport.encoded(i, c, U32.from_nat(String.length(S.encode(SCon{Chr{c}, SNil{}}))), E.utf8.encode(src), Bytes.from_string(bytes),
    packed_eq, width.one(U32.is_lt(c, 128), c), from_scalar(pre, c, after, limit, fit, packed_bound, valid, tail_ok))

def decoder.end(+n: U32, -a: Array<U32>) ->
    {decoder(n, Bytes.Bytes{n, a}) == (Bytes.Bytes{n, a}, R.DEnd{}) : Bytes.Bytes & R.Dc}:
  Equal.cong(Array<U32> & R.Dc, Bytes.Bytes & R.Dc, x => decoder.fin(n, x), R.dec(a, n, n), (a, R.DEnd{}),
    Cursor.out_of_bounds(a, n, n, Arith.not.lt(n, n, Arith.u32.le(n, n, N.le_refl(U32.to_nat(n))))))

def encoded.end(+s: String, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit)) ->
    {decoder(U32.from_nat(String.length(S.encode(s))), E.utf8.encode(s)) ==
      (E.utf8.encode(s), R.DEnd{}) : Bytes.Bytes & R.Dc}:
  +bytes = S.encode(s)
  +len = String.length(bytes)
  +k = U32.from_nat(len)
  +n = Local.count(bytes, 0)
  +small = N.lt_of_le_of_lt(len, Nat.add(len, 3n), limit, N.le_add_right(len, 3n), bound)
  +ek = L.u32_to_from_nat(len, N.lt_of_lt_of_le(len, limit, L.pow2(32n), small, fit))
  +en = Packed.canonical_length(bytes, limit, bound, fit)
  +at = L.u32_to_nat_inj(n, k, Equal.trans(Nat, U32.to_nat(n), len, U32.to_nat(k), en, Equal.sym(Nat, U32.to_nat(k), len, ek)))
  +t = Packed.from_string(bytes)
  %Equal.sym(Bytes.Bytes, E.utf8.encode(s), Bytes.from_string(bytes), Encode.agrees(s, limit, fit, bound.trim(len, limit, bound))) :
    {decoder(k, _) == (_, R.DEnd{}) : Bytes.Bytes & R.Dc}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(bytes), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(bytes)) :
    {decoder(k, _) == (_, R.DEnd{}) : Bytes.Bytes & R.Dc}
  %at : {decoder(_, Bytes.Bytes{n, Tree.reify(U32, t)}) == (Bytes.Bytes{n, Tree.reify(U32, t)}, R.DEnd{}) : Bytes.Bytes & R.Dc}
  decoder.end(n, Tree.reify(U32, t))

def take.prefix(+pre: String, +tail: String) -> {String.take(pre ++ tail, String.length(pre)) == pre : String}:
  match pre:
    case SNil{}:
      match tail:
        case SNil{}:
          {==}
        case SCon{_, _}:
          {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, x => SCon{c, x}, String.take(t ++ tail, String.length(t)), t, take.prefix(t, tail))

def offset.at(+src: String, +pre: String, +tail: String, +p: U32,
    whole: {src == pre ++ tail : String}, place: {U32.to_nat(p) == String.length(pre) : Nat}) ->
    {Capture.offset(src, p) == U32.from_nat(String.length(S.encode(pre))) : U32}:
  %Equal.sym(String, src, pre ++ tail, whole) :
    {Capture.offset(_, p) == U32.from_nat(String.length(S.encode(pre))) : U32}
  %Equal.sym(Nat, U32.to_nat(p), String.length(pre), place) :
    {U32.from_nat(String.length(S.encode(String.take(pre ++ tail, _)))) == U32.from_nat(String.length(S.encode(pre))) : U32}
  Equal.cong(String, U32, x => U32.from_nat(String.length(S.encode(x))), String.take(pre ++ tail, String.length(pre)), pre, take.prefix(pre, tail))

def width.nat(+c: U32, +limit: Nat, +fits: N.le(limit, L.pow2(32n)),
    bound: N.lt(String.length(S.encode(SCon{Chr{c}, SNil{}})), limit)) ->
    {U32.to_nat(R.u8w(c)) == String.length(S.encode(SCon{Chr{c}, SNil{}})) : Nat}:
  +len = String.length(S.encode(SCon{Chr{c}, SNil{}}))
  %Equal.sym(U32, R.u8w(c), U32.from_nat(len), width.one(U32.is_lt(c, 128), c)) : {U32.to_nat(_) == len : Nat}
  L.u32_to_from_nat(len, N.lt_of_lt_of_le(len, limit, L.pow2(32n), bound, fits))

def offset.add(+i: U32, +w: U32, +j: U32, +a: Nat, +b: Nat, +limit: Nat, +cap: Nat,
    same: {cap == L.pow2(32n) : Nat}, fit: N.le(limit, cap),
    +ei: {U32.to_nat(i) == a : Nat}, +ew: {U32.to_nat(w) == b : Nat},
    ej: {U32.to_nat(j) == Nat.add(a, b) : Nat}, bound: N.lt(Nat.add(a, b), limit)) -> {U32.add(i, w) == j : U32}:
  +ok : N.lt(Nat.add(U32.to_nat(i), U32.to_nat(w)), cap) = (
    %Equal.sym(Nat, U32.to_nat(i), a, ei) : N.lt(Nat.add(_, U32.to_nat(w)), cap)
    %Equal.sym(Nat, U32.to_nat(w), b, ew) : N.lt(Nat.add(a, _), cap)
    N.lt_of_lt_of_le(Nat.add(a, b), limit, cap, bound, fit))
  +sum = Equal.trans(Nat, Nat.add(U32.to_nat(i), U32.to_nat(w)), Nat.add(a, U32.to_nat(w)), Nat.add(a, b),
    Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(w)), U32.to_nat(i), a, ei),
    Equal.cong(Nat, Nat, x => Nat.add(a, x), U32.to_nat(w), b, ew))
  +lhs = Equal.trans(Nat, U32.to_nat(U32.add(i, w)), Nat.add(U32.to_nat(i), U32.to_nat(w)), Nat.add(a, b),
    Arith.add.bounded(i, w, cap, same, ok), sum)
  L.u32_to_nat_inj(U32.add(i, w), j, Equal.trans(Nat, U32.to_nat(U32.add(i, w)), Nat.add(a, b), U32.to_nat(j),
    lhs, Equal.sym(Nat, U32.to_nat(j), Nat.add(a, b), ej)))

def offset.next(+pre: String, +c: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}})), limit)) ->
    {U32.add(U32.from_nat(String.length(S.encode(pre))), R.u8w(c)) ==
      U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))) : U32}:
  +a = S.encode(pre)
  +b = S.encode(SCon{Chr{c}, SNil{}})
  +p = String.length(a)
  +w = String.length(b)
  +total = String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))
  +sum = Equal.trans(Nat, total, String.length(a ++ b), Nat.add(p, w),
    Equal.cong(String, Nat, String.length, S.encode(pre ++ SCon{Chr{c}, SNil{}}), a ++ b, encode.append(pre, SCon{Chr{c}, SNil{}})),
    Packed.length_append(a, b))
  +small : N.lt(Nat.add(p, w), limit) = (%sum : N.lt(_, limit); bound)
  +hp = N.lt_of_le_of_lt(p, Nat.add(p, w), limit, N.le_add_right(p, w), small)
  +hw = N.lt_of_le_of_lt(w, Nat.add(p, w), limit, Packed.le_add_left(w, p), small)
  +i = U32.from_nat(p)
  +j = U32.from_nat(total)
  +eqi = L.u32_to_from_nat(p, N.lt_of_lt_of_le(p, limit, L.pow2(32n), hp, fit))
  +eqj = Equal.trans(Nat, U32.to_nat(j), total, Nat.add(p, w),
    L.u32_to_from_nat(total, N.lt_of_lt_of_le(total, limit, L.pow2(32n), bound, fit)), sum)
  offset.add(i, R.u8w(c), j, p, w, limit, L.pow2(32n), {==}, fit, eqi, width.nat(c, limit, fit, hw), eqj, small)
