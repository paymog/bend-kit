import Base
import ./concat-strings-proof.bend as Count
import ./csv.bend as C
import ./field-window-proof.bend as Window
import ./quote-chunks-proof.bend as Chunks
import ./quote-octets-proof.bend as Oct
import ./roundtrip-model.bend as M
import ./scan-quoted-proof.bend as Q
import ./span-readback-proof.bend as Span
import ./unquote-roundtrip-proof.bend as Unquote
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def raw(quote: Bool, +s: String) -> String:
  match quote:
    case False{}: s
    case True{}: Q.inner(M.chunks(s))

def escaped(quote: Bool, +s: String) -> Bool:
  match quote:
    case False{}: False{}
    case True{}: Q.end.esc(False{}, Q.xs.tail(M.chunks(s)))

def chunks(+xs: List<&2, String>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +raw_room: N.lt(Nat.add(String.length(Q.inner(xs)), 3n), lim),
    +out_room: N.lt(Nat.add(String.length(M.join("\"", xs, SNil{})), 3n), lim),
    h: Chunks.Nonempty(xs), plain: Chunks.AllPlain(xs), octets: Count.OctetPieces(xs)) ->
    {C.field.of(Q.end.esc(False{}, Q.xs.tail(xs)), Bytes.from_string(Q.inner(xs))) == Bytes.from_string(M.join("\"", xs, SNil{})) : Bytes.Bytes}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}: {==}
    case Con{+x, Con{+y, +rest}}: Unquote.field(x <> y <> rest, lim, hu, raw_room, out_room, h, plain, octets)

def decode(q: Bool, +s: String, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +raw_room: N.lt(Nat.add(String.length(raw(q, s)), 3n), lim),
    +out_room: N.lt(Nat.add(String.length(s), 3n), lim), octets: Oct.Octets(s)) ->
    {C.field.of(escaped(q, s), Bytes.from_string(raw(q, s))) == Bytes.from_string(s) : Bytes.Bytes}:
  match q:
    case False{}: {==}
    case True{}:
      +xs = M.chunks(s)
      +out = M.join("\"", xs, SNil{})
      +eq = Equal.trans(String, out, s ++ SNil{}, s, Chunks.reconstruct(s, SNil{}), Packed.append_nil(s))
      %eq : {C.field.of(escaped(True{}, s), Bytes.from_string(raw(True{}, s))) == Bytes.from_string(_) : Bytes.Bytes}
      chunks(xs, lim, hu, raw_room,
        (%Equal.sym(String, out, s, eq) : N.lt(Nat.add(String.length(_), 3n), lim); out_room),
        Chunks.nonempty(s), Chunks.plain(s), Oct.chunks(s, octets))

def make(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32, +esc: Bool, +s: String, +wire: String,
    range: +Sigma<N.le(U32.to_nat(start), U32.to_nat(len)), _ => N.le(U32.to_nat(n), U32.to_nat(U32.sub(len, start)))>,
    view: {Span.Raw(len, t, start, n) == wire : String},
    dec: {C.field.of(esc, Bytes.from_string(wire)) == Bytes.from_string(s) : Bytes.Bytes}) -> Span.Field(len, t, start, n, esc, s):
  (hs, hn) = range
  (hs, hn, (%Equal.sym(String, Span.Raw(len, t, start, n), wire, view) : {C.field.of(esc, Bytes.from_string(_)) == Bytes.from_string(s) : Bytes.Bytes}; dec))

def field(+len: U32, +t: T.Tree<U32>, +start: U32, +end: U32, +pre: String, +s: String, +post: String, +q: Bool, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +raw_room: N.lt(Nat.add(String.length(raw(q, s)), 3n), lim),
    +out_room: N.lt(Nat.add(String.length(s), 3n), lim),
    octets: Oct.Octets(s), +pos: {U32.to_nat(start) == String.length(pre) : Nat},
    +finish: {U32.to_nat(end) == Nat.add(U32.to_nat(start), String.length(raw(q, s))) : Nat},
    +inside: N.le(U32.to_nat(end), U32.to_nat(len)),
    text: {Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}) == pre ++ (raw(q, s) ++ post) : String}) ->
    Span.Field(len, t, start, U32.sub(end, start), escaped(q, s), s):
  make(len, t, start, U32.sub(end, start), escaped(q, s), s, raw(q, s),
    Window.inside(start, end, len, Window.natural.end(start, end, String.length(raw(q, s)), finish), inside),
    Window.raw(len, t, start, end, pre, raw(q, s), post, text, pos, finish), decode(q, s, lim, hu, raw_room, out_room, octets))

