import Base
import ./concat-strings-proof.bend as Count
import ./csv.bend as C
import ./quote-chunks-proof.bend as Chunks
import ./quote-octets-proof.bend as Oct
import ./quote-pieces-proof.bend as Q
import ./render-pieces-proof.bend as Render
import ./roundtrip-model.bend as M
import ./split-joined-proof.bend as Split
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def octets(+xs: List<&2, String>, +acc: List<&2, String>, hs: Count.OctetPieces(xs), past: Count.OctetPieces(acc)) -> Count.OctetPieces(Q.get.rest(xs, acc)):
  match xs:
    case Nil{}: past
    case Con{+x, +rest}:
      (h, t) = hs
      octets(rest, x <> "\"" <> acc, t, (h, {==}, past))

def get(+x: String, +xs: List<&2, String>, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(M.join("\"", x <> xs, SNil{})), 3n), lim), hs: Count.OctetPieces(x <> xs)) ->
    {C.unq.of(M.bytes.row(x <> xs)) == Bytes.from_string(M.join("\"", x <> xs, SNil{})) : Bytes.Bytes}:
  (h, t) = hs
  +r = Q.get.rest(xs, [x])
  +out = M.join("\"", x <> xs, SNil{})
  +rendered = Q.render(r, SNil{})
  +eq = Q.get.rest.text(xs, [x], SNil{})
  %Equal.sym(List<&1, Bytes.Bytes>, C.unq.go(M.bytes.row(xs), [Bytes.from_string(x)]), M.bytes.row(r), Q.get.rest.bridge(xs, [x])) :
    {Bytes.concat(List.reverse(&1, Bytes.Bytes, _)) == Bytes.from_string(out) : Bytes.Bytes}
  %eq : {Bytes.concat(List.reverse(&1, Bytes.Bytes, M.bytes.row(r))) == Bytes.from_string(_) : Bytes.Bytes}
  Render.render(r, lim, fit, (%Equal.sym(String, rendered, out, eq) : N.lt(Nat.add(String.length(_), 3n), lim); bound), octets(xs, [x], t, (h, Unit{})))

def field(+xs: List<&2, String>, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +raw: N.lt(Nat.add(String.length(M.join("\"\"", xs, SNil{})), 3n), lim),
    +out: N.lt(Nat.add(String.length(M.join("\"", xs, SNil{})), 3n), lim),
    has: Chunks.Nonempty(xs), plain: Chunks.AllPlain(xs), +hs: Count.OctetPieces(xs)) ->
    {C.field.of(True{}, Bytes.from_string(M.join("\"\"", xs, SNil{}))) == Bytes.from_string(M.join("\"", xs, SNil{})) : Bytes.Bytes}:
  match xs:
    case Nil{}: Empty.absurd({C.field.of(True{}, Bytes.from_string(SNil{})) == Bytes.from_string(SNil{}) : Bytes.Bytes}, has)
    case Con{+x, +rest}:
      +s = M.join("\"\"", x <> rest, SNil{})
      %Equal.sym(List<&1, Bytes.Bytes>, Bytes.split(Bytes.from_string(s), "\"\""), M.bytes.row(x <> rest),
        Split.joined(True{}, x, rest, lim, raw, fit, Oct.join("\"\"", x <> rest, SNil{}, {==}, hs, {==}), plain)) :
        {C.unq.of(_) == Bytes.from_string(M.join("\"", x <> rest, SNil{})) : Bytes.Bytes}
      get(x, rest, lim, fit, out, hs)

def quoted(+s: String, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +raw: N.lt(Nat.add(String.length(M.join("\"\"", M.chunks(s), SNil{})), 3n), lim),
    +out: N.lt(Nat.add(String.length(s), 3n), lim), hs: Oct.Octets(s)) ->
    {C.field.of(True{}, Bytes.from_string(M.join("\"\"", M.chunks(s), SNil{}))) == Bytes.from_string(s) : Bytes.Bytes}:
  +xs = M.chunks(s)
  +eq = Equal.trans(String, M.join("\"", xs, SNil{}), s ++ SNil{}, s, Chunks.reconstruct(s, SNil{}), Packed.append_nil(s))
  %eq : {C.field.of(True{}, Bytes.from_string(M.join("\"\"", xs, SNil{}))) == Bytes.from_string(_) : Bytes.Bytes}
  field(xs, lim, fit, raw, (%Equal.sym(String, M.join("\"", xs, SNil{}), s, eq) : N.lt(Nat.add(String.length(_), 3n), lim); out),
    Chunks.nonempty(s), Chunks.plain(s), Oct.chunks(s, hs))
