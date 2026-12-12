import Base
import ./concat-strings-proof.bend as Count
import ./csv.bend as C
import ./needs-proof.bend as Needs
import ./quote-chunks-proof.bend as Chunks
import ./quote-octets-proof.bend as Oct
import ./quote-pieces-proof.bend as Q
import ./quote-split-proof.bend as Source
import ./roundtrip-model.bend as M
import ./split-joined-proof.bend as Split
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def encoded(quote: Bool, +s: String, +acc: List<&2, String>) -> List<&2, String>:
  match quote:
    case False{}: s <> acc
    case True{}: Q.put(M.chunks(s), acc)

def split.model(+xs: List<&2, String>, +s: String, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(s), 3n), lim), +eq: {M.join("\"", xs, SNil{}) == s : String},
    valid: Chunks.Nonempty(xs), plain: Chunks.AllPlain(xs), hs: Count.OctetPieces(xs)) ->
    {Bytes.split(Bytes.from_string(s), "\"") == M.bytes.row(xs) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: Empty.absurd({Bytes.split(Bytes.from_string(s), "\"") == Nil{} : List<&1, Bytes.Bytes>}, valid)
    case Con{+x, +tail}:
      +j = M.join("\"", x <> tail, SNil{})
      %eq : {Bytes.split(Bytes.from_string(_), "\"") == M.bytes.row(x <> tail) : List<&1, Bytes.Bytes>}
      Split.joined(False{}, x, tail, lim, (%Equal.sym(String, j, s, eq) : N.lt(Nat.add(String.length(_), 3n), lim); bound), fit,
        Oct.join("\"", x <> tail, SNil{}, {==}, hs, {==}), plain)

def split(+s: String, +lim: Nat, +fit: N.le(lim, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(s), 3n), lim), hs: Oct.Octets(s)) ->
    {Bytes.split(Bytes.from_string(s), "\"") == M.bytes.row(M.chunks(s)) : List<&1, Bytes.Bytes>}:
  +xs = M.chunks(s)
  split.model(xs, s, lim, fit, bound,
    Equal.trans(String, M.join("\"", xs, SNil{}), s ++ SNil{}, s, Chunks.reconstruct(s, SNil{}), Packed.append_nil(s)),
    Chunks.nonempty(s), Chunks.plain(s), Oct.chunks(s, hs))

def picked(quote: Bool, +s: String, +acc: List<&2, String>, +len: U32, +t: T.Tree<U32>,
    +packed: {Bytes.from_string(s) == Bytes.Bytes{len, T.reify(U32, t)} : Bytes.Bytes}, split_eq: {Bytes.split(Bytes.from_string(s), "\"") == M.bytes.row(M.chunks(s)) : List<&1, Bytes.Bytes>}) ->
    {C.enc.pick(len, (T.reify(U32, t), quote), M.bytes.row(acc)) == M.bytes.row(encoded(quote, s, acc)) : List<&1, Bytes.Bytes>}:
  match quote:
    case False{}:
      Equal.cong(Bytes.Bytes, List<&1, Bytes.Bytes>, b => b <> M.bytes.row(acc), Bytes.Bytes{len, T.reify(U32, t)}, Bytes.from_string(s),
        Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{len, T.reify(U32, t)}, packed))
    case True{}:
      %packed : {C.enc.parts(Bytes.split(_, "\""), M.bytes.row(acc)) == M.bytes.row(Q.put(M.chunks(s), acc)) : List<&1, Bytes.Bytes>}
      %Equal.sym(List<&1, Bytes.Bytes>, Bytes.split(Bytes.from_string(s), "\""), M.bytes.row(M.chunks(s)), split_eq) :
        {C.enc.parts(_, M.bytes.row(acc)) == M.bytes.row(Q.put(M.chunks(s), acc)) : List<&1, Bytes.Bytes>}
      Q.put.bridge(M.chunks(s), acc)

def field(+s: String, +acc: List<&2, String>, +lim: Nat, +fit: N.le(lim, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(s), 3n), lim), +hs: Oct.Octets(s)) ->
    {C.enc.field(Bytes.from_string(s), M.bytes.row(acc)) == M.bytes.row(encoded(Needs.needs(s), s, acc)) : List<&1, Bytes.Bytes>}:
  +len = Local.count(s, 0)
  +t = Packed.from_string(s)
  -a = T.reify(U32, t)
  +n = U32.to_nat(len)
  +q = Needs.needs(s)
  -r = C.pk.kind(Bytes.peek(a, 0))
  -out = M.bytes.row(encoded(q, s, acc))
  +p = Hub.from_string.tree(s)
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{len, a}, p) : {C.enc.field(_, M.bytes.row(acc)) == out : List<&1, Bytes.Bytes>}
  %Equal.sym(Array<U32> & Bool, C.needs.go(n, r, 0), (a, q),
    (%Equal.sym(Nat, n, String.length(s), Count.count(s, lim, fit, bound)) : {C.needs.go(_, r, 0) == (a, q) : Array<U32> & Bool};
      Needs.bridge(s, t, 0, Source.source.reads(s, lim, bound, fit, hs)))) : {C.enc.pick(len, _, M.bytes.row(acc)) == out : List<&1, Bytes.Bytes>}
  picked(q, s, acc, len, t, p, split(s, lim, fit, bound, hs))

def quoted.text(+xs: List<&2, String>, +acc: List<&2, String>, +tail: String, h: Chunks.Nonempty(xs)) ->
    {Q.render(Q.put(xs, acc), tail) == Q.render(acc, SCon{Chr{34}, M.join("\"\"", xs, SCon{Chr{34}, tail})}) : String}:
  match xs:
    case Nil{}: Empty.absurd({Q.render(acc, tail) == Q.render(acc, SCon{Chr{34}, SCon{Chr{34}, tail}}) : String}, h)
    case Con{+x, +rest}: Q.put.text(x, rest, acc, tail)

def text(quote: Bool, +s: String, +acc: List<&2, String>, +tail: String) ->
    {Q.render(encoded(quote, s, acc), tail) == Q.render(acc, M.field.pick(quote, s, tail)) : String}:
  match quote:
    case False{}: {==}
    case True{}: quoted.text(M.chunks(s), acc, tail, Chunks.nonempty(s))

def quoted.rest.octets(+xs: List<&2, String>, +acc: List<&2, String>, got: Count.OctetPieces(xs), past: Count.OctetPieces(acc)) ->
    Count.OctetPieces(Q.put.rest(xs, acc)):
  match xs:
    case Nil{}: past
    case Con{+x, +rest}:
      (h, t) = got
      quoted.rest.octets(rest, x <> "\"\"" <> acc, t, (h, {==}, past))

def quoted.octets(+xs: List<&2, String>, +acc: List<&2, String>, got: Count.OctetPieces(xs), past: Count.OctetPieces(acc)) ->
    Count.OctetPieces(Q.put(xs, acc)):
  match xs:
    case Nil{}: past
    case Con{+x, +rest}:
      (h, t) = got
      ({==}, quoted.rest.octets(rest, x <> "\"" <> acc, t, (h, {==}, past)))

def octets(quote: Bool, +s: String, +acc: List<&2, String>, h: Oct.Octets(s), past: Count.OctetPieces(acc)) ->
    Count.OctetPieces(encoded(quote, s, acc)):
  match quote:
    case False{}: (h, past)
    case True{}: quoted.octets(M.chunks(s), acc, Oct.chunks(s, h), past)
