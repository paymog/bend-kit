import Base
import ./concat-strings-proof.bend as Count
import ./csv.bend as C
import ./cursor-iteration-proof.bend as I
import ./encode-rows-proof.bend as Input
import ./needs-proof.bend as Needs
import ./parse-document-proof.bend as Parse
import ./quote-octets-proof.bend as Oct
import ./quote-split-proof.bend as Source
import ./roundtrip-model.bend as M
import ./row-next-proof.bend as Next
import ./row-place-proof.bend as Place
import ./scan-reads-proof.bend as R
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/reverse-proof.bend as Rev
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def field(q: Bool, +s: String, +tail: String, head: Oct.Octets(s), rest: Oct.Octets(tail)) -> Oct.Octets(M.field.pick(q, s, tail)):
  match q:
    case False{}: Oct.append(s, tail, head, rest)
    case True{}:
      +ts : String = SCon{Chr{34}, tail}
      Oct.cons(34, M.join("\"\"", M.chunks(s), ts), {==}, Oct.join("\"\"", M.chunks(s), ts, {==}, Oct.chunks(s, head), Oct.cons(34, tail, {==}, rest)))

def more(+lim: Nat, +xs: List<&2, String>, +tail: String, cert: Input.Fields(lim, xs), rest: Oct.Octets(tail)) -> Oct.Octets(M.fields.more(xs, tail)):
  match xs:
    case Nil{}: rest
    case Con{+x, +t}:
      (h, _, cs) = cert
      +s = M.fields.more(t, tail)
      Oct.cons(44, M.field(x, s), {==}, field(Needs.needs(x), x, s, h, more(lim, t, tail, cs, rest)))

def fields(+lim: Nat, +xs: List<&2, String>, +tail: String, cert: Input.Fields(lim, xs), rest: Oct.Octets(tail)) -> Oct.Octets(M.fields(xs, tail)):
  match xs:
    case Nil{}: rest
    case Con{SNil{}, Nil{}}: Oct.append("\"\"", tail, {==}, rest)
    case Con{SCon{Chr{+c}, +t}, Nil{}}:
      (h, _, _) = cert
      +s : String = SCon{Chr{c}, t}
      field(Needs.needs(s), s, tail, h, rest)
    case Con{+x, Con{+y, +ys}}:
      (h, _, cs) = cert
      +s = M.fields.more(y <> ys, tail)
      %Equal.sym(String, M.fields(x <> y <> ys, tail), M.field(x, s), M.fields.many(x, y, ys, tail)) : Oct.Octets(_)
      field(Needs.needs(x), x, s, h, more(lim, y <> ys, tail, cs, rest))

def octets(+lim: Nat, +rs: List<&2, List<&2, String>>, cert: Input.Rows(lim, rs)) -> Oct.Octets(M.document(rs)):
  match rs:
    case Nil{}: {==}
    case Con{+r, +rest}:
      (row, cs) = cert
      +tail = M.document(rest)
      fields(lim, r, "\r\n" ++ tail, row, Oct.append("\r\n", tail, {==}, octets(lim, rest, cs)))

def parse.packed(+len: U32, +t: T.Tree<U32>, +lim: Nat, +rs: List<&2, List<&2, String>>, +hu: N.le(lim, L.pow2(32n)),
    +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +length: {U32.to_nat(len) == String.length(M.document(rs)) : Nat},
    +cap: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +text: {Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}) == M.document(rs) : String},
    cs: Input.Rows(lim, rs), tape: R.Tape(t, len, 0, M.document(rs))) ->
    {C.parse(Bytes.Bytes{len, T.reify(U32, t)}) == Done{M.bytes(rs)} : I.Output()}:
  +n = U32.to_nat(len)
  %Equal.sym(I.Output(), C.parse(Bytes.Bytes{len, T.reify(U32, t)}), I.collect(Bytes.Bytes{len, T.reify(U32, t)}),
    I.agreement(Bytes.Bytes{len, T.reify(U32, t)})) : {_ == Done{M.bytes(rs)} : I.Output()}
  Parse.drive(rs, Nil{}, n, 0, len, t, lim, SNil{}, hu, canon, N.le_refl(n), cs, ({==}, length, text, cap), tape)

def parse(+rs: List<&2, List<&2, String>>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +room: N.lt(Nat.add(String.length(M.document(rs)), 3n), lim), +cs: Input.Rows(lim, rs)) ->
    {C.parse(Bytes.from_string(M.document(rs))) == Done{M.bytes(rs)} : I.Output()}:
  +s = M.document(rs)
  +len = Local.count(s, 0)
  +t = Packed.from_string(s)
  +length = Count.count(s, lim, hu, room)
  +cap : N.lt(Nat.add(U32.to_nat(len), 3n), lim) = (%Equal.sym(Nat, U32.to_nat(len), String.length(s), length) : N.lt(Nat.add(_, 3n), lim); room)
  +oct = octets(lim, rs, cs)
  +canon : {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool} =
    (%Packed.from_bridge(s) : {Local.canonical(_) == True{} : Bool}; Rev.canonical_from_string(s, lim, room, hu))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{len, T.reify(U32, t)}, Hub.from_string.tree(s)) : {C.parse(_) == Done{M.bytes(rs)} : I.Output()}
  parse.packed(len, t, lim, rs, hu, canon, length, cap, Source.source.text(s, lim, room, hu, oct), cs,
    R.pack(s, t, len, 0, Source.source.reads(s, lim, room, hu, oct), (%Equal.sym(Nat, U32.to_nat(len), String.length(s), length) : N.le(String.length(s), _); N.le_refl(String.length(s)))))

def roundtrip(+rs: List<&2, List<&2, String>>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +room: N.lt(Nat.add(String.length(M.document(rs)), 3n), lim), +cs: Input.Rows(lim, rs)) ->
    {C.parse(C.encode(M.bytes(rs))) == Done{M.bytes(rs)} : I.Output()}:
  %Equal.sym(Bytes.Bytes, C.encode(M.bytes(rs)), Bytes.from_string(M.document(rs)), Input.encode(rs, lim, hu, room, cs)) : {C.parse(_) == Done{M.bytes(rs)} : I.Output()}
  parse(rs, lim, hu, room, cs)
