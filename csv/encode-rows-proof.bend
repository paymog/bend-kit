import Base
import ./concat-strings-proof.bend as Count
import ./csv.bend as C
import ./encode-field-proof.bend as Field
import ./needs-proof.bend as Needs
import ./quote-octets-proof.bend as Oct
import ./quote-pieces-proof.bend as Q
import ./join-proof.bend as Join
import ./roundtrip-model.bend as M
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Fields(+lim: Nat, fs: List<&2, String>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{+x, +rest}: +Sigma<Oct.Octets(x), _ => +Sigma<N.lt(Nat.add(String.length(x), 3n), lim), _ => Fields(lim, rest)>>

def Rows(+lim: Nat, rs: List<&2, List<&2, String>>) -> Data:
  match rs:
    case Nil{}: Unit
    case Con{+row, +rest}: +Sigma<Fields(lim, row), _ => Rows(lim, rest)>

def Written(-native: C.Pieces, +acc: List<&2, String>, +tail: String, +out: String) -> Type:
  &pieces: List<&2, String> -> Count.OctetPieces(pieces) &
    {native == Q.pieces(pieces) : C.Pieces} & {Q.render(pieces, tail) == Q.render(acc, out) : String}

def more.step(+s: String, +ss: List<&2, String>, +acc: List<&2, String>, +tail: String,
    selected: {C.enc.field(Bytes.from_string(s), Q.pieces("," <> acc)) == Q.pieces(Field.encoded(Needs.needs(s), s, "," <> acc)) : C.Pieces},
    got: Written(C.enc.more(M.bytes.row(ss), Q.pieces(Field.encoded(Needs.needs(s), s, "," <> acc))),
      Field.encoded(Needs.needs(s), s, "," <> acc), tail, M.fields.more(ss, tail))) ->
    Written(C.enc.more(M.bytes.row(s <> ss), Q.pieces(acc)), acc, tail, M.fields.more(s <> ss, tail)):
  (+ps, hs, actual, render) = got
  (ps, hs,
    (%Equal.sym(C.Pieces, C.enc.field(Bytes.from_string(s), Q.pieces("," <> acc)), Q.pieces(Field.encoded(Needs.needs(s), s, "," <> acc)), selected) :
      {C.enc.more(M.bytes.row(ss), _) == Q.pieces(ps) : C.Pieces}; actual),
    Equal.trans(String, Q.render(ps, tail), Q.render(Field.encoded(Needs.needs(s), s, "," <> acc), M.fields.more(ss, tail)),
      Q.render(acc, M.fields.more(s <> ss, tail)), render, Field.text(Needs.needs(s), s, "," <> acc, M.fields.more(ss, tail))))

def more(+fs: List<&2, String>, +acc: List<&2, String>, +tail: String, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    cs: Fields(lim, fs), past: Count.OctetPieces(acc)) -> Written(C.enc.more(M.bytes.row(fs), Q.pieces(acc)), acc, tail, M.fields.more(fs, tail)):
  match fs:
    case Nil{}: (acc, past, {==}, {==})
    case Con{+x, +rest}:
      (+oct, +room, next) = cs
      +selected = Field.encoded(Needs.needs(x), x, "," <> acc)
      more.step(x, rest, acc, tail, Field.field(x, "," <> acc, lim, hu, room, oct),
        more(rest, selected, tail, lim, hu, next, Field.octets(Needs.needs(x), x, "," <> acc, oct, ({==}, past))))

def nonempty.field(+s: String, +acc: List<&2, String>, +lim: Nat, +bound: N.lt(Nat.add(String.length(s), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    live: N.lt(0n, String.length(s))) ->
    {C.enc.only(Bytes.from_string(s), Q.pieces(acc)) == C.enc.field(Bytes.from_string(s), Q.pieces(acc)) : C.Pieces}:
  +n = Local.count(s, 0)
  -a = T.reify(U32, P.from_string(s))
  -b : Bytes.Bytes = Bytes.Bytes{n, a}
  +len = Count.count(s, lim, hu, bound)
  +lt : N.lt(0n, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), String.length(s), len) : N.lt(0n, _); live)
  +nz = Equal.trans(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), 0n), False{}, L.u32_is_eq_nat(n, 0), P.nat_eq_false_gt(0n, U32.to_nat(n), lt))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), b, Hub.from_string.tree(s)) : {C.enc.only(_, Q.pieces(acc)) == C.enc.field(_, Q.pieces(acc)) : C.Pieces}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, nz) : {C.enc.only.if(_, b, Q.pieces(acc)) == C.enc.field(b, Q.pieces(acc)) : C.Pieces}
  {==}

def singleton(+s: String, +acc: List<&2, String>, +tail: String, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    cs: Fields(lim, [s]), past: Count.OctetPieces(acc)) -> Written(C.enc.fields(M.bytes.row([s]), Q.pieces(acc)), acc, tail, M.fields([s], tail)):
  match s:
    case SNil{}: ("\"\"" <> acc, ({==}, past), {==}, {==})
    case SCon{Chr{+c}, +rest}:
      (+oct, +room, _) = cs
      +x : String = SCon{Chr{c}, rest}
      +q = Needs.needs(x)
      (Field.encoded(q, x, acc), Field.octets(q, x, acc, oct, past),
        Equal.trans(C.Pieces, C.enc.only(Bytes.from_string(x), Q.pieces(acc)), C.enc.field(Bytes.from_string(x), Q.pieces(acc)),
          Q.pieces(Field.encoded(q, x, acc)), nonempty.field(x, acc, lim, room, hu, {==}), Field.field(x, acc, lim, hu, room, oct)),
        Field.text(q, x, acc, tail))

def fields.first(+x: String, +y: String, +rest: List<&2, String>, +acc: List<&2, String>, +tail: String,
    selected: {C.enc.field(Bytes.from_string(x), Q.pieces(acc)) == Q.pieces(Field.encoded(Needs.needs(x), x, acc)) : C.Pieces},
    then: Written(C.enc.more(M.bytes.row(y <> rest), Q.pieces(Field.encoded(Needs.needs(x), x, acc))),
      Field.encoded(Needs.needs(x), x, acc), tail, M.fields.more(y <> rest, tail))) ->
    Written(C.enc.fields(M.bytes.row(x <> y <> rest), Q.pieces(acc)), acc, tail, M.fields(x <> y <> rest, tail)):
  (+ps, hs, actual, render) = then
  (ps, hs,
    (%Equal.sym(C.Pieces, C.enc.field(Bytes.from_string(x), Q.pieces(acc)), Q.pieces(Field.encoded(Needs.needs(x), x, acc)), selected) :
      {C.enc.more(M.bytes.row(y <> rest), _) == Q.pieces(ps) : C.Pieces}; actual),
    Equal.trans(String, Q.render(ps, tail), Q.render(Field.encoded(Needs.needs(x), x, acc), M.fields.more(y <> rest, tail)),
      Q.render(acc, M.fields(x <> y <> rest, tail)), render,
      (%Equal.sym(String, M.fields(x <> y <> rest, tail), M.field(x, M.fields.more(y <> rest, tail)), M.fields.many(x, y, rest, tail)) :
        {Q.render(Field.encoded(Needs.needs(x), x, acc), M.fields.more(y <> rest, tail)) == Q.render(acc, _) : String};
        Field.text(Needs.needs(x), x, acc, M.fields.more(y <> rest, tail)))))

def fields(+fs: List<&2, String>, +acc: List<&2, String>, +tail: String, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    cs: Fields(lim, fs), past: Count.OctetPieces(acc)) -> Written(C.enc.fields(M.bytes.row(fs), Q.pieces(acc)), acc, tail, M.fields(fs, tail)):
  match fs:
    case Nil{}: (acc, past, {==}, {==})
    case Con{+x, Nil{}}: singleton(x, acc, tail, lim, hu, cs, past)
    case Con{+x, Con{+y, +rest}}:
      (+oct, +room, next) = cs
      +ps = Field.encoded(Needs.needs(x), x, acc)
      fields.first(x, y, rest, acc, tail, Field.field(x, acc, lim, hu, room, oct), more(y <> rest, ps, tail, lim, hu, next, Field.octets(Needs.needs(x), x, acc, oct, past)))

def row.after(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, String>, +pieces: List<&2, String>,
    wire: {C.enc.fields(M.bytes.row(r), Q.pieces(acc)) == Q.pieces(pieces) : C.Pieces},
    first: {Q.render(pieces, "\r\n" ++ M.document(rs)) == Q.render(acc, M.document(r <> rs)) : String},
    later: Written(C.enc.recs(M.bytes(rs), Q.pieces("\r\n" <> pieces)), "\r\n" <> pieces, SNil{}, M.document(rs))) ->
    Written(C.enc.recs(M.bytes(r <> rs), Q.pieces(acc)), acc, SNil{}, M.document(r <> rs)):
  (+out, hs, actual, render) = later
  (out, hs,
    (%Equal.sym(C.Pieces, C.enc.fields(M.bytes.row(r), Q.pieces(acc)), Q.pieces(pieces), wire) :
      {C.enc.recs(M.bytes(rs), C.enc.add(Bytes.from_string("\r\n"), _)) == Q.pieces(out) : C.Pieces}; actual),
    Equal.trans(String, Q.render(out, SNil{}), Q.render(pieces, "\r\n" ++ M.document(rs)), Q.render(acc, M.document(r <> rs)), render, first))

def row.next(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, String>,
    first: Written(C.enc.fields(M.bytes.row(r), Q.pieces(acc)), acc, "\r\n" ++ M.document(rs), M.document(r <> rs)),
    rest: @+p: List<&2, String> -> Count.OctetPieces(p) -> Written(C.enc.recs(M.bytes(rs), Q.pieces(p)), p, SNil{}, M.document(rs))) ->
    Written(C.enc.recs(M.bytes(r <> rs), Q.pieces(acc)), acc, SNil{}, M.document(r <> rs)):
  (+pieces, hs, actual, text) = first
  row.after(r, rs, acc, pieces, actual, text, rest("\r\n" <> pieces, ({==}, hs)))

def records(+rs: List<&2, List<&2, String>>, +acc: List<&2, String>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), cs: Rows(lim, rs), past: Count.OctetPieces(acc)) ->
    Written(C.enc.recs(M.bytes(rs), Q.pieces(acc)), acc, SNil{}, M.document(rs)):
  match rs:
    case Nil{}: (acc, past, {==}, {==})
    case Con{+r, +rest}:
      (x, xs) = cs
      row.next(r, rest, acc, fields(r, acc, "\r\n" ++ M.document(rest), lim, hu, x, past),
        p => h => records(rest, p, lim, hu, xs, h))

def flatten(-native: C.Pieces, +ps: List<&2, String>, +out: String, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(out), 3n), lim), hs: Count.OctetPieces(ps),
    actual: {native == Q.pieces(ps) : C.Pieces}, +text: {Q.render(ps, SNil{}) == out : String}) ->
    {C.enc.join(native, C.Stop{}, 0) == Bytes.from_string(out) : Bytes.Bytes}:
  +rendered = Q.render(ps, SNil{})
  %Equal.sym(C.Pieces, native, Q.pieces(ps), actual) :
    {C.enc.join(_, C.Stop{}, 0) == Bytes.from_string(out) : Bytes.Bytes}
  %text : {C.enc.join(Q.pieces(ps), C.Stop{}, 0) == Bytes.from_string(_) : Bytes.Bytes}
  Join.render(ps, lim, hu, (%Equal.sym(String, rendered, out, text) : N.lt(Nat.add(String.length(_), 3n), lim); bound), hs)

def document.finish(+rs: List<&2, List<&2, String>>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(M.document(rs)), 3n), lim),
    result: Written(C.enc.recs(M.bytes(rs), C.Stop{}), Nil{}, SNil{}, M.document(rs))) ->
    {C.encode(M.bytes(rs)) == Bytes.from_string(M.document(rs)) : Bytes.Bytes}:
  (+ps, hs, actual, text) = result
  flatten(C.enc.recs(M.bytes(rs), C.Stop{}), ps, M.document(rs), lim, hu, bound, hs, actual, text)

def encode(+rs: List<&2, List<&2, String>>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(M.document(rs)), 3n), lim), cs: Rows(lim, rs)) ->
    {C.encode(M.bytes(rs)) == Bytes.from_string(M.document(rs)) : Bytes.Bytes}:
  document.finish(rs, lim, hu, bound, records(rs, Nil{}, lim, hu, cs, Unit{}))
