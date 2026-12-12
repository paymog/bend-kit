import Base
import ./roundtrip-model.bend as M
import ./quote-chunks-proof.bend as Q
import ./cut-chunks-proof.bend as Chunks
import ./cut-layout-proof.bend as Lay
import ./cut-positions-proof.bend as Pos
import ./split-pieces-proof.bend as Pieces
import ./split-scan-proof.bend as Scan
import ./scan-reads-proof.bend as Reads
import ./concat-strings-proof.bend as Count
import ../bytes/bytes.bend as L
import ../bytes/reverse-proof.bend as Rev
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListP

def flag.count.one(s: String) -> {List.length(&2, Bool, Scan.flags.one(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c}, +t}:
      Equal.cong(Nat, Nat, x => (1n+x : Nat), List.length(&2, Bool, Scan.flags.one(t)), String.length(t), flag.count.one(t))

def flag.count.two(s: String) -> {List.length(&2, Bool, Scan.flags.two(s)) == Nat.sub(String.length(s), 1n) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c}, SNil{}}: {==}
    case SCon{Chr{c}, SCon{Chr{+d}, +t}}:
      +flags = List.length(&2, Bool, Scan.flags.two(SCon{Chr{d}, t}))
      +n = String.length(t)
      Equal.cong(Nat, Nat, x => (1n+x : Nat), flags, n,
        Equal.trans(Nat, flags, Nat.sub(n, 0n), n, flag.count.two(SCon{Chr{d}, t}), N.sub_zero(n)))

def scan.count(+len: U32, +m: U32, +room: N.le(U32.to_nat(m), U32.to_nat(len)), positive: N.le(1n, U32.to_nat(m))) ->
  {U32.to_nat(U32.add(U32.sub(len, m), 1)) == 1n+Nat.sub(U32.to_nat(len), U32.to_nat(m)) : Nat}:
  +a = U32.to_nat(m)
  +b = U32.to_nat(len)
  +s = U32.sub(len, m)
  +n = Nat.sub(b, a)
  +ds = Lemmas.u32_sub_nat(len, m, room)
  +fit : N.le(1n+n, b) = (%N.add_sub_of_le(a, b, room) : N.le(1n+n, _); N.add_le_add_right(1n, a, n, positive))
  %Equal.sym(U32, U32.add(s, 1), U32.inc(s), Lemmas.u32_add_one(s)) : {U32.to_nat(_) == 1n+n : Nat}
  Equal.trans(Nat, U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), 1n+n,
    Lemmas.u32_inc_nat(s, N.lt_of_le_of_lt(1n+U32.to_nat(s), b, Lemmas.pow2(32n),
      (%Equal.sym(Nat, U32.to_nat(s), n, ds) : N.le(1n+_, b); fit), Lemmas.u32_to_nat_lt(len))),
    Equal.cong(Nat, Nat, x => (1n+x : Nat), U32.to_nat(s), n, ds))

def fuel.one(+s: String, +len: U32, e: {U32.to_nat(len) == String.length(s) : Nat}, +room: N.le(1n, U32.to_nat(len))) ->
  {U32.to_nat(U32.add(U32.sub(len, 1), 1)) == List.length(&2, Bool, Scan.flags.one(s)) : Nat}:
  +n = U32.to_nat(len)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.sub(len, 1), 1)), 1n+Nat.sub(n, 1n), List.length(&2, Bool, Scan.flags.one(s)),
    scan.count(len, 1, room, {==}),
    Equal.trans(Nat, 1n+Nat.sub(n, 1n), n, List.length(&2, Bool, Scan.flags.one(s)), N.add_sub_of_le(1n, n, room),
      Equal.trans(Nat, n, String.length(s), List.length(&2, Bool, Scan.flags.one(s)), e,
        Equal.sym(Nat, List.length(&2, Bool, Scan.flags.one(s)), String.length(s), flag.count.one(s)))))

def fuel.two(+s: String, +len: U32, e: {U32.to_nat(len) == String.length(s) : Nat}, +room: N.le(2n, U32.to_nat(len))) ->
  {U32.to_nat(U32.add(U32.sub(len, 2), 1)) == List.length(&2, Bool, Scan.flags.two(s)) : Nat}:
  +n = U32.to_nat(len)
  %Equal.sym(Nat, List.length(&2, Bool, Scan.flags.two(s)), Nat.sub(String.length(s), 1n), flag.count.two(s)) :
    {U32.to_nat(U32.add(U32.sub(len, 2), 1)) == _ : Nat}
  %e : {U32.to_nat(U32.add(U32.sub(len, 2), 1)) == Nat.sub(_, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.add(U32.sub(len, 2), 1)), 1n+Nat.sub(n, 2n), scan.count(len, 2, room, {==})) : {_ == Nat.sub(n, 1n) : Nat}
  Equal.cong(Nat, Nat, v => Nat.sub(v, 1n), 2n+Nat.sub(n, 2n), n, N.add_sub_of_le(2n, n, room))

def flags.fuel(wide: Bool, +s: String, +len: U32, eq: {U32.to_nat(len) == String.length(s) : Nat}, room: N.le(U32.to_nat(Pos.width(wide)), U32.to_nat(len))) ->
  {U32.to_nat(U32.add(U32.sub(len, Pos.width(wide)), 1)) == List.length(&2, Bool, Pos.flags(wide,s)) : Nat}:
  match wide:
    case False{}: fuel.one(s, len, eq, room)
    case True{}: fuel.two(s, len, eq, room)

def flag.proof(wide: Bool, +text: String, +t: T.Tree<U32>, +len: U32, r: P.Reads(text, t, 0), h: {U32.to_nat(len) == String.length(text) : Nat}) ->
  Scan.Flags(Pos.marker(wide), t, 0, Pos.flags(wide, text)):
  match wide:
    case False{}: Scan.one(text, t, 0, r)
    case True{}: Scan.two(text, t, len, 0, Reads.pack(text, t, len, 0, r,
      (%Equal.sym(Nat, U32.to_nat(len), String.length(text), h) : N.le(String.length(text), _); N.le_refl(String.length(text)))))

def sep.count(wide: Bool) -> {Bytes.count(Pos.marker(wide), 0) == Pos.width(wide) : U32}:
  match wide:
    case False{}: {==}
    case True{}: {==}

def sep.nonempty(wide: Bool) -> {U32.is_eq(Pos.width(wide), 0) == False{} : Bool}:
  match wide:
    case False{}: {==}
    case True{}: {==}

def live(+wide: Bool, +len: U32, room: N.le(U32.to_nat(Pos.width(wide)), U32.to_nat(len))) ->
  {Bool.or(U32.is_eq(Pos.width(wide), 0), U32.is_lt(len, Pos.width(wide))) == False{} : Bool}:
  +m = Pos.width(wide)
  %Equal.sym(Bool, U32.is_eq(m, 0), False{}, sep.nonempty(wide)) : {Bool.or(_, U32.is_lt(len, m)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(len, m), Nat.is_lt(U32.to_nat(len), U32.to_nat(m)), Lemmas.u32_is_lt_nat(len, m)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(m), U32.to_nat(len), room)

def run.loaded(+wide: Bool, +len: U32, +t: T.Tree<U32>, +f: Nat, +cuts: List<&2, U32>, -out: List<&1, Bytes.Bytes>,
  fuel: {U32.to_nat(U32.add(U32.sub(len, Pos.width(wide)), 1)) == f : Nat},
  room: N.le(U32.to_nat(Pos.width(wide)), U32.to_nat(len)),
  scan: {Bytes.split.scan(f, Bytes.at(T.reify(U32, t), Pos.marker(wide), 0), Pos.marker(wide), Pos.width(wide), 0, 0, Nil{}) ==
    (T.reify(U32, t), cuts) : Array<U32> & List<&2, U32>},
  pieces: {Bytes.split.of(cuts, Pieces.Src(len, t), len, Pos.width(wide)) == out : List<&1, Bytes.Bytes>}) ->
  {Bytes.split(Pieces.Src(len, t), Pos.marker(wide)) == out : List<&1, Bytes.Bytes>}:
  +m = Pos.width(wide)
  +sep = Pos.marker(wide)
  %Equal.sym(U32, Bytes.count(sep, 0), m, sep.count(wide)) :
    {Bytes.split.if(Bool.or(U32.is_eq(_, 0), U32.is_lt(len, _)), len, T.reify(U32, t), sep, _) == out : List<&1, Bytes.Bytes>}
  %Equal.sym(Bool, Bool.or(U32.is_eq(m, 0), U32.is_lt(len, m)), False{}, live(wide, len, room)) :
    {Bytes.split.if(_, len, T.reify(U32, t), sep, m) == out : List<&1, Bytes.Bytes>}
  %Equal.sym(Nat, U32.to_nat(U32.add(U32.sub(len, m), 1)), f, fuel) :
    {Bytes.split.run(len, m, Bytes.split.scan(_, Bytes.at(T.reify(U32, t), sep, 0), sep, m, 0, 0, Nil{})) == out : List<&1, Bytes.Bytes>}
  %Equal.sym(Array<U32> & List<&2, U32>, Bytes.split.scan(f, Bytes.at(T.reify(U32, t), sep, 0), sep, m, 0, 0, Nil{}), (T.reify(U32, t), cuts), scan) :
    {Bytes.split.run(len, m, _) == out : List<&1, Bytes.Bytes>}
  pieces

def map.pieces(+wide: Bool, +s: String, +len: U32, +t: T.Tree<U32>, +cap: Nat, repack: {Bytes.from_string(Bytes.to_string(Pieces.Src(len, t))) == Pieces.Src(len, t) : Bytes.Bytes},
  e: {cap == Lemmas.pow2(32n) : Nat}, w: Pieces.Witness(len, t, cap), text: {Bytes.to_string(Pieces.Src(len, t)) == s : String}) ->
  {Bytes.split.of(Pos.run(wide, s, 0, Nil{}), Pieces.Src(len, t), len, Pos.width(wide)) ==
    Pieces.pieces(s, Pos.run(wide, s, 0, Nil{}), len, Pos.width(wide)) : List<&1, Bytes.Bytes>}:
  +m = Pos.width(wide)
  +cuts = Pos.run(wide, s, 0, Nil{})
  %text : {Bytes.split.of(cuts, Pieces.Src(len, t), len, m) == Pieces.pieces(_, cuts, len, m) : List<&1, Bytes.Bytes>}
  Pieces.pieces.of(cuts, len, t, m, repack, cap, e, w)

def packed(+wide: Bool, +s: String, +len: U32, +t: T.Tree<U32>, +limit: Nat,
  +len_s: {U32.to_nat(len) == String.length(s) : Nat}, +room: N.le(U32.to_nat(Pos.width(wide)), U32.to_nat(len)),
  text: {Bytes.to_string(Pieces.Src(len, t)) == s : String}, reads: P.Reads(s, t, 0),
  +canon: {L.canonical(L.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: N.le(limit, Lemmas.pow2(32n))) ->
  {Bytes.split(Pieces.Src(len, t), Pos.marker(wide)) == Pieces.pieces(s, Pos.run(wide, s, 0, Nil{}), len, Pos.width(wide)) : List<&1, Bytes.Bytes>}:
  +hs = Pos.flags(wide, s)
  +m = Pos.width(wide)
  +sep = Pos.marker(wide)
  +cs = Pos.run(wide, s, 0, Nil{})
  run.loaded(wide, len, t, List.length(&2, Bool, hs), cs, Pieces.pieces(s, cs, len, m),
    flags.fuel(wide, s, len, len_s, room), room, Scan.scan(hs, sep, t, m, 0, 0, Nil{}, flag.proof(wide, s, t, len, reads, len_s)),
    map.pieces(wide, s, len, t, Lemmas.pow2(32n), H.repack(len, t, canon, limit, bound, fits), {==}, (limit, canon, bound, fits), text))

def source.text(+s: String, +limit: Nat, bound: N.lt(Nat.add(String.length(s), 3n), limit), fits: N.le(limit, Lemmas.pow2(32n)), octets: {P.mask(s) == s : String}) ->
  {Bytes.to_string(Pieces.Src(L.count(s, 0), P.from_string(s))) == s : String}:
  +len = L.count(s, 0)
  +t = P.from_string(s)
  %Equal.sym(String, Bytes.to_string(Pieces.Src(len, t)), L.to_string(L.Bytes{len, T.reify(U32, t)}), H.to_string.same(len, t)) : {_ == s : String}
  %P.from_bridge(s) : {L.to_string(_) == s : String}
  Equal.trans(String, L.to_string(L.from_string(s)), P.mask(s), s, P.canonical_roundtrip(s, limit, bound, fits), octets)

def source.reads(+s: String, +limit: Nat, bound: N.lt(Nat.add(String.length(s), 3n), limit), fits: N.le(limit, Lemmas.pow2(32n)), octets: {P.mask(s) == s : String}) ->
  P.Reads(s, P.from_string(s), 0):
  %octets : P.Reads(_, P.from_string(s), 0)
  P.canonical_reads(s, SNil{}, limit, bound, fits)

def source(+wide: Bool, +s: String, +limit: Nat, +bound: N.lt(Nat.add(String.length(s), 3n), limit), +fits: N.le(limit, Lemmas.pow2(32n)), +octets: {P.mask(s) == s : String},
  room: N.le(U32.to_nat(Pos.width(wide)), String.length(s))) ->
  {Bytes.split(Bytes.from_string(s), Pos.marker(wide)) == Pieces.pieces(s, Pos.run(wide, s, 0, Nil{}), L.count(s, 0), Pos.width(wide)) : List<&1, Bytes.Bytes>}:
  +len = L.count(s, 0)
  +t = P.from_string(s)
  +ln = Count.count(s, limit, fits, bound)
  +m = Pos.width(wide)
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Pieces.Src(len, t), H.from_string.tree(s)) :
    {Bytes.split(_, Pos.marker(wide)) == Pieces.pieces(s, Pos.run(wide, s, 0, Nil{}), len, m) : List<&1, Bytes.Bytes>}
  packed(wide, s, len, t, limit, ln, (%Equal.sym(Nat, U32.to_nat(len), String.length(s), ln) : N.le(U32.to_nat(m), _); room),
    source.text(s, limit, bound, fits, octets), source.reads(s, limit, bound, fits, octets),
    (%P.from_bridge(s) : {L.canonical(_) == True{} : Bool}; Rev.canonical_from_string(s, limit, bound, fits)),
    (%Equal.sym(Nat, U32.to_nat(len), String.length(s), ln) : N.lt(Nat.add(_, 3n), limit); bound), fits)
