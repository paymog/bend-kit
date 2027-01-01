import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/copy-model.bend as Copy
import ../bytes/search-resume-proof.bend as Resume
import ./search-index-proof.bend as Index
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-search-extend-proof.bend as Find

def weaken(+x: Nat, +y: Nat, r: Maybe<&2, Nat>, xy: N.le(x, y), old: Index.Lower(y, r)) -> Index.Lower(x, r):
  match r:
    case None{}: Unit{}
    case Some{+j}: N.le_trans(x, y, j, xy, old)

def late(+prefix: String, +tail: String, +cap: Nat,
    +big: N.lt(Nat.add(3n, cap), String.length(prefix)),
    missed: {Search.seek(prefix, "\r\n\r\n", 0n) == None{} : Maybe<&2, Nat>}) ->
    Index.Lower(1n+cap, Search.seek(prefix ++ tail, "\r\n\r\n", 0n)):
  +n = String.length(prefix)
  +start = Nat.sub(n, 3n)
  +s = prefix ++ tail
  +k : String = "\r\n\r\n"
  +bound : N.le(1n+cap, start) = Copy.le_sub_of_add_le(3n, 1n+cap, n, N.succ_le_of_lt(3n+cap, n, big))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, k, 0n), Search.seek(s, k, start), Resume.resume(3n, k, prefix, tail, {==}, missed)) : Index.Lower(1n+cap, _)
  weaken(1n+cap, start, Search.seek(s, k, start), bound, Index.lower(k, s, start))

def too_big(+cap: U32, +n: U32, h: N.lt(U32.to_nat(cap), U32.to_nat(n))) ->
    {U32.is_lt(cap, n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(cap, n), Nat.is_lt(U32.to_nat(cap), U32.to_nat(n)), L.u32_is_lt_nat(cap, n)) : {_ == True{} : Bool}
  h

def reject_head(hit: Maybe<&2, U32>, +v: Bytes.View, +cap: U32, +pending_cap: U32, -out: List<&1, Mp.Item>,
    actual: {Mp.MAX_HEAD() == cap : U32}, limit: {U32.add(Mp.MAX_HEAD(), 3) == pending_cap : U32},
    oversized: N.lt(U32.to_nat(pending_cap), Bytes.count(v)), too_late: Index.Lower(1n+U32.to_nat(cap), Search.position(hit))) ->
    {Mp.heads.found((Bytes.wire(v), hit), out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}:
  match hit:
    case None{}:
      Bytes.View{+n, +t} = v
      %Equal.sym(U32, U32.add(Mp.MAX_HEAD(), 3), pending_cap, limit) :
        {Mp.wait.if(U32.is_lt(_, n), Mp.Heads{}, Bytes.wire(Bytes.View{n, t}), out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}
      %Equal.sym(Bool, U32.is_lt(pending_cap, n), True{}, too_big(pending_cap, n, oversized)) :
        {Mp.wait.if(_, Mp.Heads{}, Bytes.wire(Bytes.View{n, t}), out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}
      {==}
    case Some{+j}:
      +h = N.lt_of_lt_of_le(U32.to_nat(cap), 1n+U32.to_nat(cap), U32.to_nat(j), N.lt_succ_self(U32.to_nat(cap)), too_late)
      %Equal.sym(U32, Mp.MAX_HEAD(), cap, actual) :
        {Mp.heads.checked(U32.is_lt(_, j), Bytes.wire(v), j, out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}
      %Equal.sym(Bool, U32.is_lt(cap, j), True{}, too_big(cap, j, h)) :
        {Mp.heads.checked(_, Bytes.wire(v), j, out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}
      {==}

def packed(+v: Bytes.View, +d: String, +dlen: U32, +cap: U32, +pending_cap: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), nf: N.lt(4n, bound),
    actual: {Mp.MAX_HEAD() == cap : U32}, limit: {U32.add(Mp.MAX_HEAD(), 3) == pending_cap : U32},
    oversized: N.lt(U32.to_nat(pending_cap), Bytes.count(v)),
    too_late: Index.Lower(1n+U32.to_nat(cap), Search.seek(Bytes.observe(v), "\r\n\r\n", 0n))) ->
    {Mp.step(Mp.Heads{}, d, dlen, Bytes.wire(v), out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}:
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  +needle : String = "\r\n\r\n"
  +r = Hub.find_from_tree(n, t, needle, 0)
  +e = Block.find_bridge(n, t, needle)
  -f = B.find(Bytes.wire(p), needle)
  +r_eq = Equal.cong(B.Bytes & Maybe<&2, U32>, Maybe<&2, Nat>, Search.result, f, (Bytes.wire(p), r), e)
  +see = Find.seek(p, needle, bound, valid, room, wide, nf)
  +nat_eq = Equal.trans(Maybe<&2, Nat>, Search.position(r), Search.result(f), Search.seek(Bytes.observe(p), needle, 0n),
    Equal.sym(Maybe<&2, Nat>, Search.result(f), Search.position(r), r_eq), see)
  lower : Index.Lower(1n+U32.to_nat(cap), Search.position(r)) =
    (%Equal.sym(Maybe<&2, Nat>, Search.position(r), Search.seek(Bytes.observe(p), needle, 0n), nat_eq) : Index.Lower(1n+U32.to_nat(cap), _); too_late)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, f, (Bytes.wire(p), r), e) :
    {Mp.heads.found(_, out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}
  reject_head(r, p, cap, pending_cap, out, actual, limit, oversized, lower)

def over_grows(+a: Bytes.View, +b: Bytes.View, +d: String, +dlen: U32, +cap: U32, +pending_cap: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    old: Bytes.Canonical(a), old_fit: Bytes.room(Bytes.count(a), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(4n, bound),
    +actual: {Mp.MAX_HEAD() == cap : U32}, +limit: {U32.add(Mp.MAX_HEAD(), 3) == pending_cap : U32},
    delta: {U32.to_nat(pending_cap) == 3n+U32.to_nat(cap) : Nat}, +oversized: N.lt(U32.to_nat(pending_cap), Bytes.count(a)),
    missed: {Search.seek(Bytes.observe(a), "\r\n\r\n", 0n) == None{} : Maybe<&2, Nat>},
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), joined: Bytes.Facts(a, b)) ->
    {Mp.step(Mp.Heads{}, d, dlen, Bytes.wire(Bytes.append(a, b)), out) == Mp.Bad{"multipart: header block or boundary line too long"} : Mp.Step}:
  (+len, (see, clean)) = joined
  +v = Bytes.append(a, b)
  +lo = Bytes.count(a)
  +hi = Bytes.count(v)
  +n = U32.to_nat(pending_cap)
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  +le : N.le(lo, hi) = (%Equal.sym(Nat, hi, Nat.add(lo, Bytes.count(b)), len) : N.le(lo, _); N.le_add_right(lo, Bytes.count(b)))
  over : N.lt(3n+U32.to_nat(cap), String.length(s)) = (
    %Equal.sym(Nat, String.length(s), lo, Bytes.visible_length(a, bound, old, old_fit, wide)) : N.lt(3n+U32.to_nat(cap), _)
    %delta : N.lt(_, lo)
    oversized)
  late_hit : Index.Lower(1n+U32.to_nat(cap), Search.seek(Bytes.observe(v), "\r\n\r\n", 0n)) = (
    %Equal.sym(String, Bytes.observe(v), s ++ t, see) : Index.Lower(1n+U32.to_nat(cap), Search.seek(_, "\r\n\r\n", 0n))
    late(s, t, U32.to_nat(cap), over, missed))
  packed(v, d, dlen, cap, pending_cap, out, bound, clean,
    (%Equal.sym(Nat, hi, Nat.add(lo, Bytes.count(b)), len) : Bytes.room(_, bound); room), wide, nf, actual, limit,
    N.lt_of_lt_of_le(n, lo, hi, oversized, le), late_hit)
