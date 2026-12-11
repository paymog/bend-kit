import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/search-prefix-proof.bend as Prefix
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./packed-drop-append-proof.bend as Drop
import ./decode-frame-step-proof.bend as Frame

def snd_bool(p: B.Bytes & Bool) -> Bool:
  (buf, flag) = p
  flag

def dash(+a: Bytes.View, +b: Bytes.View, +flag: Bool, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), +ha: Bytes.Canonical(a),
    +fit: N.le(2n, Bytes.count(a)), +nf: N.lt(2n, bound),
    old: {B.starts_with(Bytes.wire(a), "--") == (Bytes.wire(a), flag) : B.Bytes & Bool}, joined: Bytes.Facts(a, b)) ->
    {B.starts_with(Bytes.wire(Bytes.append(a, b)), "--") == (Bytes.wire(Bytes.append(a, b)), flag) : B.Bytes & Bool}:
  (+len, (text, valid)) = joined
  +v = Bytes.append(a, b)
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  +x : String = "--"
  +sa = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  +sv : Bytes.room(Bytes.count(v), bound) = (%Equal.sym(Nat, Bytes.count(v), Nat.add(Bytes.count(a), Bytes.count(b)), len) : Bytes.room(_, bound); room)
  +lv : N.le(2n, Bytes.count(v)) = (
    %Equal.sym(Nat, Bytes.count(v), Nat.add(Bytes.count(a), Bytes.count(b)), len) : N.le(2n, _)
    N.le_trans(2n, Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), fit, N.le_add_right(Bytes.count(a), Bytes.count(b))))
  +sf : N.le(2n, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), Bytes.count(a), Bytes.visible_length(a, bound, ha, sa, wide)) : N.le(2n, _)
    fit)
  +equation = Equal.trans(B.Bytes & Bool, (Bytes.wire(a), Search.window(x, s, 0n)), B.starts_with(Bytes.wire(a), x), (Bytes.wire(a), flag),
    Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(a), x), (Bytes.wire(a), Search.window(x, s, 0n)), Find.starts(a, x, bound, ha, sa, wide, nf, fit)), old)
  %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), x), (Bytes.wire(v), Search.window(x, Bytes.observe(v), 0n)), Find.starts(v, x, bound, valid, sv, wide, nf, lv)) :
    {_ == (Bytes.wire(v), flag) : B.Bytes & Bool}
  %Equal.sym(String, Bytes.observe(v), s ++ t, text) : {(Bytes.wire(v), Search.window(x, _, 0n)) == (Bytes.wire(v), flag) : B.Bytes & Bool}
  %Equal.sym(Bool, Search.window(x, s ++ t, 0n), Search.window(x, s, 0n), Prefix.window_prefix(x, s, t, 0n, sf)) :
    {(Bytes.wire(v), _) == (Bytes.wire(v), flag) : B.Bytes & Bool}
  Equal.cong(B.Bytes & Bool, B.Bytes & Bool, pair => (Bytes.wire(v), snd_bool(pair)), (Bytes.wire(a), Search.window(x, s, 0n)), (Bytes.wire(a), flag), equation)

def line(+a: Bytes.View, +b: Bytes.View, +i: U32, +d: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(2n, bound),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    +nodash: {B.starts_with(Bytes.wire(a), "--") == (Bytes.wire(a), False{}) : B.Bytes & Bool},
    +found: {B.find(Bytes.wire(a), "\r\n") == (Bytes.wire(a), Some{i}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.step(Mp.After{}, d, dlen, Bytes.wire(Bytes.append(a, b)), out) ==
      Mp.More{Mp.Heads{}, B.append(Bytes.wire(Slice.drop(a, i)), Bytes.wire(b)), out} : Mp.Step}:
  +v = Bytes.append(a, b)
  +s = Bytes.observe(a)
  +k = U32.to_nat(i)
  +z : String = "\r\n"
  +r = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  +found_nat = Find.seek_hit(a, z, i, found, Find.seek(a, z, bound, ha, r, wide, nf))
  +ln = Bytes.visible_length(a, bound, ha, r, wide)
  +sf = Hit.hit_fits(z, s, k, found_nat)
  +fit : N.le(2n, Bytes.count(a)) = (%ln : N.le(2n, _); sf)
  span : N.le(k, Bytes.count(a)) = (
    %ln : N.le(k, _)
    N.le_trans(k, Nat.add(k, 2n), String.length(s), N.le_add_right(k, 2n), Hit.seek_bound(z, s, k, found_nat)))
  eq = Frame.after_open(v, d, dlen, i, out,
    dash(a, b, False{}, bound, wide, room, ha, fit, nf, nodash, Bytes.facts(a, b, bound, ha, hb, room, wide)),
    Find.stable(a, b, i, z, bound, wide, room, ha, hb, sf, nf, found))
  %Equal.sym(Mp.Step, Mp.step(Mp.After{}, d, dlen, Bytes.wire(v), out), Mp.More{Mp.Heads{}, Bytes.wire(Slice.drop(v, i)), out}, eq) :
    {_ == Mp.More{Mp.Heads{}, B.append(Bytes.wire(Slice.drop(a, i)), Bytes.wire(b)), out} : Mp.Step}
  %Drop.append(a, b, i, bound, wide, ha, hb, room, span) :
    {Mp.More{Mp.Heads{}, Bytes.wire(Slice.drop(v, i)), out} == Mp.More{Mp.Heads{}, _, out} : Mp.Step}
  {==}

def close(+a: Bytes.View, +b: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(2n, bound),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), fit: N.le(2n, Bytes.count(a)),
    old: {B.starts_with(Bytes.wire(a), "--") == (Bytes.wire(a), True{}) : B.Bytes & Bool}) ->
    {Mp.step(Mp.After{}, d, dlen, Bytes.wire(Bytes.append(a, b)), out) == Mp.More{Mp.End{}, B.new(0), out} : Mp.Step}:
  Frame.after_close(Bytes.append(a, b), d, dlen, out, dash(a, b, True{}, bound, wide, room, ha, fit, nf, old, Bytes.facts(a, b, bound, ha, hb, room, wide)))
