import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./collect-proof.bend as Collect
import ./collect-empty-proof.bend as Empty

def part(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +v: Bytes.View, tail: List<&1, Mp.Part>) -> List<&1, Mp.Part>:
  Con{Mp.Part{n, f, c, Bytes.wire(v)}, tail}

def phase(+v: Bytes.View, out: List<&1, Mp.Item>) -> List<&1, Mp.Item>:
  Mp.emit(U32.is_eq(Slice.width_of(v), 0), Bytes.wire(v), out)

def emitted(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +body: Bytes.View, +x: Bytes.View, +bound: Nat,
    -tail: List<&1, Mp.Part>, -out: List<&1, Mp.Item>, cb: Bytes.Canonical(body), cx: Bytes.Canonical(x), fb: Bytes.room(Bytes.count(body), bound),
    fx: Bytes.room(Bytes.count(x), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.collect(phase(x, out), part(n, f, c, body, tail)) == Mp.collect(Con{Mp.Body{Bytes.wire(x)}, out}, part(n, f, c, body, tail)) : List<&1, Mp.Part>}:
  Empty.after_emit(U32.is_eq(Slice.width_of(x), 0), x, body, n, f, c, tail, out, bound, cx, cb, fx, fb, wide, {==})

def fuse_with(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +body: Bytes.View, +p: Bytes.View, +r: Bytes.View, +all: Bytes.View,
    -tail: List<&1, Mp.Part>, -out: List<&1, Mp.Item>, +bound: Nat,
    +cb: Bytes.Canonical(body), +cp: Bytes.Canonical(p), +cr: Bytes.Canonical(r), ca: Bytes.Canonical(all),
    +fb: Bytes.room(Bytes.count(body), bound), +fp: Bytes.room(Bytes.count(p), bound), fr: Bytes.room(Bytes.count(r), bound), fa: Bytes.room(Bytes.count(all), bound),
    +wide: N.le(bound, L.pow2(32n)), +fit: Bytes.room(Nat.add(Bytes.count(body), Nat.add(Bytes.count(p), Bytes.count(r))), bound),
    joined: {B.append(Bytes.wire(p), Bytes.wire(r)) == Bytes.wire(all) : B.Bytes}, added: Bytes.Facts(body, p)) ->
    {Mp.collect(phase(p, phase(r, out)), part(n, f, c, body, tail)) == Mp.collect(phase(all, out), part(n, f, c, body, tail)) : List<&1, Mp.Part>}:
  (len, (text, canon)) = added
  +bp = Bytes.append(body, p)
  -ps = part(n, f, c, body, tail)
  +total = Nat.add(Bytes.count(body), Nat.add(Bytes.count(p), Bytes.count(r)))
  +bp_room : Bytes.room(Bytes.count(bp), bound) = (
    %Equal.sym(Nat, Bytes.count(bp), Nat.add(Bytes.count(body), Bytes.count(p)), len) : Bytes.room(_, bound)
    Bytes.room_le(Nat.add(Bytes.count(body), Bytes.count(p)), total, bound,
      N.add_le_add_left(Bytes.count(p), Nat.add(Bytes.count(p), Bytes.count(r)), Bytes.count(body), N.le_add_right(Bytes.count(p), Bytes.count(r))), fit))
  %Equal.sym(List<&1, Mp.Part>, Mp.collect(phase(p, phase(r, out)), ps), Mp.collect(Con{Mp.Body{Bytes.wire(p)}, phase(r, out)}, ps),
    emitted(n, f, c, body, p, bound, tail, phase(r, out), cb, cp, fb, fp, wide)) : {_ == Mp.collect(phase(all, out), ps) : List<&1, Mp.Part>}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(body), Bytes.wire(p)), Bytes.wire(bp), Bytes.bridge(body, p)) :
    {Mp.collect(phase(r, out), Con{Mp.Part{n, f, c, _}, tail}) == Mp.collect(phase(all, out), ps) : List<&1, Mp.Part>}
  %Equal.sym(List<&1, Mp.Part>, Mp.collect(phase(r, out), part(n, f, c, bp, tail)), Mp.collect(Con{Mp.Body{Bytes.wire(r)}, out}, part(n, f, c, bp, tail)),
    emitted(n, f, c, bp, r, bound, tail, out, canon, cr, bp_room, fr, wide)) : {_ == Mp.collect(phase(all, out), ps) : List<&1, Mp.Part>}
  %Bytes.bridge(body, p) :
    {Mp.collect(out, Con{Mp.Part{n, f, c, B.append(_, Bytes.wire(r))}, tail}) == Mp.collect(phase(all, out), ps) : List<&1, Mp.Part>}
  %Equal.sym(List<&1, Mp.Part>, Mp.collect(phase(all, out), ps), Mp.collect(Con{Mp.Body{Bytes.wire(all)}, out}, ps),
    emitted(n, f, c, body, all, bound, tail, out, cb, ca, fb, fa, wide)) : {Mp.collect(Con{Mp.Body{Bytes.wire(p)}, Con{Mp.Body{Bytes.wire(r)}, out}}, ps) == _ : List<&1, Mp.Part>}
  %joined : {Mp.collect(Con{Mp.Body{Bytes.wire(p)}, Con{Mp.Body{Bytes.wire(r)}, out}}, ps) == Mp.collect(Con{Mp.Body{_}, out}, ps) : List<&1, Mp.Part>}
  Collect.fuse(n, f, c, body, p, r, tail, out, bound, wide, cb, cp, cr, fit)
