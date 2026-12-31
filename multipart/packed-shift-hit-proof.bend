import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ./packed-append-proof.bend as Bytes
import ./packed-search-extend-proof.bend as Find
import ./search-shift-proof.bend as Shift
import ./hit-span-proof.bend as Span

type Shifted<-v: Bytes.View, -r: Bytes.View, -p: U32, -d: String> is Type:
  BothMiss{full: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>},
    rest: {B.find(Bytes.wire(r), d) == (Bytes.wire(r), None{}) : B.Bytes & Maybe<&2, U32>}}
  BothHit{+i: U32, full: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{U32.add(p, i)}) : B.Bytes & Maybe<&2, U32>},
    rest: {B.find(Bytes.wire(r), d) == (Bytes.wire(r), Some{i}) : B.Bytes & Maybe<&2, U32>},
    offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat}}

def picked(m: Maybe<&2, U32>, +v: Bytes.View, +r: Bytes.View, +p: U32, +d: String, +bound: Nat, +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(r),
    +fv: Bytes.room(Bytes.count(v), bound), +fr: Bytes.room(Bytes.count(r), bound), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(d), bound),
    +actual: {B.find(Bytes.wire(r), d) == (Bytes.wire(r), m) : B.Bytes & Maybe<&2, U32>},
    aligned: {Search.seek(Bytes.observe(v), d, 0n) == Shift.shifted(U32.to_nat(p), Search.seek(Bytes.observe(r), d, 0n)) : Maybe<&2, Nat>}) ->
    Shifted<v, r, p, d>:
  match m:
    case None{}:
      +s = Bytes.observe(v)
      +tail = Bytes.observe(r)
      +a = U32.to_nat(p)
      -found = B.find(Bytes.wire(r), d)
      e = Equal.trans(Maybe<&2, Nat>, Search.seek(tail, d, 0n), Search.result(found), None{},
        Equal.sym(Maybe<&2, Nat>, Search.result(found), Search.seek(tail, d, 0n), Find.seek(r, d, bound, cr, fr, wide, nf)),
        Equal.cong(B.Bytes & Maybe<&2, U32>, Maybe<&2, Nat>, Search.result, found, (Bytes.wire(r), None{}), actual))
      BothMiss{Find.miss(v, d, bound, cv, fv, wide, nf,
        Equal.trans(Maybe<&2, Nat>, Search.seek(s, d, 0n), Shift.shifted(a, Search.seek(tail, d, 0n)), None{}, aligned,
          Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, x => Shift.shifted(a, x), Search.seek(tail, d, 0n), None{}, e))), actual}
    case Some{+i}:
      +s = Bytes.observe(v)
      +a = U32.to_nat(p)
      +j = U32.add(p, i)
      +np = Nat.add(a, U32.to_nat(i))
      +old = Find.seek_hit(r, d, i, actual, Find.seek(r, d, bound, cr, fr, wide, nf))
      +hit : {Search.seek(s, d, 0n) == Some{np} : Maybe<&2, Nat>} = (%old : {Search.seek(s, d, 0n) == Shift.shifted(a, _) : Maybe<&2, Nat>}; aligned)
      +n = Bytes.count(v)
      +dw = String.length(d)
      span : N.le(np, n) = (
        %Bytes.visible_length(v, bound, cv, fv, wide) : N.le(np, _)
        N.le_trans(np, Nat.add(np, dw), String.length(s), N.le_add_right(np, dw), Hit.seek_bound(d, s, np, hit)))
      +e = Span.add(p, i, n, bound, wide, fv, span)
      BothHit{i, Find.hit(v, d, j, bound, cv, fv, wide, nf, (%Equal.sym(Nat, U32.to_nat(j), np, e) : {Search.seek(s, d, 0n) == Some{_} : Maybe<&2, Nat>}; hit)), actual, e}

def bridge(+v: Bytes.View, r: Bytes.View, +p: U32, +d: String, +bound: Nat, cv: Bytes.Canonical(v), cr: Bytes.Canonical(r),
    fv: Bytes.room(Bytes.count(v), bound), fr: Bytes.room(Bytes.count(r), bound), wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    aligned: {Search.seek(Bytes.observe(v), d, 0n) == Shift.shifted(U32.to_nat(p), Search.seek(Bytes.observe(r), d, 0n)) : Maybe<&2, Nat>}) ->
    Shifted<v, r, p, d>:
  Bytes.View{+n, +t} = r
  picked(Hub.find_from_tree(n, t, d, 0), v, Bytes.View{n, t}, p, d, bound, cv, cr, fv, fr, wide, nf, Block.find_bridge(n, t, d), aligned)
