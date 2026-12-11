import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-hit-proof.bend as TextHit
import ../bytes/search-proof.bend as Text
import ./multipart.bend as Mp
import ./encode-frame-proof.bend as Enc
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-split-proof.bend as Split
import ./packed-search-extend-proof.bend as Find
import ./packed-suffix-extend-proof.bend as Suffix
import ./chunk-budget-proof.bend as Limits
import ./chunk-sim-proof.bend as Sim
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-hit-proof.bend as Hit
import ./chunk-miss-proof.bend as Miss
import ./chunk-aligned-proof.bend as Aligned
import ./chunk-headers-proof.bend as Header
import ./delimiter-action-proof.bend as Action
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-width-proof.bend as Width
import ./step-rank-proof.bend as Rank
import ./keep-proof.bend as Keep
import ./keep-shift-proof.bend as KeepShift
import ./pause-search-proof.bend as Search
import ./collect-frame-proof.bend as Empty
import ./decode-all-proof.bend as Lead

def stable_hit(+cfg: Sim.Config, +v: Bytes.View, +x: Bytes.View, +p: U32, +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)),
    +old: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{p}) : B.Bytes & Maybe<&2, U32>}) ->
    {B.find(Bytes.wire(Bytes.append(v, x)), Sim.delimiter(cfg)) == (Bytes.wire(Bytes.append(v, x)), Some{p}) : B.Bytes & Maybe<&2, U32>}:
  +d = Sim.delimiter(cfg)
  +bound = Sim.width_of_bound(cfg)
  +fit = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
  Find.stable(v, x, p, d, bound, wide, room, cv, cx, TextHit.hit_fits(d, Bytes.observe(v), U32.to_nat(p),
    Find.seek_hit(v, d, p, old, Find.seek(v, d, bound, cv, fit, wide, needle))), needle, old)

def present(m: Maybe<&2, U32>) -> Type:
  match m:
    case None{}: Empty
    case Some{k}: Unit

def result(r: B.Bytes & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (bytes, index) = r
  index

def hit_not_miss(+cfg: Sim.Config, +v: Bytes.View, +p: U32,
    hit: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{p}) : B.Bytes & Maybe<&2, U32>}, miss: Aligned.Missing(cfg, v)) -> Empty:
  -term = B.find(Bytes.wire(v), Sim.delimiter(cfg))
  -a : B.Bytes & Maybe<&2, U32> = (Bytes.wire(v), Some{p})
  -b : B.Bytes & Maybe<&2, U32> = (Bytes.wire(v), None{})
  %Equal.cong(B.Bytes & Maybe<&2, U32>, Maybe<&2, U32>, result, a, b,
    Equal.trans(B.Bytes & Maybe<&2, U32>, a, term, b, Equal.sym(B.Bytes & Maybe<&2, U32>, term, a, hit), miss)) : present(_)
  Unit{}

def payload(+cfg: Sim.Config, +before: Bool, +v: Bytes.View, +x: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)), inside: N.le(U32.to_nat(p), Bytes.count(v))) ->
    {Enc.parts(Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
      Enc.parts(Prefix.added(before, ps, Slice.slice(Bytes.append(v, x), 0, p))) : List<&1, Mp.Part>}:
  +a = Slice.slice(v, 0, p)
  +b = Slice.slice(Bytes.append(v, x), 0, p)
  Prefix.same_added(before, ps, a, b, Equal.sym(B.Bytes, Bytes.wire(b), Bytes.wire(a), Split.prefix_stable(v, x, p, Sim.width_of_bound(cfg), cv, cx, wide, room, inside)))

def missing(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), big_clean: Bytes.Canonical(Bytes.append(v, x)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), +fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +clean: Parts.Clean(ps), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), +positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), +width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))), +none: Aligned.Missing(cfg, v)) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  +bound = Sim.width_of_bound(cfg)
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +big = Bytes.append(v, x)
  +k = U32.sub(w, 1)
  +p = Keep.cut(v, k)
  +vr = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
  +inside = Keep.cut_le(v, k)
  +n = Bytes.count(big)
  +sz : {String.length(d) == 1n+U32.to_nat(k) : Nat} = (
    %width : {_ == 1n+U32.to_nat(k) : Nat}
    Width.sub(w, positive))
  cut : Aligned.Cut(cfg, big, p) = KeepShift.shifted(v, x, k, bound, wide, room, Bytes.facts(v, x, bound, cv, cx, room, wide))
  Aligned.resume(cfg, f, g, before, v, x, p, ps, cv, cx, big_clean, wide, room, fuel, fit, clean, gl, credit, positive, needle, width, inside, longer,
    unused => cut, Search.missed(v, x, d, k, bound, cv, cx, wide, room, sz, Header.seek_none(v, d, none, Find.seek(v, d, bound, cv, vr, wide, needle))),
    Miss.stopped(cfg, f, before, v, ps, cv, vr, wide, clean, Parts.nested_room(Parts.size(ps), n, bound, fit), none),
    payload(cfg, before, v, x, p, ps, cv, cx, wide, room, inside))

def sync_hit(+d: String, +bound: Nat, +v: Bytes.View, +p: U32, +cv: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), needle: N.lt(String.length(d), bound),
    hit: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{p}) : B.Bytes & Maybe<&2, U32>}) -> Search.Synced(v, d, p):
  observed : {Text.seek(Bytes.observe(v), d, 0n) == Some{U32.to_nat(p)} : Maybe<&2, Nat>} =
    Find.seek_hit(v, d, p, hit, Find.seek(v, d, bound, cv, room, wide, needle))
  facts : Slice.DropFacts(v, p) = Slice.drop_facts(v, p, bound, cv, room, wide)
  Search.held_text(v, d, p, observed, facts)

def blocked_cut(+cfg: Sim.Config, +v: Bytes.View, +p: U32,
    hit: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{p}) : B.Bytes & Maybe<&2, U32>},
    miss: Aligned.Missing(cfg, v)) -> Aligned.Cut(cfg, v, p):
  Empty.absurd(Aligned.Cut(cfg, v, p), hit_not_miss(cfg, v, p, hit, miss))

def held(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +big_clean: Bytes.Canonical(Bytes.append(v, x)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), +fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +clean: Parts.Clean(ps), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +inside: N.le(U32.to_nat(p), Bytes.count(v)), +longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    +hit: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{p}) : B.Bytes & Maybe<&2, U32>},
    pending: {Suffix.kind(v, p, Sim.word_width(cfg)) == Action.code(Action.RetainCandidate{}) : U32}) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  +bound = Sim.width_of_bound(cfg)
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +big = Bytes.append(v, x)
  vf = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
  bf = Lead.bound3(Bytes.count(big), bound, fuel)
  vfit = Limits.slim_pending(ps, v, big, bound, longer, fit)
  +grown = stable_hit(cfg, v, x, p, cv, cx, wide, room, needle, hit)
  Aligned.resume(cfg, f, g, before, v, x, p, ps, cv, cx, big_clean, wide, room, fuel, fit, clean, gl, credit, positive, needle, width, inside, longer,
    miss => blocked_cut(cfg, big, p, grown, miss), sync_hit(d, bound, big, p, big_clean, bf, wide, needle, grown),
    Hit.paused(cfg, f, before, v, p, ps, cv, wide, clean, vfit, Action.branch(before, Action.RetainCandidate{}, v, p, d, w, Nil{}, bound, cv, vf, wide, inside, hit, pending)),
    payload(cfg, before, v, x, p, ps, cv, cx, wide, room, inside))
