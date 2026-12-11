import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-pause-proof.bend as Pause
import ./chunk-hit-proof.bend as Hit
import ./chunk-miss-proof.bend as Miss
import ./chunk-aligned-hit-proof.bend as Found
import ./chunk-budget-proof.bend as Limits
import ./chunk-sim-proof.bend as Sim
import ./chunk-end-proof.bend as End
import ./delimiter-extend-proof.bend as Delim
import ./keep-proof.bend as Keep
import ./pause-search-proof.bend as Search
import ./packed-shift-hit-proof.bend as Shifted
import ./frame-fuel-proof.bend as Frame
import ./step-rank-proof.bend as Rank
import ./collect-frame-proof.bend as Empty

import ./decode-all-proof.bend as Lead
def Missing(+cfg: Sim.Config, +v: Bytes.View) -> Data:
  {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>}

def Cut(+cfg: Sim.Config, +v: Bytes.View, +p: U32) -> Type:
  +k = U32.sub(Sim.word_width(cfg), 1)
  {U32.to_nat(Keep.cut(v, k)) == Nat.add(U32.to_nat(p), U32.to_nat(Keep.cut(Slice.drop(v, p), k))) : Nat}

def aligned(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    miss_cut: Missing(cfg, v) -> Cut(cfg, v, p), moved_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))),
    moved_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    h: Shifted.Shifted<v, Slice.drop(v, p), p, Sim.delimiter(cfg)>) -> Found.Goal(cfg, f, g, before, v, p, ps):
  match h:
    case Shifted.BothMiss{+full, short}:
      Miss.compare(cfg, f, g, before, v, p, ps, cv, wide, clean, fit, moved_clean, moved_fit, full, short, miss_cut(full))
    case Shifted.BothHit{+i, full, short, offset}:
      Found.found(cfg, f, g, before, v, p, i, ps, cv, Hit.drop_clean(v, p, Sim.width_of_bound(cfg), cv, room, wide), wide, room,
        clean, moved_clean, fit, moved_fit, hf, hg, credit, positive, needle, width, offset, short, full)

def with_moved(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    miss_cut: Missing(cfg, v) -> Cut(cfg, v, p), h: Shifted.Shifted<v, Slice.drop(v, p), p, Sim.delimiter(cfg)>,
    moved: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))) &
      Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg))) -> Found.Goal(cfg, f, g, before, v, p, ps):
  (c, bound) = moved
  aligned(cfg, f, g, before, v, p, ps, cv, wide, room, clean, fit, hf, hg, credit, positive, needle, width, miss_cut, c, bound, h)

def shifted(fuel: Nat, +cfg: Sim.Config, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    +clean: Parts.Clean(ps), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    hf: N.lt(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), fuel), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +inside: N.le(U32.to_nat(p), Bytes.count(v)), miss_cut: Missing(cfg, v) -> Cut(cfg, v, p), sync: Search.Synced(v, Sim.delimiter(cfg), p),
    moved: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))) &
      Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg))) ->
    {Sim.parse(cfg, fuel, Delim.prefix_case(before), Slice.drop(v, p), Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
      Sim.parse(cfg, 1n+g, Delim.prefix_case(before), v, ps) : Chunks.State()}:
  match fuel:
    case 0n:
      Empty.absurd({Sim.parse(cfg, 0n, Delim.prefix_case(before), Slice.drop(v, p), Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
        Sim.parse(cfg, 1n+g, Delim.prefix_case(before), v, ps) : Chunks.State()}, N.lt_zero(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)))(hf))
    case 1n+ +f:
      with_moved(cfg, f, g, before, v, p, ps, cv, wide, room, clean, fit,
        N.le_of_lt_succ(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f, hf), hg, credit, positive, needle, width, miss_cut,
        Search.aligned(v, Sim.delimiter(cfg), p, Sim.width_of_bound(cfg), cv, room, wide, needle, sync), moved)

def same_parts(+cfg: Sim.Config, +f: Nat, +st: Mp.Stage, +v: Bytes.View, +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>,
    parts: {Enc.parts(ps) == Enc.parts(qs) : List<&1, Mp.Part>}) ->
    {Sim.parse(cfg, f, st, v, ps) == Sim.parse(cfg, f, st, v, qs) : Chunks.State()}:
  Sim.SimConfig{+d, +w, bound, wide, needle, four, width, credit} = cfg
  Equal.cong(List<&1, Mp.Part>, Chunks.State(), acc => Mp.chunks.fed(Mp.go(f, d, w, Mp.More{st, Bytes.wire(v), Nil{}}), acc), Enc.parts(ps), Enc.parts(qs), parts)

def resume(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +big_clean: Bytes.Canonical(Bytes.append(v, x)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), +fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +clean: Parts.Clean(ps), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +inside: N.le(U32.to_nat(p), Bytes.count(v)), longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    miss_cut: Missing(cfg, Bytes.append(v, x)) -> Cut(cfg, Bytes.append(v, x), p),
    sync: Search.Synced(Bytes.append(v, x), Sim.delimiter(cfg), p),
    old: {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), v, ps) ==
      Pause.state(cfg, Delim.prefix_case(before), Slice.drop(v, p), Prefix.added(before, ps, Slice.slice(v, 0, p))) : Chunks.State()},
    parts: {Enc.parts(Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
      Enc.parts(Prefix.added(before, ps, Slice.slice(Bytes.append(v, x), 0, p))) : List<&1, Mp.Part>}) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  +bound = Sim.width_of_bound(cfg)
  +big = Bytes.append(v, x)
  +r = Slice.drop(big, p)
  +st = Delim.prefix_case(before)
  +n = Frame.fuel_word(r)
  +q = Prefix.added(before, ps, Slice.slice(v, 0, p))
  +s = Prefix.added(before, ps, Slice.slice(big, 0, p))
  +fr = Limits.fuel_le(r, big, bound, Slice.size_le(big, p, 4294967295), fuel)
  +end = N.le_trans(U32.to_nat(p), Bytes.count(v), Bytes.count(big), inside, longer)
  Pause.lift(cfg, f, 1n+g, st, v, x, p, ps, q, old, Limits.bridge(v, x, p, bound, cv, cx, wide, room, inside),
    Equal.trans(Chunks.State(), Sim.parse(cfg, n, st, r, q), Sim.parse(cfg, n, st, r, s), Sim.parse(cfg, 1n+g, st, big, ps),
      same_parts(cfg, n, st, r, q, s, parts),
      shifted(n, cfg, g, before, big, p, ps, big_clean, wide, Lead.bound3(Bytes.count(big), bound, fuel), clean, fit,
        Sim.native_rank(st, r, bound, wide, fr), gl, credit, positive, needle, width, end, miss_cut, sync,
        Prefix.moved(before, ps, big, p, p, bound, big_clean, clean, wide, fit, end, N.le_refl(U32.to_nat(p))))))
