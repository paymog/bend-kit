import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as Shift
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-pause-proof.bend as Pause
import ./chunk-sim-proof.bend as Sim
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-action-proof.bend as Act
import ./pause-frame-proof.bend as Miss
import ./keep-proof.bend as Keep
import ./drop-size-proof.bend as Size
import ./delimiter-rank-proof.bend as Cut
import ./collect-frame-proof.bend as Empty

def items(before: Bool, +p: Bytes.View) -> {Miss.parts(before, p, Nil{}) == Prefix.items(before, Act.RetainCandidate{}, p) : List<&1, Mp.Item>}:
  match before:
    case True{}: {==}
    case False{}: {==}

def folded(+before: Bool, +v: Bytes.View, +j: U32, +ps: List<&2, Enc.Part>, +bound: Nat,
    cv: Bytes.Canonical(v), +vf: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), clean: Parts.Clean(ps), body: Bytes.room(Parts.size(ps), bound)) ->
    {Mp.collect(List.reverse(&1, Mp.Item, Miss.parts(before, Slice.slice(v, 0, j), Nil{})), Enc.parts(ps)) ==
      Enc.parts(Prefix.added(before, ps, Slice.slice(v, 0, j))) : List<&1, Mp.Part>}:
  +p = Slice.slice(v, 0, j)
  %Equal.sym(List<&1, Mp.Item>, Miss.parts(before, p, Nil{}), Prefix.items(before, Act.RetainCandidate{}, p), items(before, p)) :
    {Mp.collect(List.reverse(&1, Mp.Item, _), Enc.parts(ps)) == Enc.parts(Prefix.added(before, ps, p)) : List<&1, Mp.Part>}
  Prefix.normalized(before, Act.RetainCandidate{}, ps, p, bound, Parts.slice_clean(v, j, Shift.front(v, j, bound, cv, vf, wide)), clean,
    Bytes.room_le(Bytes.count(p), Bytes.count(v), bound, Slice.size_le(v, 0, j), vf), body, wide)

def stopped(+cfg: Sim.Config, +f: Nat, +before: Bool, +v: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    clean: Parts.Clean(ps), body: Bytes.room(Parts.size(ps), Sim.width_of_bound(cfg)),
    miss: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>}) ->
    {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), v, ps) == Pause.state(cfg, Delim.prefix_case(before), Slice.drop(v, Keep.cut(v, U32.sub(Sim.word_width(cfg), 1))),
      Prefix.added(before, ps, Slice.slice(v, 0, Keep.cut(v, U32.sub(Sim.word_width(cfg), 1))))) : Chunks.State()}:
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +j = Keep.cut(v, U32.sub(w, 1))
  +p = Slice.slice(v, 0, j)
  Pause.paused(cfg, f, Delim.prefix_case(before), v, Slice.drop(v, j), ps, Prefix.added(before, ps, p), Miss.parts(before, p, Nil{}),
    Miss.absent_step(before, v, d, w, Nil{}, miss), folded(before, v, j, ps, Sim.width_of_bound(cfg), cv, vf, wide, clean, body))

def compare(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +clean: Parts.Clean(ps), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    shifted_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))),
    shifted_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    source: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>},
    short: {B.find(Bytes.wire(Slice.drop(v, p)), Sim.delimiter(cfg)) == (Bytes.wire(Slice.drop(v, p)), None{}) : B.Bytes & Maybe<&2, U32>},
    +cut: {U32.to_nat(Keep.cut(v, U32.sub(Sim.word_width(cfg), 1))) == Nat.add(U32.to_nat(p), U32.to_nat(Keep.cut(Slice.drop(v, p), U32.sub(Sim.word_width(cfg), 1)))) : Nat}) ->
    {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), Slice.drop(v, p), Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
      Sim.parse(cfg, 1n+g, Delim.prefix_case(before), v, ps) : Chunks.State()}:
  +bound = Sim.width_of_bound(cfg)
  +k = U32.sub(Sim.word_width(cfg), 1)
  +st = Delim.prefix_case(before)
  +r = Slice.drop(v, p)
  +sp = Keep.cut(r, k)
  +lp = Keep.cut(v, k)
  +first = Prefix.added(before, ps, Slice.slice(v, 0, p))
  +left = Prefix.added(before, first, Slice.slice(r, 0, sp))
  +right = Prefix.added(before, ps, Slice.slice(v, 0, lp))
  +vr = Parts.head_room(Parts.size(ps), Bytes.count(v), bound, fit)
  +cr = Cut.canonical(v, p, Slice.drop_facts(v, p, bound, cv, vr, wide))
  Pause.both_pause(cfg, f, g, st, r, v, Slice.drop(r, sp), Slice.drop(v, lp), first, ps, left, right,
    stopped(cfg, f, before, r, first, cr, Size.room(v, p, bound, vr), wide,
      shifted_clean, Parts.nested_room(Parts.size(first), Bytes.count(r), bound, shifted_fit), short),
    stopped(cfg, g, before, v, ps, cv, vr, wide, clean, Parts.nested_room(Parts.size(ps), Bytes.count(v), bound, fit), source),
    Equal.sym(B.Bytes, Bytes.wire(Slice.drop(v, lp)), Bytes.wire(Slice.drop(r, sp)), Shift.tail(v, p, sp, lp, bound, cv, vr, wide, cut)),
    Prefix.cut(before, ps, v, p, sp, lp, bound, cv, clean, fit, wide, Keep.cut_le(v, k), cut))
