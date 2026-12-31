import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-suffix-extend-proof.bend as Suffix
import ./parser-step-proof.bend as Step
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-active-proof.bend as Active
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./chunk-hit-span-proof.bend as Bounds
import ./chunk-delimiter-active-proof.bend as Advance
import ./chunk-delimiter-pause-proof.bend as Pause
import ./step-rank-proof.bend as Rank
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-action-proof.bend as Act
import ./suffix-ready-proof.bend as Ready
import ./hit-span-proof.bend as Span

def move(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +close: Bool, +v: Bytes.View, +x: Bytes.View, +i: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), cb: Bytes.Canonical(Bytes.append(v, x)), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    vr: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)), room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), clean: Parts.Clean(ps), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    two: N.lt(2n, Sim.width_of_bound(cfg)), credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)),
    longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    hit: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    eq: {Suffix.kind(v, i, Sim.word_width(cfg)) == Delim.choose(close) : U32},
    bounds: Bounds.Bounds<v, i, Sim.word_width(cfg)>, rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  Bounds.HitBounds{span, pos, one, last} = bounds
  Advance.progress(before, close, v, x, i, cfg, f, g, ps, cv, cx, vr, wide, room, fuel, clean, fl, gl, two, credit, needle,
    hit, eq, span, pos, one, last, cb, longer, fit, rec)

def hit(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +i: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), cb: Bytes.Canonical(Bytes.append(v, x)), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    vr: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)), room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), clean: Parts.Clean(ps), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    two: N.lt(2n, Sim.width_of_bound(cfg)), credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    found: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    bounds: Bounds.Bounds<v, i, Sim.word_width(cfg)>, rec: Active.Recur(cfg, f, g, x), kind: Ready.SuffixKind<Suffix.kind(v, i, Sim.word_width(cfg))>) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  match kind:
    case Ready.DelimiterKind{eq}:
      move(cfg, f, g, before, True{}, v, x, i, ps, cv, cx, cb, wide, vr, room, fuel, clean, fit, fl, gl, two, credit, needle, longer, found, eq, bounds, rec)
    case Ready.DataKind{eq}:
      move(cfg, f, g, before, False{}, v, x, i, ps, cv, cx, cb, wide, vr, room, fuel, clean, fit, fl, gl, two, credit, needle, longer, found, eq, bounds, rec)
    case Ready.PendingKind{eq}:
      Pause.held(cfg, f, g, before, v, x, i, ps, cv, cx, cb, wide, room, fuel, fit, clean, gl, credit, positive, needle, width,
        Bounds.pos(v, i, Sim.word_width(cfg), bounds), longer, found, eq)

def suffix_kind(+v: Bytes.View, +i: U32, +w: U32) -> Ready.SuffixKind<Suffix.kind(v, i, w)>:
  Ready.window_kind(Step.text_of(v, U32.add(i, w), 64))

def locate(found: Maybe<&2, U32>, +cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), cb: Bytes.Canonical(Bytes.append(v, x)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), clean: Parts.Clean(ps), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    two: N.lt(2n, Sim.width_of_bound(cfg)), credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), +positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), +width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    +source: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), found) : B.Bytes & Maybe<&2, U32>}, rec: Active.Recur(cfg, f, g, x)) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  match found:
    case None{}:
      Pause.missing(cfg, f, g, before, v, x, ps, cv, cx, cb, wide, room, fuel, fit, clean, gl, credit, positive, needle, width, longer, source)
    case Some{+i}:
      +bound = Sim.width_of_bound(cfg)
      +w = Sim.word_width(cfg)
      +vr = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
      spans : Span.Fits(v, i, w) = Span.facts(v, Sim.delimiter(cfg), i, w, bound, cv, vr, wide, needle, width, positive, source)
      hit(cfg, f, g, before, v, x, i, ps, cv, cx, cb, wide, vr, room, fuel, clean, fit, fl, gl, two, credit, positive, needle, width, longer, source,
        Bounds.bounds(v, i, w, spans), rec, suffix_kind(v, i, w))

def progress(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), cb: Bytes.Canonical(Bytes.append(v, x)), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), clean: Parts.Clean(ps), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    two: N.lt(2n, Sim.width_of_bound(cfg)), credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))), rec: Active.Recur(cfg, f, g, x)) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  Bytes.View{+n, +t} = v
  +d = Sim.delimiter(cfg)
  locate(Hub.find_from_tree(n, t, d, 0), cfg, f, g, before, Bytes.View{n, t}, x, ps, cv, cx, cb, wide, room, fuel, clean, fit, fl, gl,
    two, credit, positive, needle, width, longer, Block.find_bridge(n, t, d), rec)
