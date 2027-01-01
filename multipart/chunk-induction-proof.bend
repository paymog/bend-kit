import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./chunk-active-proof.bend as Active
import ./chunk-after-proof.bend as After
import ./chunk-end-proof.bend as End
import ./chunk-headers-proof.bend as Header
import ./chunk-delimiter-proof.bend as Delim
import ./delimiter-extend-proof.bend as DelimStep
import ./step-rank-proof.bend as Rank
import ./collect-frame-proof.bend as Empty
import ./frame-fuel-proof.bend as Frame
import ./decode-all-proof.bend as Lead
import ./header-parameters-proof.bend as Head

def joined_size(+v: Bytes.View, +x: Bytes.View, len: {Bytes.count(Bytes.append(v, x)) == Nat.add(Bytes.count(v), Bytes.count(x)) : Nat}) ->
    N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))):
  %Equal.sym(Nat, Bytes.count(Bytes.append(v, x)), Nat.add(Bytes.count(v), Bytes.count(x)), len) : N.le(Bytes.count(v), _)
  N.le_add_right(Bytes.count(v), Bytes.count(x))

def open_phase(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), clean: Parts.Clean(ps),
    fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)), fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), fl: N.le(Rank.rank(DelimStep.prefix_case(before), v), f),
    gl: N.le(Rank.rank(DelimStep.prefix_case(before), Bytes.append(v, x)), g), rec: Active.Recur(cfg, f, g, x), facts: Bytes.Facts(v, x)) ->
    Sim.Goal(cfg, 1n+f, 1n+g, DelimStep.prefix_case(before), v, x, ps):
  (len, (text, good)) = facts
  +bound = Sim.width_of_bound(cfg)
  +w = U32.to_nat(Sim.word_width(cfg))
  Delim.progress(cfg, f, g, before, v, x, ps, cv, cx, good, wide, room, fuel, clean, fit, fl, gl, N.lt_of_le_of_lt(2n, 4n, bound, {==}, four),
    credit, N.le_trans(1n, 2n, w, {==}, N.le_of_lt(2n, w, credit)), needle, width, joined_size(v, x, len), rec)

def one(+cfg: Sim.Config, caps: Head.Caps, +f: Nat, +g: Nat, st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), clean: Parts.Clean(ps), ready: Active.Ready(st, v),
    fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)), +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))),
    fl: N.le(Rank.rank(st, v), f), gl: N.le(Rank.rank(st, Bytes.append(v, x)), g), rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  match st:
    case Mp.Pre{}:
      +bound = Sim.width_of_bound(cfg)
      open_phase(cfg, f, g, True{}, v, x, ps, cv, cx, clean, fit, fuel, room, wide, four, needle, width, credit, fl, gl, rec, Bytes.facts(v, x, bound, cv, cx, room, wide))
    case Mp.Content{}:
      +bound = Sim.width_of_bound(cfg)
      open_phase(cfg, f, g, False{}, v, x, ps, cv, cx, clean, fit, fuel, room, wide, four, needle, width, credit, fl, gl, rec, Bytes.facts(v, x, bound, cv, cx, room, wide))
    case Mp.Heads{}:
      Header.progress(cfg, caps, f, g, v, x, ps, cv, cx, room, fuel, fit, wide, four, fl, gl, rec)
    case Mp.After{}:
      After.progress(cfg, f, g, v, x, ps, cv, cx, clean, room, wide, N.lt_of_le_of_lt(2n, 4n, Sim.width_of_bound(cfg), {==}, four), fuel, fit, fl, gl, ready, rec)
    case Mp.End{}:
      +bound = Sim.width_of_bound(cfg)
      End.pair(cfg, 1n+f, 1n+g, v, x, ps, N.lt_succ_of_le(0n, f, N.zero_le(f)), N.lt_succ_of_le(0n, g, N.zero_le(g)),
        After.close_fit(v, x, bound, cx, wide, fuel, Bytes.facts(v, x, bound, cv, cx, room, wide)))

def go(f: Nat, g: Nat, +cfg: Sim.Config, +caps: Head.Caps, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), clean: Parts.Clean(ps), ready: Active.Ready(st, v),
    fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)), fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +four: N.lt(4n, Sim.width_of_bound(cfg)),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), +width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    +credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))),
    fl: N.lt(Rank.rank(st, v), f), gl: N.lt(Rank.rank(st, Bytes.append(v, x)), g)) -> Sim.Goal(cfg, f, g, st, v, x, ps):
  match f g:
    case 0n _:
      Empty.absurd(Sim.Goal(cfg, 0n, g, st, v, x, ps), N.lt_zero(Rank.rank(st, v))(fl))
    case 1n+ +fr 0n:
      Empty.absurd(Sim.Goal(cfg, 1n+fr, 0n, st, v, x, ps), N.lt_zero(Rank.rank(st, Bytes.append(v, x)))(gl))
    case 1n+ +fr 1n+ +gr:
      one(cfg, caps, fr, gr, st, v, x, ps, cv, cx, clean, ready, fit, fuel, room, wide, four, needle, width, credit,
        N.le_of_lt_succ(Rank.rank(st, v), fr, fl), N.le_of_lt_succ(Rank.rank(st, Bytes.append(v, x)), gr, gl),
        next => r => out => ca => cp => mark => limit => enough => append_fit => left => right =>
          go(fr, gr, cfg, caps, next, r, x, out, ca, cx, cp, mark, limit, enough, append_fit, wide, four, needle, width, credit, left, right))

def native(+cfg: Sim.Config, caps: Head.Caps, +v: Bytes.View, +x: Bytes.View, cv: Bytes.Canonical(v), cx: Bytes.Canonical(x),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    left: Limits.FuelFits(v, Sim.width_of_bound(cfg)), +right: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg)))) ->
    Sim.Goal(cfg, Frame.fuel_word(v), Frame.fuel_word(Bytes.append(v, x)), Mp.Pre{}, v, x, Nil{}):
  +t = Bytes.append(v, x)
  +bound = Sim.width_of_bound(cfg)
  la : N.lt(Rank.rank(Mp.Pre{}, v), Frame.fuel_word(v)) = Sim.native_rank(Mp.Pre{}, v, bound, wide, left)
  lb : N.lt(Rank.rank(Mp.Pre{}, t), Frame.fuel_word(t)) = Sim.native_rank(Mp.Pre{}, t, bound, wide, right)
  init_parts : Parts.WithPending(Nil{}, t, bound) = Lead.bound3(Bytes.count(t), bound, right)
  go(Frame.fuel_word(v), Frame.fuel_word(t), cfg, caps, Mp.Pre{}, v, x, Nil{}, cv, cx, Empty.empty_clean(), Unit{},
    init_parts, right, room, wide, four, needle, width, credit, la, lb)
