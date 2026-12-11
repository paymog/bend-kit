import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-sim-proof.bend as Sim
import ./chunk-run-proof.bend as Run
import ./chunk-budget-proof.bend as Limits
import ./frame-fuel-proof.bend as Frame
import ./step-rank-proof.bend as Rank
import ./collect-frame-proof.bend as Empty
import ./collect-empty-proof.bend as Unit

def stopped(+cfg: Sim.Config, ps: List<&2, Enc.Part>) -> Chunks.State():
  Done{(Mp.Dec{Sim.delimiter(cfg), Sim.word_width(cfg), Mp.End{}, Bytes.wire(Slice.packed(""))}, Enc.parts(ps))}

def positive(+st: Mp.Stage, +v: Bytes.View, +f: Nat, h: N.lt(Rank.rank(st, v), f)) -> N.lt(0n, f):
  N.lt_of_le_of_lt(0n, Rank.rank(st, v), f, N.zero_le(Rank.rank(st, v)), h)

def ended(f: Nat, +cfg: Sim.Config, +v: Bytes.View, +ps: List<&2, Enc.Part>, h: N.lt(0n, f)) ->
    {Sim.parse(cfg, f, Mp.End{}, v, ps) == stopped(cfg, ps) : Chunks.State()}:
  match f:
    case 0n: Empty.absurd({Sim.parse(cfg, 0n, Mp.End{}, v, ps) == stopped(cfg, ps) : Chunks.State()}, N.lt_zero(0n)(h))
    case 1n+p:
      Sim.SimConfig{+d, +w, +bound, +wide, +needle, +four, +width, +credit} = cfg
      e : {Mp.step(Mp.End{}, d, w, Bytes.wire(v), Nil{}) == Mp.Pause{Mp.End{}, Bytes.wire(Slice.packed("")), Nil{}} : Mp.Step} = (
        %Empty.empty_bytes() : {Mp.Pause{Mp.End{}, B.new(0), Nil{}} == Mp.Pause{Mp.End{}, _, Nil{}} : Mp.Step}
        {==})
      Run.pause(p, Mp.End{}, d, w, v, Mp.End{}, Bytes.wire(Slice.packed("")), Nil{}, Enc.parts(ps), Enc.parts(ps), e, {==})

def epilogue_fit(+x: Bytes.View, +v: Bytes.View, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +cx: Bytes.Canonical(x),
    +joined: Limits.FuelFits(v, bound), le: N.le(Bytes.count(x), Bytes.count(v))) -> Limits.FuelFits(Bytes.append(Slice.packed(""), x), bound):
  +fit = Limits.fuel_le(x, v, bound, le, joined)
  +room = N.lt_of_le_of_lt(Nat.add(Bytes.count(x), 3n), Nat.add(Bytes.count(x), 8n), bound, N.add_le_add_left(3n, 8n, Bytes.count(x), {==}), fit)
  +empty = Slice.packed("")
  +both = Bytes.append(empty, x)
  e : {Bytes.wire(both) == Bytes.wire(x) : B.Bytes} = (
    %Bytes.bridge(empty, x) : {_ == Bytes.wire(x) : B.Bytes}
    %Empty.empty_bytes() : {B.append(_, Bytes.wire(x)) == Bytes.wire(x) : B.Bytes}
    Empty.app(x, bound, cx, room, wide))
  %Equal.sym(Nat, Bytes.count(both), Bytes.count(x), Limits.count_equal(both, x, e)) : N.lt(Nat.add(_, 8n), bound)
  fit

def absorb(+cfg: Sim.Config, +x: Bytes.View, +ps: List<&2, Enc.Part>, full: Limits.FuelFits(Bytes.append(Slice.packed(""), x), Sim.width_of_bound(cfg))) ->
    {Mp.chunks.step(stopped(cfg, ps), Bytes.wire(x)) == stopped(cfg, ps) : Chunks.State()}:
  Sim.SimConfig{+d, +w, +bound, +wide, +needle, +four, +width, +credit} = cfg
  +c : Sim.Config = Sim.SimConfig{d, w, bound, wide, needle, four, width, credit}
  +joined = Bytes.append(Slice.packed(""), x)
  +n = Frame.fuel_word(joined)
  %Equal.sym(Chunks.State(), Mp.chunks.step(stopped(c, ps), Bytes.wire(x)), Sim.parse(c, n, Mp.End{}, joined, ps), Sim.feed(c, Mp.End{}, Slice.packed(""), x, ps)) :
    {_ == stopped(c, ps) : Chunks.State()}
  ended(n, c, joined, ps, positive(Mp.End{}, joined, n, Sim.native_rank(Mp.End{}, joined, bound, wide, full)))

def closes(+cfg: Sim.Config, +f: Nat, +v: Bytes.View, +ps: List<&2, Enc.Part>, fit: Bytes.room(0n, Sim.width_of_bound(cfg)),
    limit: N.le(Rank.rank(Mp.After{}, v), f),
    e: {Mp.step(Mp.After{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{Mp.End{}, B.new(0), Nil{}} : Mp.Step}) ->
    {Sim.parse(cfg, 1n+f, Mp.After{}, v, ps) == stopped(cfg, ps) : Chunks.State()}:
  +a = Slice.packed("")
  +step : {Mp.step(Mp.After{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{Mp.End{}, Bytes.wire(a), Nil{}} : Mp.Step} = (
    %Empty.empty_bytes() : {Mp.step(Mp.After{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{Mp.End{}, _, Nil{}} : Mp.Step}
    e)
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+f, Mp.After{}, v, ps), Sim.parse(cfg, f, Mp.End{}, a, ps),
    Sim.continuation(cfg, f, Mp.After{}, v, Mp.End{}, a, Nil{}, ps, ps, Empty.empty_clean(), fit, step, {==})) :
    {_ == stopped(cfg, ps) : Chunks.State()}
  ended(f, cfg, a, ps, N.lt_of_lt_of_le(0n, Rank.rank(Mp.After{}, v), f, {==}, limit))

def pair(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    hf: N.lt(0n, f), hg: N.lt(0n, g), full: Limits.FuelFits(Bytes.append(Slice.packed(""), x), Sim.width_of_bound(cfg))) ->
    Sim.Goal(cfg, f, g, Mp.End{}, v, x, ps):
  %Equal.sym(Chunks.State(), Sim.parse(cfg, f, Mp.End{}, v, ps), stopped(cfg, ps), ended(f, cfg, v, ps, hf)) :
    {Mp.chunks.step(_, Bytes.wire(x)) == Sim.parse(cfg, g, Mp.End{}, Bytes.append(v, x), ps) : Chunks.State()}
  %Equal.sym(Chunks.State(), Sim.parse(cfg, g, Mp.End{}, Bytes.append(v, x), ps), stopped(cfg, ps), ended(g, cfg, Bytes.append(v, x), ps, hg)) :
    {Mp.chunks.step(stopped(cfg, ps), Bytes.wire(x)) == _ : Chunks.State()}
  absorb(cfg, x, ps, full)

def after_pair(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>, +fit: Bytes.room(0n, Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Mp.After{}, v), f), hg: N.le(Rank.rank(Mp.After{}, Bytes.append(v, x)), g),
    full: Limits.FuelFits(Bytes.append(Slice.packed(""), x), Sim.width_of_bound(cfg)),
    old: {Mp.step(Mp.After{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{Mp.End{}, B.new(0), Nil{}} : Mp.Step},
    new: {Mp.step(Mp.After{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Bytes.append(v, x)), Nil{}) == Mp.More{Mp.End{}, B.new(0), Nil{}} : Mp.Step}) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Mp.After{}, v, x, ps):
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+f, Mp.After{}, v, ps), stopped(cfg, ps), closes(cfg, f, v, ps, fit, hf, old)) :
    {Mp.chunks.step(_, Bytes.wire(x)) == Sim.parse(cfg, 1n+g, Mp.After{}, Bytes.append(v, x), ps) : Chunks.State()}
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+g, Mp.After{}, Bytes.append(v, x), ps), stopped(cfg, ps), closes(cfg, g, Bytes.append(v, x), ps, fit, hg, new)) :
    {Mp.chunks.step(stopped(cfg, ps), Bytes.wire(x)) == _ : Chunks.State()}
  absorb(cfg, x, ps, full)
