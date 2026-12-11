import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-run-proof.bend as Run
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./frame-fuel-proof.bend as Frame

def state(+cfg: Sim.Config, +st: Mp.Stage, +buf: Bytes.View, ps: List<&2, Enc.Part>) -> Chunks.State():
  Done{(Mp.Dec{Sim.delimiter(cfg), Sim.word_width(cfg), st, Bytes.wire(buf)}, Enc.parts(ps))}

def paused(+cfg: Sim.Config, +f: Nat, +st: Mp.Stage, +v: Bytes.View, +buf: Bytes.View, +ps: List<&2, Enc.Part>, +out: List<&2, Enc.Part>,
    items: List<&1, Mp.Item>,
    source: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Pause{st, Bytes.wire(buf), items} : Mp.Step},
    folded: {Mp.collect(List.reverse(&1, Mp.Item, items), Enc.parts(ps)) == Enc.parts(out) : List<&1, Mp.Part>}) ->
    {Sim.parse(cfg, 1n+f, st, v, ps) == state(cfg, st, buf, out) : Chunks.State()}:
  Sim.SimConfig{+d, +w, bound, wide, needle, four, width, credit} = cfg
  Run.pause(f, st, d, w, v, st, Bytes.wire(buf), items, Enc.parts(ps), Enc.parts(out), source, folded)

def resume(+cfg: Sim.Config, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>,
    same: Limits.EqualCut(v, x, p)) ->
    {Mp.chunks.step(state(cfg, st, Slice.drop(v, p), ps), Bytes.wire(x)) ==
      Sim.parse(cfg, Frame.fuel_word(Slice.drop(Bytes.append(v, x), p)), st, Slice.drop(Bytes.append(v, x), p), ps) : Chunks.State()}:
  +a = Slice.drop(v, p)
  +tail = Slice.drop(Bytes.append(v, x), p)
  +joined = Bytes.append(a, x)
  Equal.trans(Chunks.State(), Mp.chunks.step(state(cfg, st, a, ps), Bytes.wire(x)), Sim.parse(cfg, Frame.fuel_word(joined), st, joined, ps),
    Sim.parse(cfg, Frame.fuel_word(tail), st, tail, ps), Sim.feed(cfg, st, a, x, ps),
    Sim.native_wire(cfg, st, joined, tail, ps, Equal.sym(B.Bytes, Bytes.wire(tail), Bytes.wire(joined), same)))

def lift(+cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>, +out: List<&2, Enc.Part>,
    old: {Sim.parse(cfg, 1n+f, st, v, ps) == state(cfg, st, Slice.drop(v, p), out) : Chunks.State()},
    same: Limits.EqualCut(v, x, p),
    shifted: {Sim.parse(cfg, Frame.fuel_word(Slice.drop(Bytes.append(v, x), p)), st, Slice.drop(Bytes.append(v, x), p), out) ==
      Sim.parse(cfg, g, st, Bytes.append(v, x), ps) : Chunks.State()}) -> Sim.Goal(cfg, 1n+f, g, st, v, x, ps):
  +tail = Slice.drop(Bytes.append(v, x), p)
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+f, st, v, ps), state(cfg, st, Slice.drop(v, p), out), old) :
    {Mp.chunks.step(_, Bytes.wire(x)) == Sim.parse(cfg, g, st, Bytes.append(v, x), ps) : Chunks.State()}
  %Equal.sym(Chunks.State(), Mp.chunks.step(state(cfg, st, Slice.drop(v, p), out), Bytes.wire(x)), Sim.parse(cfg, Frame.fuel_word(tail), st, tail, out), resume(cfg, st, v, x, p, out, same)) :
    {_ == Sim.parse(cfg, g, st, Bytes.append(v, x), ps) : Chunks.State()}
  shifted

def same_state(+cfg: Sim.Config, +st: Mp.Stage, +a: Bytes.View, +b: Bytes.View, +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>,
    pending: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}, parts: {Enc.parts(ps) == Enc.parts(qs) : List<&1, Mp.Part>}) ->
    {state(cfg, st, a, ps) == state(cfg, st, b, qs) : Chunks.State()}:
  %pending : {state(cfg, st, a, ps) == Done{(Mp.Dec{Sim.delimiter(cfg), Sim.word_width(cfg), st, _}, Enc.parts(qs))} : Chunks.State()}
  %parts : {state(cfg, st, a, ps) == Done{(Mp.Dec{Sim.delimiter(cfg), Sim.word_width(cfg), st, Bytes.wire(a)}, _)} : Chunks.State()}
  {==}

def both_pause(+cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +a: Bytes.View, +b: Bytes.View, +pa: Bytes.View, +pb: Bytes.View,
    +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>, +as: List<&2, Enc.Part>, +bs: List<&2, Enc.Part>,
    left: {Sim.parse(cfg, 1n+f, st, a, ps) == state(cfg, st, pa, as) : Chunks.State()},
    right: {Sim.parse(cfg, 1n+g, st, b, qs) == state(cfg, st, pb, bs) : Chunks.State()},
    pending: {Bytes.wire(pa) == Bytes.wire(pb) : B.Bytes}, parts: {Enc.parts(as) == Enc.parts(bs) : List<&1, Mp.Part>}) ->
    {Sim.parse(cfg, 1n+f, st, a, ps) == Sim.parse(cfg, 1n+g, st, b, qs) : Chunks.State()}:
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+f, st, a, ps), state(cfg, st, pa, as), left) :
    {_ == Sim.parse(cfg, 1n+g, st, b, qs) : Chunks.State()}
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+g, st, b, qs), state(cfg, st, pb, bs), right) :
    {state(cfg, st, pa, as) == _ : Chunks.State()}
  same_state(cfg, st, pa, pb, as, bs, pending, parts)
