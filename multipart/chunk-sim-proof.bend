import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-run-proof.bend as Run
import ./go-items-proof.bend as Go
import ./parser-step-proof.bend as Step
import ./frame-fuel-proof.bend as Frame
import ./step-rank-proof.bend as Rank
import ./feed-budget-proof.bend as Budget

type Config is Data:
  SimConfig{d: String, w: U32, bound: Nat, wide: N.le(bound, L.pow2(32n)), needle: N.lt(String.length(d), bound), four: N.lt(4n, bound),
    width: {U32.to_nat(w) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(w))}

def delimiter(cfg: Config) -> String:
  SimConfig{d, w, bound, wide, needle, four, width, credit} = cfg
  d

def word_width(cfg: Config) -> U32:
  SimConfig{d, w, bound, wide, needle, four, width, credit} = cfg
  w

def width_of_bound(cfg: Config) -> Nat:
  SimConfig{d, w, bound, wide, needle, four, width, credit} = cfg
  bound

def parse(+cfg: Config, +fuel: Nat, st: Mp.Stage, v: Bytes.View, ps: List<&2, Enc.Part>) -> Chunks.State():
  SimConfig{d, w, bound, wide, needle, four, width, credit} = cfg
  Go.run(fuel, st, d, w, v, Enc.parts(ps))

def Goal(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>) -> Type:
  {Mp.chunks.step(parse(cfg, f, st, v, ps), Bytes.wire(x)) == parse(cfg, g, st, Bytes.append(v, x), ps) : Chunks.State()}

def continuation(+cfg: Config, +f: Nat, +st: Mp.Stage, +v: Bytes.View, +next: Mp.Stage, +rest: Bytes.View, items: List<&1, Mp.Item>,
    +ps: List<&2, Enc.Part>, +ps2: List<&2, Enc.Part>,
    cv: Bytes.Canonical(rest), fit: Bytes.room(Bytes.count(rest), width_of_bound(cfg)),
    step: {Mp.step(st, delimiter(cfg), word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{next, Bytes.wire(rest), items} : Mp.Step},
    collected: {Mp.collect(List.reverse(&1, Mp.Item, items), Enc.parts(ps)) == Enc.parts(ps2) : List<&1, Mp.Part>}) ->
    {parse(cfg, 1n+f, st, v, ps) == parse(cfg, f, next, rest, ps2) : Chunks.State()}:
  SimConfig{d, w, bound, wide, needle, four, width, credit} = cfg
  Run.advance(f, st, d, w, v, next, rest, items, Enc.parts(ps), Enc.parts(ps2), bound, cv, fit, wide, needle, four, width, credit, step, collected)

def advance_pair(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +next: Mp.Stage, +rest: Bytes.View, +ps2: List<&2, Enc.Part>,
    left: {parse(cfg, 1n+f, st, v, ps) == parse(cfg, f, next, rest, ps2) : Chunks.State()},
    right: {parse(cfg, 1n+g, st, Bytes.append(v, x), ps) == parse(cfg, g, next, Bytes.append(rest, x), ps2) : Chunks.State()},
    ih: Goal(cfg, f, g, next, rest, x, ps2)) -> Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  %Equal.sym(Chunks.State(), parse(cfg, 1n+f, st, v, ps), parse(cfg, f, next, rest, ps2), left) :
    {Mp.chunks.step(_, Bytes.wire(x)) == parse(cfg, 1n+g, st, Bytes.append(v, x), ps) : Chunks.State()}
  %Equal.sym(Chunks.State(), parse(cfg, 1n+g, st, Bytes.append(v, x), ps), parse(cfg, g, next, Bytes.append(rest, x), ps2), right) :
    {Mp.chunks.step(parse(cfg, f, next, rest, ps2), Bytes.wire(x)) == _ : Chunks.State()}
  ih

def reject_pair(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>, +e: String,
    left: {Mp.step(st, delimiter(cfg), word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Bad{e} : Mp.Step},
    right: {Mp.step(st, delimiter(cfg), word_width(cfg), Bytes.wire(Bytes.append(v, x)), Nil{}) == Mp.Bad{e} : Mp.Step}) -> Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  SimConfig{+d, +w, bound, wide, needle, four, width, credit} = cfg
  +c : Config = SimConfig{d, w, bound, wide, needle, four, width, credit}
  %Equal.sym(Chunks.State(), parse(c, 1n+f, st, v, ps), Fail{e}, Run.reject(f, st, d, w, v, Enc.parts(ps), e, left)) :
    {Mp.chunks.step(_, Bytes.wire(x)) == parse(c, 1n+g, st, Bytes.append(v, x), ps) : Chunks.State()}
  Equal.sym(Chunks.State(), parse(c, 1n+g, st, Bytes.append(v, x), ps), Fail{e}, Run.reject(g, st, d, w, Bytes.append(v, x), Enc.parts(ps), e, right))

def run_eq(+st: Mp.Stage, v: Bytes.View, +d: String, +w: U32) ->
    {Step.run(st, d, w, v) == Mp.go(Frame.fuel_word(v), d, w, Mp.More{st, Bytes.wire(v), Nil{}}) : Go.ResultItems()}:
  Bytes.View{n, t} = v
  {==}

def feed(+cfg: Config, +st: Mp.Stage, +a: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>) ->
    {Mp.chunks.step(Done{(Mp.Dec{delimiter(cfg), word_width(cfg), st, Bytes.wire(a)}, Enc.parts(ps))}, Bytes.wire(x)) ==
      parse(cfg, Frame.fuel_word(Bytes.append(a, x)), st, Bytes.append(a, x), ps) : Chunks.State()}:
  SimConfig{+d, +w, bound, wide, needle, four, width, credit} = cfg
  +v = Bytes.append(a, x)
  %Equal.sym(Go.ResultItems(), Mp.feed(Mp.Dec{d, w, st, Bytes.wire(a)}, Bytes.wire(x)), Step.run(st, d, w, v), Step.feed(st, d, w, a, x)) :
    {Mp.chunks.fed(_, Enc.parts(ps)) == Go.run(Frame.fuel_word(v), st, d, w, v, Enc.parts(ps)) : Chunks.State()}
  %Equal.sym(Go.ResultItems(), Step.run(st, d, w, v), Mp.go(Frame.fuel_word(v), d, w, Mp.More{st, Bytes.wire(v), Nil{}}), run_eq(st, v, d, w)) :
    {Mp.chunks.fed(_, Enc.parts(ps)) == Go.run(Frame.fuel_word(v), st, d, w, v, Enc.parts(ps)) : Chunks.State()}
  {==}

def compare(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), width_of_bound(cfg)),
    hf: N.lt(Rank.rank(st, v), f), hg: N.lt(Rank.rank(st, v), g)) ->
    {parse(cfg, f, st, v, ps) == parse(cfg, g, st, v, ps) : Chunks.State()}:
  SimConfig{+d, +w, +limit, +wide, +needle, +four, +width, +credit} = cfg
  Run.compare(f, g, st, d, w, v, Enc.parts(ps), Budget.settle(f, st, v, d, w, Nil{}, limit, cv, fit, wide, needle, four, width, credit, hf),
    Budget.settle(g, st, v, d, w, Nil{}, limit, cv, fit, wide, needle, four, width, credit, hg))

def native_rank(+st: Mp.Stage, +v: Bytes.View, +bound: Nat, wide: N.le(bound, L.pow2(32n)), fit: N.lt(Nat.add(Bytes.count(v), 8n), bound)) ->
    N.lt(Rank.rank(st, v), Frame.fuel_word(v)):
  %Equal.sym(Nat, Frame.fuel_word(v), Nat.add(Bytes.count(v), 8n), Frame.exact(v, bound, fit, wide)) : N.lt(Rank.rank(st, v), _)
  Rank.enough(st, v)

def keep_all(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(Bytes.append(v, x)), room: Bytes.room(Bytes.count(Bytes.append(v, x)), width_of_bound(cfg)),
    full: N.lt(Nat.add(Bytes.count(Bytes.append(v, x)), 8n), width_of_bound(cfg)), hg: N.lt(Rank.rank(st, Bytes.append(v, x)), g),
    paused: {Mp.step(st, delimiter(cfg), word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Pause{st, Bytes.wire(v), Nil{}} : Mp.Step}) ->
    Goal(cfg, 1n+f, g, st, v, x, ps):
  SimConfig{+d, +w, +limit, +wide, +needle, +four, +width, +credit} = cfg
  +c : Config = SimConfig{d, w, limit, wide, needle, four, width, credit}
  +joined = Bytes.append(v, x)
  +native = Frame.fuel_word(joined)
  -hold : Chunks.State() = Done{(Mp.Dec{d, w, st, Bytes.wire(v)}, Enc.parts(ps))}
  %Equal.sym(Chunks.State(), parse(c, 1n+f, st, v, ps), hold, Run.pause(f, st, d, w, v, st, Bytes.wire(v), Nil{}, Enc.parts(ps), Enc.parts(ps), paused, {==})) :
    {Mp.chunks.step(_, Bytes.wire(x)) == parse(c, g, st, joined, ps) : Chunks.State()}
  %Equal.sym(Chunks.State(), Mp.chunks.step(hold, Bytes.wire(x)), parse(c, native, st, joined, ps), feed(c, st, v, x, ps)) :
    {_ == parse(c, g, st, joined, ps) : Chunks.State()}
  compare(c, native, g, st, joined, ps, cv, room, native_rank(st, joined, limit, wide, full), hg)

def same_run(+cfg: Config, +f: Nat, +g: Nat, +st: Mp.Stage, +a: Bytes.View, +b: Bytes.View, +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>,
    cv: Bytes.Canonical(a), fit: Bytes.room(Bytes.count(a), width_of_bound(cfg)),
    hf: N.lt(Rank.rank(st, a), f), hg: N.lt(Rank.rank(st, a), g),
    pending: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}, parts: {Enc.parts(ps) == Enc.parts(qs) : List<&1, Mp.Part>}) ->
    {parse(cfg, f, st, a, ps) == parse(cfg, g, st, b, qs) : Chunks.State()}:
  SimConfig{+d, +w, +limit, +wide, +needle, +four, +width, +credit} = cfg
  +c : Config = SimConfig{d, w, limit, wide, needle, four, width, credit}
  %pending :
    {Go.run(f, st, d, w, a, Enc.parts(ps)) == Mp.chunks.fed(Mp.go(g, d, w, Mp.More{st, _, Nil{}}), Enc.parts(qs)) : Chunks.State()}
  %parts : {Go.run(f, st, d, w, a, Enc.parts(ps)) == Go.run(g, st, d, w, a, _) : Chunks.State()}
  compare(c, f, g, st, a, ps, cv, fit, hf, hg)

def from_wire(+cfg: Config, +st: Mp.Stage, +v: Bytes.View, +ps: List<&2, Enc.Part>) ->
    {Mp.chunks.fed(Mp.feed.go(delimiter(cfg), word_width(cfg), st, B.length(Bytes.wire(v))), Enc.parts(ps)) ==
      parse(cfg, Frame.fuel_word(v), st, v, ps) : Chunks.State()}:
  SimConfig{+d, +w, limit, wide, needle, four, width, credit} = cfg
  %Equal.sym(Go.ResultItems(), Mp.feed.go(d, w, st, B.length(Bytes.wire(v))), Step.run(st, d, w, v), Step.feed_go(v, st, d, w)) :
    {Mp.chunks.fed(_, Enc.parts(ps)) == Go.run(Frame.fuel_word(v), st, d, w, v, Enc.parts(ps)) : Chunks.State()}
  %Equal.sym(Go.ResultItems(), Step.run(st, d, w, v), Mp.go(Frame.fuel_word(v), d, w, Mp.More{st, Bytes.wire(v), Nil{}}), run_eq(st, v, d, w)) :
    {Mp.chunks.fed(_, Enc.parts(ps)) == Go.run(Frame.fuel_word(v), st, d, w, v, Enc.parts(ps)) : Chunks.State()}
  {==}

def native_wire(+cfg: Config, +st: Mp.Stage, +a: Bytes.View, +b: Bytes.View, +ps: List<&2, Enc.Part>,
    same: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}) ->
    {parse(cfg, Frame.fuel_word(a), st, a, ps) == parse(cfg, Frame.fuel_word(b), st, b, ps) : Chunks.State()}:
  +d = delimiter(cfg)
  +w = word_width(cfg)
  %from_wire(cfg, st, a, ps) :
    {_ == parse(cfg, Frame.fuel_word(b), st, b, ps) : Chunks.State()}
  %from_wire(cfg, st, b, ps) :
    {Mp.chunks.fed(Mp.feed.go(d, w, st, B.length(Bytes.wire(a))), Enc.parts(ps)) == _ : Chunks.State()}
  %same :
    {Mp.chunks.fed(Mp.feed.go(d, w, st, B.length(Bytes.wire(a))), Enc.parts(ps)) ==
      Mp.chunks.fed(Mp.feed.go(d, w, st, B.length(_)), Enc.parts(ps)) : Chunks.State()}
  {==}
