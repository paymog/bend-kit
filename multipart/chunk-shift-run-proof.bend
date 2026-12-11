import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./step-rank-proof.bend as Rank

def both_more(+cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +next: Mp.Stage,
    +a: Bytes.View, +b: Bytes.View, +ra: Bytes.View, +rb: Bytes.View, +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>,
    +as: List<&2, Enc.Part>, +bs: List<&2, Enc.Part>,
    ca: Bytes.Canonical(ra), fa: Bytes.room(Bytes.count(ra), Sim.width_of_bound(cfg)),
    hf: N.lt(Rank.rank(next, ra), f), hg: N.lt(Rank.rank(next, rb), g),
    left: {Sim.parse(cfg, 1n+f, st, a, ps) == Sim.parse(cfg, f, next, ra, as) : Chunks.State()},
    right: {Sim.parse(cfg, 1n+g, st, b, qs) == Sim.parse(cfg, g, next, rb, bs) : Chunks.State()},
    +pending: {Bytes.wire(ra) == Bytes.wire(rb) : B.Bytes}, parts: {Enc.parts(as) == Enc.parts(bs) : List<&1, Mp.Part>}) ->
    {Sim.parse(cfg, 1n+f, st, a, ps) == Sim.parse(cfg, 1n+g, st, b, qs) : Chunks.State()}:
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+f, st, a, ps), Sim.parse(cfg, f, next, ra, as), left) :
    {_ == Sim.parse(cfg, 1n+g, st, b, qs) : Chunks.State()}
  %Equal.sym(Chunks.State(), Sim.parse(cfg, 1n+g, st, b, qs), Sim.parse(cfg, g, next, rb, bs), right) :
    {Sim.parse(cfg, f, next, ra, as) == _ : Chunks.State()}
  rank : N.lt(Rank.rank(next, ra), g) = (%Limits.count_equal(rb, ra, Equal.sym(B.Bytes, Bytes.wire(ra), Bytes.wire(rb), pending)) : N.lt(Nat.add(Rank.credit(next), _), g); hg)
  Sim.same_run(cfg, f, g, next, ra, rb, as, bs, ca, fa, hf, rank, pending, parts)
