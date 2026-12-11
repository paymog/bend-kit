import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-sim-proof.bend as Sim
import ./chunk-advance-proof.bend as Advance
import ./chunk-budget-proof.bend as Limits
import ./step-rank-proof.bend as Rank
import ./after-ready-proof.bend as After
import ./drop-size-proof.bend as Size
import ./delimiter-rank-proof.bend as Cut
import ./decode-all-proof.bend as Lead

def Ready(st: Mp.Stage, +v: Bytes.View) -> Type:
  match st:
    case Mp.After{}: After.Boundary<v>
    case _: Unit

def Recur(+cfg: Sim.Config, +f: Nat, +g: Nat, +x: Bytes.View) -> Type:
  @+st:Mp.Stage -> @+v:Bytes.View -> @+ps:List<&2, Enc.Part> ->
    Bytes.Canonical(v) -> Parts.Clean(ps) -> Ready(st, v) ->
    Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)) -> Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)) ->
    Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)) ->
    N.lt(Rank.rank(st, v), f) -> N.lt(Rank.rank(st, Bytes.append(v, x)), g) -> Sim.Goal(cfg, f, g, st, v, x, ps)

def canonical_append(+a: Bytes.View, +b: Bytes.View, h: Bytes.Facts(a, b)) -> Bytes.Canonical(Bytes.append(a, b)):
  (len, (txt, valid)) = h
  valid

def next_fit(+a: Bytes.View, +b: Bytes.View, +bound: Nat,
    fit: Bytes.room(Bytes.count(Bytes.append(a, b)), bound), len: {Bytes.count(Bytes.append(a, b)) == Nat.add(Bytes.count(a), Bytes.count(b)) : Nat}) ->
    Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound):
  %len : Bytes.room(_, bound)
  fit

def shorter(+old: Nat, +new: Nat, +fuel: Nat, used: N.lt(new, old), enough: N.le(old, fuel)) -> N.lt(new, fuel):
  N.lt_of_lt_of_le(new, old, fuel, used, enough)

def reduced(~Payload: Data, ~items: Payload -> List<&1, Mp.Item>, +payload: Payload, +cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +next: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +j: U32,
    +ps: List<&2, Enc.Part>, +out: List<&2, Enc.Part>, +ca: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), full: Bytes.Facts(v, x), +enough: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +l: N.le(Rank.rank(st, v), f), +r: N.le(Rank.rank(st, Bytes.append(v, x)), g),
    +inside: N.le(U32.to_nat(j), Bytes.count(v)), +cost: N.lt(Rank.credit(next), Nat.add(Rank.credit(st), U32.to_nat(j))),
    ready: Ready(next, Slice.drop(v, j)), clean: Parts.Clean(out),
    fit: Parts.WithPending(out, Slice.drop(Bytes.append(v, x), j), Sim.width_of_bound(cfg)),
    stable: Advance.Stable(cfg, st, v, x),
    old: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{next, Bytes.wire(Slice.drop(v, j)), items(payload)} : Mp.Step},
    folded: {Mp.collect(List.reverse(&1, Mp.Item, items(payload)), Enc.parts(ps)) == Enc.parts(out) : List<&1, Mp.Part>},
    rec: Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  (+len, (text, valid)) = full
  +bound = Sim.width_of_bound(cfg)
  +joined = Bytes.append(v, x)
  +rest = Slice.drop(v, j)
  +big = Bytes.append(rest, x)
  +nf = Bytes.count(joined)
  +ns = Nat.add(Bytes.count(v), Bytes.count(x))
  +nk = Nat.add(Bytes.count(rest), Bytes.count(x))
  +jf = Lead.bound3(nf, bound, enough)
  +sum = next_fit(v, x, bound, jf, len)
  +less : N.le(Bytes.count(v), nf) = (
    %Equal.sym(Nat, nf, ns, len) : N.le(Bytes.count(v), _)
    N.le_add_right(Bytes.count(v), Bytes.count(x)))
  +cr = Cut.canonical(v, j, Slice.drop_facts(v, j, bound, ca, vf, wide))
  +rf = Bytes.room_le(nk, ns, bound, N.add_le_add_right(Bytes.count(rest), Bytes.count(v), Bytes.count(x), Slice.size_le(v, j, 4294967295)), sum)
  +cb = canonical_append(rest, x, Bytes.facts(rest, x, bound, cr, cx, rf, wide))
  +same = Limits.bridge(v, x, j, bound, ca, cx, wide, sum, inside)
  +smaller = Limits.smaller_cut(v, x, j, same)
  Advance.pair(~Payload, ~items, payload, cfg, f, g, st, v, x, ps, next, rest, out, cr, Size.room(v, j, bound, vf),
    cb, Bytes.room_le(Bytes.count(big), nf, bound, smaller, jf), old, stable, folded,
    rec(next, rest, out, cr, clean, ready, Limits.bound_cut(v, x, out, j, bound, same, fit), Limits.fuel_le(big, joined, bound, smaller, enough), rf,
      shorter(Rank.rank(st, v), Rank.rank(next, rest), f, Rank.cut(st, next, v, j, bound, ca, vf, wide, inside, cost), l),
      shorter(Rank.rank(st, joined), Rank.rank(next, big), g, Limits.rank_cut(st, next, v, x, j, bound, same, valid, jf, wide,
        N.le_trans(U32.to_nat(j), Bytes.count(v), nf, inside, less), cost), r)))
