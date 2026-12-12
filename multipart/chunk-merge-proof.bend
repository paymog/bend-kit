import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./wire-frame-proof.bend as Wire
import ./chunk-list-proof.bend as Chunks
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./chunk-induction-proof.bend as Induct
import ./header-parameters-proof.bend as Head
import ./decode-all-proof.bend as Lead
import ./frame-fuel-proof.bend as Frame
import ./delimiter-width-proof.bend as Width
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./chunk-first-proof.bend as First

def prove(caps: Head.Caps, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    +ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x), +vl: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat},
    vr: Bytes.room(Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), bound),
    +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound), cv: Bytes.Canonical(Bytes.append(Lead.lead(), a)),
    tl: {Bytes.count(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)) : Nat}) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +v = Bytes.append(Lead.lead(), a)
  +t = Bytes.append(v, x)
  +cfg = First.form(b, bound, wide, nf)
  +n = Nat.add(Bytes.count(a), Bytes.count(x))
  full : Limits.FuelFits(t, bound) = First.count_sound(t, n, bound, First.sum(a, x, vl, tl), fit)
  part : Limits.FuelFits(v, bound) = First.count_sound(v, Bytes.count(a), bound, vl, Chunks.smaller(Bytes.count(a), n, bound, N.le_add_right(Bytes.count(a), Bytes.count(x)), fit))
  word : N.le(Sim.width_of_bound(cfg), L.pow2(32n)) =
    First.cast_le(Sim.width_of_bound(cfg), bound, L.pow2(32n), First.bound_eq(b, bound, wide, nf), wide)
  sim : Sim.Goal(cfg, Frame.fuel_word(v), Frame.fuel_word(t), Mp.Pre{}, v, x, Nil{}) =
    Induct.native(cfg, caps, v, x, cv, cx, vr, part, full, word, Width.fits_four(b, bound, nf), nf,
      Width.word(b, bound, wide, nf), Width.credit(b, B.count(Wire.delimiter(b), 0), Width.word(b, bound, wide, nf)))
  First.paired(b, bound, wide, nf, a, x, ca, cx, fit, sim)

def conclude(caps: Head.Caps, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), len: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat},
    room: Bytes.room(Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), bound), fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound),
    cv: Bytes.Canonical(Bytes.append(Lead.lead(), a)), last: Bytes.Facts(Bytes.append(Lead.lead(), a), x)) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  (tl, (text, clean)) = last
  prove(caps, b, bound, wide, nf, a, x, ca, cx, len, room, fit, cv, tl)

def finish(caps: Head.Caps, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x), +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound),
    first_facts: First.PrefixFacts<a>) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  First.Prefixed{+len, +cv} = first_facts
  +v = Bytes.append(Lead.lead(), a)
  +room = First.input_room(a, x, bound, len, fit)
  facts : Bytes.Facts(v, x) = Bytes.facts(v, x, bound, cv, cx, room, wide)
  conclude(caps, b, bound, wide, nf, a, x, ca, cx, len, room, fit, cv, facts)

def merge(caps: Head.Caps, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    +ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound)) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +n = Nat.add(Bytes.count(a), Bytes.count(x))
  +small = Chunks.smaller(Bytes.count(a), n, bound, N.le_add_right(Bytes.count(a), Bytes.count(x)), fit)
  initial : Bytes.Facts(Lead.lead(), a) =
    Bytes.facts(Lead.lead(), a, bound, Lead.lead_canonical(), ca, First.prefixed_room(Bytes.count(a), bound, small), wide)
  finish(caps, b, bound, wide, nf, a, x, ca, cx, fit, First.prefix_facts(a, initial))
