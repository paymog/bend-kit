import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./wire-frame-proof.bend as Wire
import ./chunk-list-proof.bend as Chunks
import ./chunk-sim-proof.bend as Sim
import ./chunk-budget-proof.bend as Limits
import ./chunk-induction-proof.bend as Induct
import ./chunk-headers-proof.bend as Header
import ./decode-all-proof.bend as Lead
import ./delimiter-width-proof.bend as Width
import ./frame-fuel-proof.bend as Frame
import ./go-items-proof.bend as Go
import ./parser-step-proof.bend as Step
import ./collect-frame-proof.bend as Empty

def from_first(+b: String, +a: Bytes.View, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound)) ->
    {Chunks.first(b, Bytes.wire(a)) == Sim.parse(Sim.SimConfig{Wire.delimiter(b), B.count(Wire.delimiter(b), 0), bound, wide, nf, Width.fits_four(b, bound, nf),
      Width.word(b, bound, wide, nf), Width.credit(b, B.count(Wire.delimiter(b), 0), Width.word(b, bound, wide, nf))}, Frame.fuel_word(Bytes.append(Lead.lead(), a)),
      Mp.Pre{}, Bytes.append(Lead.lead(), a), Nil{}) : Chunks.State()}:
  +d = Wire.delimiter(b)
  +w = B.count(d, 0)
  +v = Bytes.append(Lead.lead(), a)
  %Equal.sym(Go.ResultItems(), Mp.feed(Mp.decoder(b), Bytes.wire(a)), Step.run(Mp.Pre{}, d, w, v), Lead.leading(a, b)) :
    {Mp.chunks.fed(_, Nil{}) == Go.run(Frame.fuel_word(v), Mp.Pre{}, d, w, v, Nil{}) : Chunks.State()}
  %Equal.sym(Go.ResultItems(), Step.run(Mp.Pre{}, d, w, v), Mp.go(Frame.fuel_word(v), d, w, Mp.More{Mp.Pre{}, Bytes.wire(v), Nil{}}), Lead.run_eq(v, d, w)) :
    {Mp.chunks.fed(_, Nil{}) == Go.run(Frame.fuel_word(v), Mp.Pre{}, d, w, v, Nil{}) : Chunks.State()}
  {==}

def count_sound(+v: Bytes.View, +n: Nat, +bound: Nat, len: {Bytes.count(v) == 2n+n : Nat}, fit: Chunks.Fit(n, bound)) -> Limits.FuelFits(v, bound):
  %Equal.sym(Nat, Bytes.count(v), 2n+n, len) : N.lt(Nat.add(_, 8n), bound)
  %Equal.sym(Nat, Nat.add(2n+n, 8n), Nat.add(n, 10n), Lead.ten(n)) : N.lt(_, bound)
  fit

def prefixed_room(+n: Nat, +bound: Nat, fit: Chunks.Fit(n, bound)) -> Bytes.room(2n+n, bound):
  +m = Nat.add(2n, n)
  Lead.bound3(m, bound, (%Equal.sym(Nat, Nat.add(m, 8n), Nat.add(n, 10n), Lead.ten(n)) : N.lt(_, bound); fit))

def input_room(+a: Bytes.View, +x: Bytes.View, +bound: Nat,
    len: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat}, fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound)) ->
    Bytes.room(Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), bound):
  %Equal.sym(Nat, Bytes.count(Bytes.append(Lead.lead(), a)), 2n+Bytes.count(a), len) : Bytes.room(Nat.add(_, Bytes.count(x)), bound)
  prefixed_room(Nat.add(Bytes.count(a), Bytes.count(x)), bound, fit)

def sum(+a: Bytes.View, +x: Bytes.View, len: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat},
    full: {Bytes.count(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)) : Nat}) ->
    {Bytes.count(Bytes.append(Bytes.append(Lead.lead(), a), x)) == 2n+Nat.add(Bytes.count(a), Bytes.count(x)) : Nat}:
  %Equal.sym(Nat, Bytes.count(Bytes.append(Bytes.append(Lead.lead(), a), x)), Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), full) :
    {_ == 2n+Nat.add(Bytes.count(a), Bytes.count(x)) : Nat}
  %Equal.sym(Nat, Bytes.count(Bytes.append(Lead.lead(), a)), 2n+Bytes.count(a), len) : {Nat.add(_, Bytes.count(x)) == 2n+Nat.add(Bytes.count(a), Bytes.count(x)) : Nat}
  {==}

def form(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound)) -> Sim.Config:
  +d = Wire.delimiter(b)
  +w = B.count(d, 0)
  +width = Width.word(b, bound, wide, nf)
  Sim.SimConfig{d, w, bound, wide, nf, Width.fits_four(b, bound, nf), width, Width.credit(b, w, width)}

def prefixed_assoc(+a: Bytes.View, +x: Bytes.View, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), fit: Bytes.room(2n+Nat.add(Bytes.count(a), Bytes.count(x)), bound)) ->
    {Bytes.wire(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Bytes.wire(Bytes.append(Lead.lead(), Bytes.append(a, x))) : B.Bytes}:
  +v = Bytes.append(Lead.lead(), a)
  %Bytes.bridge(v, x) : {_ == Bytes.wire(Bytes.append(Lead.lead(), Bytes.append(a, x))) : B.Bytes}
  %Bytes.bridge(Lead.lead(), Bytes.append(a, x)) : {B.append(Bytes.wire(v), Bytes.wire(x)) == _ : B.Bytes}
  %Bytes.bridge(Lead.lead(), a) : {B.append(_, Bytes.wire(x)) == B.append(Bytes.wire(Lead.lead()), Bytes.wire(Bytes.append(a, x))) : B.Bytes}
  %Bytes.bridge(a, x) : {B.append(B.append(Bytes.wire(Lead.lead()), Bytes.wire(a)), Bytes.wire(x)) == B.append(Bytes.wire(Lead.lead()), _) : B.Bytes}
  Bytes.assoc(Lead.lead(), a, x, bound, wide, Lead.lead_canonical(), ca, cx, fit)

def first_pair(+b: String, +cfg: Sim.Config, +a: Bytes.View, +x: Bytes.View,
    left: {Chunks.first(b, Bytes.wire(a)) == Sim.parse(cfg, Frame.fuel_word(Bytes.append(Lead.lead(), a)), Mp.Pre{}, Bytes.append(Lead.lead(), a), Nil{}) : Chunks.State()},
    right: {Chunks.first(b, Bytes.wire(Bytes.append(a, x))) == Sim.parse(cfg, Frame.fuel_word(Bytes.append(Lead.lead(), Bytes.append(a, x))), Mp.Pre{}, Bytes.append(Lead.lead(), Bytes.append(a, x)), Nil{}) : Chunks.State()},
    same: {Bytes.wire(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Bytes.wire(Bytes.append(Lead.lead(), Bytes.append(a, x))) : B.Bytes},
    sim: Sim.Goal(cfg, Frame.fuel_word(Bytes.append(Lead.lead(), a)), Frame.fuel_word(Bytes.append(Bytes.append(Lead.lead(), a), x)), Mp.Pre{}, Bytes.append(Lead.lead(), a), x, Nil{})) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +v = Bytes.append(Lead.lead(), a)
  +t = Bytes.append(v, x)
  +rhs = Bytes.append(Lead.lead(), Bytes.append(a, x))
  +f = Frame.fuel_word(v)
  %Equal.sym(Chunks.State(), Chunks.first(b, Bytes.wire(a)), Sim.parse(cfg, f, Mp.Pre{}, v, Nil{}), left) :
    {Mp.chunks.step(_, Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}
  %Equal.sym(Chunks.State(), Chunks.first(b, Bytes.wire(Bytes.append(a, x))), Sim.parse(cfg, Frame.fuel_word(rhs), Mp.Pre{}, rhs, Nil{}), right) :
    {Mp.chunks.step(Sim.parse(cfg, f, Mp.Pre{}, v, Nil{}), Bytes.wire(x)) == _ : Chunks.State()}
  %Sim.native_wire(cfg, Mp.Pre{}, t, rhs, Nil{}, same) :
    {Mp.chunks.step(Sim.parse(cfg, f, Mp.Pre{}, v, Nil{}), Bytes.wire(x)) == _ : Chunks.State()}
  sim

def initial(+cfg: Sim.Config, caps: Header.Caps, +v: Bytes.View, +x: Bytes.View, cv: Bytes.Canonical(v), cx: Bytes.Canonical(x),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    left: Limits.FuelFits(v, Sim.width_of_bound(cfg)), +right: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg)))) ->
    Sim.Goal(cfg, Frame.fuel_word(v), Frame.fuel_word(Bytes.append(v, x)), Mp.Pre{}, v, x, Nil{}):
  +t = Bytes.append(v, x)
  +bound = Sim.width_of_bound(cfg)
  Induct.go(Frame.fuel_word(v), Frame.fuel_word(t), cfg, caps, Mp.Pre{}, v, x, Nil{}, cv, cx, Empty.empty_clean(), Unit{},
    Lead.bound3(Bytes.count(t), bound, right), right, room, wide, four, needle, width, credit,
    Sim.native_rank(Mp.Pre{}, v, bound, wide, left), Sim.native_rank(Mp.Pre{}, t, bound, wide, right))

def prove(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    +ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x), +vl: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat},
    vr: Bytes.room(Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), bound),
    +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound), cv: Bytes.Canonical(Bytes.append(Lead.lead(), a)),
    tl: {Bytes.count(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)) : Nat}) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +v = Bytes.append(Lead.lead(), a)
  +t = Bytes.append(v, x)
  +cfg = form(b, bound, wide, nf)
  +w = B.count(Wire.delimiter(b), 0)
  +n = Nat.add(Bytes.count(a), Bytes.count(x))
  +full = count_sound(t, n, bound, sum(a, x, vl, tl), fit)
  +part = count_sound(v, Bytes.count(a), bound, vl, Chunks.smaller(Bytes.count(a), n, bound, N.le_add_right(Bytes.count(a), Bytes.count(x)), fit))
  +width = Width.word(b, bound, wide, nf)
  first_pair(b, cfg, a, x, from_first(b, a, bound, wide, nf), from_first(b, Bytes.append(a, x), bound, wide, nf),
    prefixed_assoc(a, x, bound, wide, ca, cx, prefixed_room(n, bound, fit)),
    initial(cfg, Header.max_caps(), v, x, cv, cx, vr, part, full, wide, Width.fits_four(b, bound, nf), nf, width, Width.credit(b, w, width)))

def conclude(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), len: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat},
    room: Bytes.room(Nat.add(Bytes.count(Bytes.append(Lead.lead(), a)), Bytes.count(x)), bound), fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound),
    cv: Bytes.Canonical(Bytes.append(Lead.lead(), a)), last: Bytes.Facts(Bytes.append(Lead.lead(), a), x)) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  (tl, (text, clean)) = last
  prove(b, bound, wide, nf, a, x, ca, cx, len, room, fit, cv, tl)

def finish(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x), +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound),
    first_facts: Bytes.Facts(Lead.lead(), a)) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  (+len, (text, +cv)) = first_facts
  +v = Bytes.append(Lead.lead(), a)
  +room = input_room(a, x, bound, len, fit)
  conclude(b, bound, wide, nf, a, x, ca, cx, len, room, fit, cv, Bytes.facts(v, x, bound, cv, cx, room, wide))

def merge(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    +ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), +fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound)) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +n = Nat.add(Bytes.count(a), Bytes.count(x))
  finish(b, bound, wide, nf, a, x, ca, cx, fit, Bytes.facts(Lead.lead(), a, bound, Lead.lead_canonical(), ca,
    prefixed_room(Bytes.count(a), bound, Chunks.smaller(Bytes.count(a), n, bound, N.le_add_right(Bytes.count(a), Bytes.count(x)), fit)), wide))
