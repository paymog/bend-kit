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
import ./decode-all-proof.bend as Lead
import ./delimiter-width-proof.bend as Width
import ./frame-fuel-proof.bend as Frame
import ./go-items-proof.bend as Go
import ./parser-step-proof.bend as Step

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
  fuel : N.lt(Nat.add(m, 8n), bound) = (
    %Equal.sym(Nat, Nat.add(m, 8n), Nat.add(n, 10n), Lead.ten(n)) : N.lt(_, bound)
    fit)
  Lead.bound3(m, bound, fuel)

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

def joined_assoc(+lead: Bytes.View, +a: Bytes.View, +x: Bytes.View, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    cl: Bytes.Canonical(lead), ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), fit: Bytes.room(Nat.add(Bytes.count(lead), Nat.add(Bytes.count(a), Bytes.count(x))), bound)) ->
    {Bytes.wire(Bytes.append(Bytes.append(lead, a), x)) == Bytes.wire(Bytes.append(lead, Bytes.append(a, x))) : B.Bytes}:
  +v = Bytes.append(lead, a)
  %Bytes.bridge(v, x) : {_ == Bytes.wire(Bytes.append(lead, Bytes.append(a, x))) : B.Bytes}
  %Bytes.bridge(lead, Bytes.append(a, x)) : {B.append(Bytes.wire(v), Bytes.wire(x)) == _ : B.Bytes}
  %Bytes.bridge(lead, a) : {B.append(_, Bytes.wire(x)) == B.append(Bytes.wire(lead), Bytes.wire(Bytes.append(a, x))) : B.Bytes}
  %Bytes.bridge(a, x) : {B.append(B.append(Bytes.wire(lead), Bytes.wire(a)), Bytes.wire(x)) == B.append(Bytes.wire(lead), _) : B.Bytes}
  Bytes.assoc(lead, a, x, bound, wide, cl, ca, cx, fit)

def prefixed_assoc(+a: Bytes.View, +x: Bytes.View, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound)) ->
    {Bytes.wire(Bytes.append(Bytes.append(Lead.lead(), a), x)) == Bytes.wire(Bytes.append(Lead.lead(), Bytes.append(a, x))) : B.Bytes}:
  +n = Nat.add(Bytes.count(a), Bytes.count(x))
  room : Bytes.room(Nat.add(Bytes.count(Lead.lead()), n), bound) = prefixed_room(n, bound, fit)
  joined_assoc(Lead.lead(), a, x, bound, wide, Lead.lead_canonical(), ca, cx, room)

def transport(+x: Bytes.View, -a: Chunks.State(), -b: Chunks.State(), -p: Chunks.State(), -q: Chunks.State(),
    left: {a == p : Chunks.State()}, right: {b == q : Chunks.State()},
    step: {Mp.chunks.step(p, Bytes.wire(x)) == q : Chunks.State()}) ->
    {Mp.chunks.step(a, Bytes.wire(x)) == b : Chunks.State()}:
  full : {Mp.chunks.step(a, Bytes.wire(x)) == q : Chunks.State()} =
    Equal.trans(Chunks.State(), Mp.chunks.step(a, Bytes.wire(x)), Mp.chunks.step(p, Bytes.wire(x)), q,
      Equal.cong(Chunks.State(), Chunks.State(), s => Mp.chunks.step(s, Bytes.wire(x)), a, p, left), step)
  Equal.trans(Chunks.State(), Mp.chunks.step(a, Bytes.wire(x)), q, b, full, Equal.sym(Chunks.State(), b, q, right))

def append_result(+cfg: Sim.Config, +v: Bytes.View, +x: Bytes.View, +rhs: Bytes.View,
    same: {Bytes.wire(Bytes.append(v, x)) == Bytes.wire(rhs) : B.Bytes},
    sim: Sim.Goal(cfg, Frame.fuel_word(v), Frame.fuel_word(Bytes.append(v, x)), Mp.Pre{}, v, x, Nil{})) ->
    {Mp.chunks.step(Sim.parse(cfg, Frame.fuel_word(v), Mp.Pre{}, v, Nil{}), Bytes.wire(x)) ==
      Sim.parse(cfg, Frame.fuel_word(rhs), Mp.Pre{}, rhs, Nil{}) : Chunks.State()}:
  %Sim.native_wire(cfg, Mp.Pre{}, Bytes.append(v, x), rhs, Nil{}, same) :
    {Mp.chunks.step(Sim.parse(cfg, Frame.fuel_word(v), Mp.Pre{}, v, Nil{}), Bytes.wire(x)) == _ : Chunks.State()}
  sim

def first_pair(+cfg: Sim.Config, +v: Bytes.View, +x: Bytes.View, +rhs: Bytes.View,
    -p0: Chunks.State(), -q0: Chunks.State(),
    left: {p0 == Sim.parse(cfg, Frame.fuel_word(v), Mp.Pre{}, v, Nil{}) : Chunks.State()},
    right: {q0 == Sim.parse(cfg, Frame.fuel_word(rhs), Mp.Pre{}, rhs, Nil{}) : Chunks.State()},
    same: {Bytes.wire(Bytes.append(v, x)) == Bytes.wire(rhs) : B.Bytes},
    sim: Sim.Goal(cfg, Frame.fuel_word(v), Frame.fuel_word(Bytes.append(v, x)), Mp.Pre{}, v, x, Nil{})) ->
    {Mp.chunks.step(p0, Bytes.wire(x)) == q0 : Chunks.State()}:
  transport(x, p0, q0, Sim.parse(cfg, Frame.fuel_word(v), Mp.Pre{}, v, Nil{}), Sim.parse(cfg, Frame.fuel_word(rhs), Mp.Pre{}, rhs, Nil{}),
    left, right, append_result(cfg, v, x, rhs, same, sim))


def paired(+b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +a: Bytes.View, +x: Bytes.View,
    ca: Bytes.Canonical(a), cx: Bytes.Canonical(x), fit: Chunks.Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound),
    sim: Sim.Goal(form(b, bound, wide, nf), Frame.fuel_word(Bytes.append(Lead.lead(), a)), Frame.fuel_word(Bytes.append(Bytes.append(Lead.lead(), a), x)),
      Mp.Pre{}, Bytes.append(Lead.lead(), a), x, Nil{})) ->
    {Mp.chunks.step(Chunks.first(b, Bytes.wire(a)), Bytes.wire(x)) == Chunks.first(b, Bytes.wire(Bytes.append(a, x))) : Chunks.State()}:
  +cfg = form(b, bound, wide, nf)
  +v = Bytes.append(Lead.lead(), a)
  +merged = Bytes.append(a, x)
  +rhs = Bytes.append(Lead.lead(), merged)
  -before = Chunks.first(b, Bytes.wire(a))
  -after = Chunks.first(b, Bytes.wire(merged))
  left : {before == Sim.parse(cfg, Frame.fuel_word(v), Mp.Pre{}, v, Nil{}) : Chunks.State()} = from_first(b, a, bound, wide, nf)
  right : {after == Sim.parse(cfg, Frame.fuel_word(rhs), Mp.Pre{}, rhs, Nil{}) : Chunks.State()} = from_first(b, merged, bound, wide, nf)
  wire : {Bytes.wire(Bytes.append(v, x)) == Bytes.wire(rhs) : B.Bytes} = prefixed_assoc(a, x, bound, wide, ca, cx, fit)
  first_pair(cfg, v, x, rhs, before, after, left, right, wire, sim)

def bound_eq(+b: String, +bound: Nat, wide: N.le(bound, L.pow2(32n)), needle: N.lt(String.length(Wire.delimiter(b)), bound)) ->
    {Sim.width_of_bound(form(b, bound, wide, needle)) == bound : Nat}:
  {==}

def cast_le(+a: Nat, +b: Nat, +ceiling: Nat, same: {a == b : Nat}, h: N.le(b, ceiling)) -> N.le(a, ceiling):
  %Equal.sym(Nat, a, b, same) : N.le(_, ceiling)
  h

type PrefixFacts<-a: Bytes.View> is Data:
  Prefixed{len: {Bytes.count(Bytes.append(Lead.lead(), a)) == 2n+Bytes.count(a) : Nat}, clean: Bytes.Canonical(Bytes.append(Lead.lead(), a))}

def prefix_facts(+a: Bytes.View, h: Bytes.Facts(Lead.lead(), a)) -> PrefixFacts<a>:
  (len, (text, clean)) = h
  Prefixed{len, clean}
