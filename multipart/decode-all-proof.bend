import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-wire-proof.bend as Packet
import ./encode-frame-proof.bend as Enc
import ./wire-frame-proof.bend as Wire
import ./decode-run-proof.bend as Run
import ./decode-start-proof.bend as Start
import ./parser-step-proof.bend as Step
import ./frame-fuel-proof.bend as Fuel
import ./collect-frame-proof.bend as Collect

def lead() -> Bytes.View:
  Slice.packed("\r\n")

def lead_canonical() -> Bytes.Canonical(lead()):
  {==}

def leading(+v: Bytes.View, +b: String) ->
    {Mp.feed(Mp.decoder(b), Bytes.wire(v)) == Step.run(Mp.Pre{}, Wire.delimiter(b), B.count(Wire.delimiter(b), 0), Bytes.append(lead(), v)) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  +d = Wire.delimiter(b)
  +dlen = B.count(d, 0)
  %Equal.sym(B.Bytes, B.from_string("\r\n"), Bytes.wire(lead()), Slice.from_string("\r\n")) :
    {Mp.feed(Mp.Dec{d, dlen, Mp.Pre{}, _}, Bytes.wire(v)) == Step.run(Mp.Pre{}, d, dlen, Bytes.append(lead(), v)) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  Step.feed(Mp.Pre{}, d, dlen, lead(), v)

def word_start(+ps: List<&2, Enc.Part>, +v: Bytes.View, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, +nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    allowed: Enc.Allowed(ps, Wire.delimiter(b), bound), lossless: Wire.Lossless(ps, b), capped: Run.Capped(ps, cap),
    +text: {Bytes.observe(v) == Wire.delimiter(b) ++ Wire.following(ps, b) : String}, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    fuel_fit: N.lt(Nat.add(Bytes.count(v), 8n), bound)) ->
    {Mp.go(Fuel.fuel_word(v), Wire.delimiter(b), B.count(Wire.delimiter(b), 0), Mp.More{Mp.Pre{}, Bytes.wire(v), Nil{}}) ==
      Run.done(Wire.delimiter(b), B.count(Wire.delimiter(b), 0), Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  +d = Wire.delimiter(b)
  +dlen = B.count(d, 0)
  +extra = Fuel.surplus(v, ps)
  +e = Fuel.split(v, ps, Fuel.enough(v, ps, b, bound, text, Bytes.visible_length(v, bound, valid, room, wide), fuel_fit, wide))
  %Equal.sym(Nat, Fuel.fuel_word(v), 1n+Nat.add(Run.need(ps), extra), e) :
    {Mp.go(_, d, dlen, Mp.More{Mp.Pre{}, Bytes.wire(v), Nil{}}) == Run.done(d, dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  Start.start(ps, extra, v, b, dlen, bound, cap, wide, cap_actual, nf, nf4, Start.count(d, bound, wide, nf), allowed, lossless, capped, text, valid, room)

def run_eq(v: Bytes.View, +d: String, +dlen: U32) ->
    {Step.run(Mp.Pre{}, d, dlen, v) == Mp.go(Fuel.fuel_word(v), d, dlen, Mp.More{Mp.Pre{}, Bytes.wire(v), Nil{}}) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  Bytes.View{n, t} = v
  {==}

def bound3(+n: Nat, +bound: Nat, fit: N.lt(Nat.add(n, 8n), bound)) -> Bytes.room(n, bound):
  N.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(n, 8n), bound, N.add_le_add_left(3n, 8n, n, {==}), fit)

def ten(+n: Nat) -> {Nat.add(2n+n, 8n) == Nat.add(n, 10n) : Nat}:
  Equal.trans(Nat, Nat.add(2n+n, 8n), 10n+n, Nat.add(n, 10n), N.add_comm(2n+n, 8n), N.add_comm(10n, n))

def feed_exact(+ps: List<&2, Enc.Part>, +v: Bytes.View, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    allowed: Enc.Allowed(ps, Wire.delimiter(b), bound), lossless: Wire.Lossless(ps, b), capped: Run.Capped(ps, cap),
    size: {Bytes.count(v) == String.length(Wire.text(ps, b)) : Nat}, source: {Bytes.observe(v) == Wire.text(ps, b) : String},
    whole_fit: N.lt(Nat.add(String.length(Wire.text(ps, b)), 10n), bound), joined: Bytes.Facts(lead(), v)) ->
    {Mp.feed(Mp.decoder(b), Bytes.wire(v)) == Run.done(Wire.delimiter(b), B.count(Wire.delimiter(b), 0), Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  (len, (joined_text, canonical)) = joined
  +whole = Bytes.append(lead(), v)
  +d = Wire.delimiter(b)
  +dlen = B.count(d, 0)
  +s = Wire.text(ps, b)
  +n = String.length(s)
  +fit : N.lt(Nat.add(Bytes.count(whole), 8n), bound) = (
    %Equal.sym(Nat, Bytes.count(whole), 2n+Bytes.count(v), len) : N.lt(Nat.add(_, 8n), bound)
    %Equal.sym(Nat, Bytes.count(v), n, size) : N.lt(Nat.add(2n+_, 8n), bound)
    %Equal.sym(Nat, Nat.add(2n+n, 8n), Nat.add(n, 10n), ten(n)) : N.lt(_, bound)
    whole_fit)
  +text : {Bytes.observe(whole) == d ++ Wire.following(ps, b) : String} = (
    %Equal.sym(String, Bytes.observe(whole), "\r\n" ++ Bytes.observe(v), joined_text) : {_ == d ++ Wire.following(ps, b) : String}
    %Equal.sym(String, Bytes.observe(v), s, source) : {"\r\n" ++ _ == d ++ Wire.following(ps, b) : String}
    Wire.prefixed(ps, b))
  %Equal.sym(Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>, Mp.feed(Mp.decoder(b), Bytes.wire(v)), Step.run(Mp.Pre{}, d, dlen, whole), leading(v, b)) :
    {_ == Run.done(d, dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  %Equal.sym(Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>, Step.run(Mp.Pre{}, d, dlen, whole),
      Mp.go(Fuel.fuel_word(whole), d, dlen, Mp.More{Mp.Pre{}, Bytes.wire(whole), Nil{}}), run_eq(whole, d, dlen)) :
    {_ == Run.done(d, dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  word_start(ps, whole, b, bound, cap, wide, cap_actual, nf, nf4, allowed, lossless, capped, text, canonical, bound3(Bytes.count(whole), bound, fit), fit)

def decode_split(+ps: List<&2, Enc.Part>, +v: Bytes.View, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    both: Enc.Allowed(ps, Wire.delimiter(b), bound) & Enc.Allowed(ps, Wire.delimiter(b), bound), lossless: Wire.Lossless(ps, b), capped: Run.Capped(ps, cap),
    +fit: N.lt(Nat.add(String.length(Wire.text(ps, b)), 10n), bound), packet: Packet.Explained(v, Wire.text(ps, b))) ->
    {Mp.decode(b, Bytes.wire(v)) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}:
  (allowed, collect) = both
  (+len, (text, valid)) = packet
  +d = Wire.delimiter(b)
  +dlen = B.count(d, 0)
  +n = String.length(Wire.text(ps, b))
  +room : Bytes.room(Nat.add(Bytes.count(lead()), Bytes.count(v)), bound) = (
    %Equal.sym(Nat, Bytes.count(v), n, len) : Bytes.room(Nat.add(2n, _), bound)
    bound3(2n+n, bound, (%Equal.sym(Nat, Nat.add(2n+n, 8n), Nat.add(n, 10n), ten(n)) : N.lt(_, bound); fit)))
  fired = feed_exact(ps, v, b, bound, cap, wide, cap_actual, nf, nf4, allowed, lossless, capped, len, text, fit,
    Bytes.facts(lead(), v, bound, lead_canonical(), valid, room, wide))
  %Equal.sym(Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>, Mp.feed(Mp.decoder(b), Bytes.wire(v)), Run.done(d, dlen, Run.items_rev(ps, Nil{})), fired) :
    {Mp.chunks.end(Mp.chunks.fed(_, Nil{})) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}
  Collect.finish(ps, d, dlen, bound, wide, collect)
