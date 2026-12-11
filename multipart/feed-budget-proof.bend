import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./step-rank-proof.bend as Rank
import ./delimiter-rank-proof.bend as Delim
import ./header-rank-proof.bend as Header
import ./after-rank-proof.bend as After
import ./feed-fuel-proof.bend as Fuel
import ./frame-fuel-proof.bend as Frame

def progress(st: Mp.Stage, +v: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(String.length(d), bound), nf4: N.lt(4n, bound), width: {U32.to_nat(dlen) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(dlen))) ->
    Rank.Outcome<Mp.step(st, d, dlen, Bytes.wire(v), out), Rank.rank(st, v), bound>:
  match st:
    case Mp.Pre{}: Delim.progress(True{}, v, d, dlen, out, bound, valid, room, wide, nf, width, credit)
    case Mp.Content{}: Delim.progress(False{}, v, d, dlen, out, bound, valid, room, wide, nf, width, credit)
    case Mp.Heads{}: Header.progress(v, d, dlen, out, bound, valid, room, wide, nf4)
    case Mp.After{}: After.progress(v, d, dlen, out, bound, valid, room, wide)
    case Mp.End{}: Rank.Paused{Mp.End{}, B.new(0), out, {==}}

def Settled(+fuel: Nat, +d: String, +dlen: U32, -step: Mp.Step) -> Type:
  {Fuel.settled(fuel, d, dlen, step) == True{} : Bool}

def Recur(+fuel: Nat, +d: String, +dlen: U32, +bound: Nat) -> Type:
  @+st:Mp.Stage -> @+v:Bytes.View -> @-out:List<&1, Mp.Item> ->
    Bytes.Canonical(v) -> Bytes.room(Bytes.count(v), bound) -> N.lt(Rank.rank(st, v), fuel) ->
    Settled(fuel, d, dlen, Mp.More{st, Bytes.wire(v), out})

def failure(fuel: Nat, +d: String, +dlen: U32, +err: String) -> Settled(fuel, d, dlen, Mp.Bad{err}):
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def pause(fuel: Nat, +d: String, +dlen: U32, +st: Mp.Stage, -buf: B.Bytes, -items: List<&1, Mp.Item>) ->
    Settled(fuel, d, dlen, Mp.Pause{st, buf, items}):
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def consume(+fuel: Nat, +d: String, +dlen: U32, +rank: Nat, +bound: Nat, -s: Mp.Step, lim: N.le(rank, fuel),
    outcome: Rank.Outcome<s, rank, bound>, rec: Recur(fuel, d, dlen, bound)) -> Settled(fuel, d, dlen, s):
  match outcome:
    case Rank.Failed{err, e}:
      %Equal.sym(Mp.Step, s, Mp.Bad{err}, e) : Settled(fuel, d, dlen, _)
      failure(fuel, d, dlen, err)
    case Rank.Paused{st, pending, items, e}:
      %Equal.sym(Mp.Step, s, Mp.Pause{st, pending, items}, e) : Settled(fuel, d, dlen, _)
      pause(fuel, d, dlen, st, pending, items)
    case Rank.Advanced{+st, +rest, items, e, clean, fit, less}:
      %Equal.sym(Mp.Step, s, Mp.More{st, Bytes.wire(rest), items}, e) : Settled(fuel, d, dlen, _)
      rec(st, rest, items, clean, fit, N.lt_of_lt_of_le(Rank.rank(st, rest), rank, fuel, less, lim))

def settle(fuel: Nat, +st: Mp.Stage, +v: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(d), bound),
    +nf4: N.lt(4n, bound), +width: {U32.to_nat(dlen) == String.length(d) : Nat}, +credit: N.lt(2n, U32.to_nat(dlen)),
    lim: N.lt(Rank.rank(st, v), fuel)) -> Settled(fuel, d, dlen, Mp.More{st, Bytes.wire(v), out}):
  match fuel:
    case 0n: Empty.absurd(Settled(0n, d, dlen, Mp.More{st, Bytes.wire(v), out}), N.lt_zero(Rank.rank(st, v))(lim))
    case 1n+ +p:
      consume(p, d, dlen, Rank.rank(st, v), bound, Mp.step(st, d, dlen, Bytes.wire(v), out),
        N.le_of_lt_succ(Rank.rank(st, v), p, lim), progress(st, v, d, dlen, out, bound, valid, room, wide, nf, nf4, width, credit),
        s => tail => items => clean => fit => less => settle(p, s, tail, d, dlen, items, bound, clean, fit, wide, nf, nf4, width, credit, less))

def actual(+st: Mp.Stage, +v: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    nf4: N.lt(4n, bound), width: {U32.to_nat(dlen) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(dlen)),
    fit: N.lt(Nat.add(Bytes.count(v), 8n), bound)) ->
    Settled(Frame.fuel_word(v), d, dlen, Mp.More{st, Bytes.wire(v), out}):
  +n = Nat.add(Bytes.count(v), 8n)
  %Equal.sym(Nat, Frame.fuel_word(v), n, Frame.exact(v, bound, fit, wide)) :
    Settled(_, d, dlen, Mp.More{st, Bytes.wire(v), out})
  settle(n, st, v, d, dlen, out, bound, valid, room, wide, nf, nf4, width, credit, Rank.enough(st, v))
