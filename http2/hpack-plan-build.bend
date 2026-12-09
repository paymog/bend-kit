import Base
import ./hpack.bend as Hp
import ./hpack-field-round.bend as Round
import ./hpack-field-plan.bend as Plan
import ./hpack-field-pair.bend as Pair
import ./hpack-dynamic-index.bend as Index
import ./hpack-budgets.bend as Budget
import ./hpack-wire-size.bend as Size
import ./hpack-table-length.bend as Length
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Valid(+huff: Bool, xs: List<&2, Hp.Field>, +limit: Nat, +cap: U32) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{f, tail}: Round.Valid(huff, f, limit, cap) & Valid(huff, tail, limit, cap)

def Later(+xs: List<&2, Hp.Field>, +huff: Bool, +st: Hp.State, +limit: Nat) -> Type:
  @+enc: Hp.State -> @+dec: Hp.State -> Pair.Same(enc, dec) -> {Hp.decode.ready(dec) == True{} : Bool} ->
    Budget.TableFits(Length.count(xs), enc, limit) -> Index.Modes(Index.entries(enc)) -> Plan.Plan(xs, huff, enc, dec)

def next(+xs: List<&2, Hp.Field>, +huff: Bool, +st: Hp.State, +limit: Nat, +enc: Hp.State, +dec: Hp.State,
    budget: Budget.TableFits(1n+Length.count(xs), st, limit), modes: Index.Modes(Index.entries(st)), later: Pair.Later(st, enc, dec),
    run: Later(xs, huff, st, limit)) -> Plan.Plan(xs, huff, enc, dec):
  (same, (ready, (grows, keep))) = later
  run(enc, dec, same, ready, Budget.table.next(Length.count(xs), st, enc, limit, grows, budget), keep(modes))

def cons(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, width: MNat.le(lim, Lemmas.pow2(32n)),
    fit: MNat.lt(Nat.add(Size.line(huff, f), 3n), lim), +budget: Budget.TableFits(1n+Length.count(xs), enc, lim),
    cap_eq: {cap == 4294967295 : U32}, valid: Round.Valid(huff, f, lim, cap), run: Later(xs, huff, enc, lim),
    modes: Index.Modes(Index.entries(enc)) & Index.Modes(Index.entries(enc))) -> Plan.Plan(Con{f, xs}, huff, enc, dec):
  (here, rest) = modes
  Plan.cons(f, xs, huff, enc, dec, Round.field(f, huff, enc, dec, lim, cap, same, ready, width, fit, cap_eq, valid,
      Budget.table.now(1n+Length.count(xs), enc, lim, budget), here),
    +en => +dn => later => next(xs, huff, enc, lim, en, dn, budget, rest, later, run))

def step(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, width: MNat.le(lim, Lemmas.pow2(32n)),
    budget: Budget.TableFits(1n+Length.count(xs), enc, lim), cap_eq: {cap == 4294967295 : U32}, valid: Round.Valid(huff, f, lim, cap),
    more: MNat.lt(Nat.add(Size.fields(huff, xs), 3n), lim) -> Later(xs, huff, enc, lim), modes: Index.Modes(Index.entries(enc)),
    bounds: MNat.lt(Nat.add(Size.line(huff, f), 3n), lim) & MNat.lt(Nat.add(Size.fields(huff, xs), 3n), lim)) -> Plan.Plan(Con{f, xs}, huff, enc, dec):
  (head, tail) = bounds
  cons(f, xs, huff, enc, dec, lim, cap, same, ready, width, head, budget, cap_eq, valid, more(tail), Round.clone(Index.entries(enc), modes))

def build(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    fit: MNat.lt(Nat.add(Size.fields(huff, xs), 3n), lim), budget: Budget.TableFits(Length.count(xs), enc, lim),
    +cap_eq: {cap == 4294967295 : U32}, valid: Valid(huff, xs, lim, cap), modes: Index.Modes(Index.entries(enc))) -> Plan.Plan(xs, huff, enc, dec):
  match xs:
    case Nil{}: Plan.nil(huff, enc, dec, same)
    case Con{+f, +tail}:
      (head, rest) = valid
      step(f, tail, huff, enc, dec, lim, cap, same, ready, width, budget, cap_eq, head,
        then => +en => +dn => synced => ready => table => live => build(tail, huff, en, dn, lim, cap, synced, ready, width, then, table, cap_eq, rest, live),
        modes, Budget.add(Size.line(huff, f), Size.fields(huff, tail), lim, fit))
