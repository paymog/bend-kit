import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-resources@0.1.0.0/resources.bend as Res
import ./ledger.bend as Ledger

def state(capacity: Nat, +held: Nat, completed: Nat, rejected: Nat) -> Ledger.Ledger:
  Ledger.Ledger{Res.Pool{0n, capacity, held}, Res.Grant{0n, held}, completed, rejected}

def snapshot(counted: Ledger.Counts & Ledger.Ledger) -> Ledger.Counts:
  (counts, kept) = counted
  counts

def view(ledger: Ledger.Ledger) -> Ledger.Counts:
  snapshot(Ledger.counts(ledger))

def give(value: Maybe<&1, Ledger.Ledger>) -> Maybe<&1, Ledger.Ledger>:
  match value:
    case None{}:
      None{}
    case Some{ledger}:
      Ledger.give(ledger)

def bounded(value: Maybe<&1, Ledger.Ledger>) -> Data:
  match value:
    case None{}:
      Unit
    case Some{Ledger.Ledger{Res.Pool{owner, capacity, held}, lent, completed, rejected}}:
      MNat.le(held, capacity)

law empty_give:
  for c: Nat
  for d: Nat
  for r: Nat
  {Ledger.give(state(c, 0n, d, r)) == None{} : Maybe<&1, Ledger.Ledger>}

law lend_admits:
  for c: Nat
  for h: Nat
  for d: Nat
  for r: Nat
  for fits: MNat.le(Nat.add(h, 1n), c)
  {Ledger.lend(state(c, h, d, r)) == Some{state(c, Nat.add(h, 1n), d, r)} : Maybe<&1, Ledger.Ledger>}

law give_releases:
  for c: Nat
  for h: Nat
  for d: Nat
  for r: Nat
  {Ledger.give(state(c, 1n+h, d, r)) == Some{state(c, h, 1n+d, r)} : Maybe<&1, Ledger.Ledger>}

law lend_give:
  for c: Nat
  for h: Nat
  for d: Nat
  for r: Nat
  for fits: MNat.le(Nat.add(h, 1n), c)
  {give(Ledger.lend(state(c, h, d, r))) == Some{state(c, h, 1n+d, r)} : Maybe<&1, Ledger.Ledger>}

law full_lend:
  for c: Nat
  for d: Nat
  for r: Nat
  {Ledger.lend(state(c, c, d, r)) == None{} : Maybe<&1, Ledger.Ledger>}

law lend_bounded:
  for c: Nat
  for h: Nat
  for d: Nat
  for r: Nat
  for valid: MNat.le(h, c)
  bounded(Ledger.lend(state(c, h, d, r)))

law give_bounded:
  for c: Nat
  for h: Nat
  for d: Nat
  for r: Nat
  for valid: MNat.le(h, c)
  bounded(Ledger.give(state(c, h, d, r)))

type Op is Data:
  Lend{}
  Give{}
  Refuse{}

def step(op: Op, ledger: Ledger.Ledger) -> Maybe<&1, Ledger.Ledger>:
  match op:
    case Lend{}: Ledger.lend(ledger)
    case Give{}: Ledger.give(ledger)
    case Refuse{}: Some{Ledger.refuse(ledger)}

# Failure consumes the ledger: later operations do not run.
def replay(ops: List<&2, Op>, ledger: Maybe<&1, Ledger.Ledger>) -> Maybe<&2, Ledger.Counts>:
  match ops ledger:
    case Nil{} Some{l}: Some{view(l)}
    case Con{op, t} Some{l}: replay(t, step(op, l))
    case _ None{}: None{}

# Admission depends only on capacity and give underflow.
def admissible(ops: List<&2, Op>, +c: Nat, +h: Nat) -> Bool:
  match ops:
    case Nil{}: True{}
    case Con{Lend{}, t}: Bool.and(Nat.is_le(Nat.add(h, 1n), c), admissible(t, c, 1n+h))
    case Con{Give{}, t}:
      match h:
        case 0n: False{}
        case 1n+p: admissible(t, c, p)
    case Con{Refuse{}, t}: admissible(t, c, h)

type Tally is Data:
  Tally{lends: Nat, gives: Nat, refusals: Nat}

def tally(ops: List<&2, Op>, +l: Nat, +g: Nat, +r: Nat) -> Tally:
  match ops:
    case Nil{}: Tally{l, g, r}
    case Con{Lend{}, t}: tally(t, 1n+l, g, r)
    case Con{Give{}, t}: tally(t, l, 1n+g, r)
    case Con{Refuse{}, t}: tally(t, l, g, 1n+r)

def Trace(result: Maybe<&2, Ledger.Counts>, +ok: Bool, +c: Nat, expect: Tally) -> Type:
  match result expect:
    case None{} _: {ok == False{} : Bool}
    case Some{Ledger.Counts{+capacity, +held, +done, rejected}} Tally{lends, gives, refusals}:
      {ok == True{} : Bool} & {capacity == c : Nat} & MNat.le(held, c) &
        {Nat.add(done, held) == lends : Nat} & {done == gives : Nat} & {rejected == refusals : Nat}

law trace_accounting:
  for +ops: List<&2, Op>
  for +c: Nat
  Trace(replay(ops, Some{Ledger.open(c)}), admissible(ops, c, 0n), c, tally(ops, 0n, 0n, 0n))
