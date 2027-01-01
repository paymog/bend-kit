import Base
import ./recurrence.bend as R

def has_plan(m: Maybe<&2, R.Plan>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{p}:
      True{}

law plan_validates_period:
  for previous: Nat
  for completion: Nat
  for +period: Nat
  for cadence: R.Cadence
  {has_plan(R.plan(previous, completion, period, cadence)) == Nat.is_lt(0n, period) : Bool}

law replay_bounded:
  for +previous: Nat
  for +completion: Nat
  for +p: Nat
  for +bound: Nat
  {Nat.is_le(List.length(&2, Nat, R.replay(R.positive(R.FixedRate{R.CatchUp{bound}},
    previous, completion, 1n+p))), bound) == True{} : Bool}

# Every positive planner branch returns a deadline strictly beyond completion.
law future_deadline:
  for +previous: Nat
  for +completion: Nat
  for +p: Nat
  for cadence: R.Cadence
  {Nat.is_lt(completion, R.next(R.positive(cadence, previous, completion, 1n+p))) == True{} : Bool}

type FirstRate<-previous: Nat, -completion: Nat, -period: Nat, -deadline: Nat> is Type:
  FirstRate{
    earlier: Nat,
    anchored: {deadline == Nat.add(previous, Nat.mul(1n+earlier, period)) : Nat},
    predecessor_due: Or({earlier == 0n : Nat}, {Nat.is_le(Nat.add(previous, Nat.mul(earlier, period)), completion) == True{} : Bool}),
    future: {Nat.is_lt(completion, deadline) == True{} : Bool}
  }

def first_rate(+previous: Nat, +completion: Nat, +period: Nat, m: Maybe<&2, R.Plan>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{plan}:
      FirstRate<previous, completion, period, R.next(plan)>

# The actual returned deadline is the first future tick after the anchor,
# whether the planner skips missed ticks or returns a bounded replay.
law first_rate_deadline:
  for +previous: Nat
  for +completion: Nat
  for +p: Nat
  for policy: R.Missed
  first_rate(previous, completion, 1n+p, R.plan(previous, completion, 1n+p, R.FixedRate{policy}))

# Exposed validation entry point is connected to the planner used by safety laws.
law accepted_positive:
  for +previous: Nat
  for +completion: Nat
  for +p: Nat
  for +cadence: R.Cadence
  {R.plan(previous, completion, 1n+p, cadence) ==
    Some{R.positive(cadence, previous, completion, 1n+p)} : Maybe<&2, R.Plan>}
