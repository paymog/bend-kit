import Base

# The reference looks at every start, computes the length of its zero
# prefix, and prefers that earlier start on a tie with the suffix winner.
type Run is Data:
  Run{start: Nat, length: Nat}

def flags(gs: List<&2, U32>) -> List<&2, Bool>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      U32.is_zero(h) <> flags(t)

def sample(bs: List<&2, Bool>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, t}:
      Bool.pick(U32, b, 0, 1) <> sample(t)

def starts(bs: List<&2, Bool>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{False{}, t}:
      0n
    case Con{True{}, t}:
      1n+starts(t)

def choose.case(+i: Nat, +len: Nat, keep: Bool, other: Run) -> Run:
  match keep:
    case True{}:
      Run{i, len}
    case False{}:
      other

def choose(+i: Nat, +len: Nat, r: Run) -> Run:
  match r:
    case Run{+s, +k}:
      choose.case(i, len, Bool.and(Nat.is_lt(0n, len), Nat.is_le(k, len)), Run{s, k})

def best(bs: List<&2, Bool>, +i: Nat) -> Run:
  match bs:
    case Nil{}:
      Run{0n, 0n}
    case Con{+h, +t}:
      choose(i, starts(h <> t), best(t, 1n+i))

def words(r: Run) -> U32 & U32:
  match r:
    case Run{a, b}:
      (U32.from_nat(a), U32.from_nat(b))
