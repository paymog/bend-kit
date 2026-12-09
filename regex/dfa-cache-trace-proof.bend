import Base
import ./regex.bend as R
import ./dfa-cache-proof.bend as C
import ./dfa-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ./dfa-search-proof.bend as Search
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

# The array-free trace uses exactly the key context of the configured DFA.
def trace(+s: String, +key: R.Sk, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Bool:
  match s:
    case SNil{}:
      R.dt.hit(R.dfa.go(prog, fuel, key, None{}))
    case SCon{Chr{+x}, +t}:
      +step = R.dfa.go(prog, fuel, key, Some{Chr{x}})
      R.dt.hit(step) || trace(t, Learn.target(step, wb, x), prog, fuel, wb)

def with.boundaries(+s: String, +key: R.Sk, +prog: R.Trie<R.Inst>, +fuel: Nat) ->
    {trace(s, key, prog, fuel, True{}) == Search.trace(s, key, prog, fuel) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +step = R.dfa.go(prog, fuel, key, Some{Chr{x}})
      %with.boundaries(t, Learn.target(step, True{}, x), prog, fuel) :
        {R.dt.hit(step) || trace(t, Learn.target(step, True{}, x), prog, fuel, True{}) == R.dt.hit(step) || _ : Bool}
      {==}

def hit(+s: String, +x: U32, +key: R.Sk, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    yes: {R.dt.hit(R.dfa.go(prog, fuel, key, Some{Chr{x}})) == True{} : Bool}) ->
    {trace(SCon{Chr{x}, s}, key, prog, fuel, wb) == True{} : Bool}:
  +step = R.dfa.go(prog, fuel, key, Some{Chr{x}})
  %Equal.sym(Bool, R.dt.hit(step), True{}, yes) : {_ || trace(s, Learn.target(step, wb, x), prog, fuel, wb) == True{} : Bool}
  {==}

def step(+s: String, +x: U32, +key: R.Sk, +b: T.Tree<R.Sk>, +n: U32, +dst: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    no: {R.dt.hit(R.dfa.go(prog, fuel, key, Some{Chr{x}})) == False{} : Bool},
    cell: C.Cell(b, U32.to_nat(n), Learn.target(R.dfa.go(prog, fuel, key, Some{Chr{x}}), wb, x), dst)) ->
    {trace(SCon{Chr{x}, s}, key, prog, fuel, wb) == trace(s, T.read(R.Sk, b, dst), prog, fuel, wb) : Bool}:
  (_, exact) = cell
  +dt = R.dfa.go(prog, fuel, key, Some{Chr{x}})
  %Equal.sym(Bool, R.dt.hit(dt), False{}, no) :
    {_ || trace(s, Learn.target(dt, wb, x), prog, fuel, wb) == trace(s, T.read(R.Sk, b, dst), prog, fuel, wb) : Bool}
  %Equal.sym(R.Sk, T.read(R.Sk, b, dst), Learn.target(dt, wb, x), exact) :
    {trace(s, Learn.target(dt, wb, x), prog, fuel, wb) == trace(s, _, prog, fuel, wb) : Bool}
  {==}

def idle(+s: String, +states: T.Tree<R.Sk>, +id: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    rows: Idle.Rows(states), small: N.lt(U32.to_nat(id), 3n)) ->
    {trace(s, T.read(R.Sk, states, id), prog, fuel, wb) == trace(s, R.dk.key(id, Nil{}), prog, fuel, wb) : Bool}:
  Equal.cong(R.Sk, Bool, k => trace(s, k, prog, fuel, wb), T.read(R.Sk, states, id), R.dk.key(id, Nil{}), Idle.read(id, states, rows, small))

# Until an idle row is reached, the old restart remains equivalent to
# the residual trace. An idle row allows a new fresh frontier instead.
def restart.next(moved: Bool, +s: String, +x: U32, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32, +i: U32, +dst: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +saved: Bool,
    old: {trace(SCon{Chr{x}, s}, T.read(R.Sk, a, i), prog, fuel, wb) == saved : Bool},
    no: {R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}})) == False{} : Bool},
    cell: C.Cell(b, U32.to_nat(n), Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, i), Some{Chr{x}}), wb, x), dst),
    proof: Bool.pick(Data, moved, N.lt(U32.to_nat(dst), 3n), Unit), rows: Idle.Rows(b)) ->
    {trace(s, T.read(R.Sk, b, dst), prog, fuel, wb) ==
      Bool.pick(Bool, moved, trace(s, R.dk.key(dst, Nil{}), prog, fuel, wb), saved) : Bool}:
  match moved:
    case True{}:
      idle(s, b, dst, prog, fuel, wb, rows, proof)
    case False{}:
      +k = T.read(R.Sk, a, i)
      +next = trace(s, T.read(R.Sk, b, dst), prog, fuel, wb)
      +before = trace(SCon{Chr{x}, s}, k, prog, fuel, wb)
      Equal.trans(Bool, next, before, saved,
        Equal.sym(Bool, before, next, step(s, x, k, b, n, dst, prog, fuel, wb, no, cell)), old)
