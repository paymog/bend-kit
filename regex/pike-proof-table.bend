import Base
import ./closure-budget-proof.bend as Budget
import ./lead-scan-proof.bend as Range
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Table(~E: Data, ~Cell: @+env:E -> @+p:U32 -> Data, n: Nat, +env: E) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+ +k:
      +Sigma<Cell(env, U32.from_nat(k)), _ => Table(E, Cell, k, env)>

def make(~E: Data, ~O: Data, ~Cell: @+out:O -> @+p:U32 -> Data, ~out: E -> O, ~limit: E -> Nat,
    ~At: @+env:E -> @+k:Nat -> N.lt(k, limit(env)) -> Cell(out(env), U32.from_nat(k)),
    n: Nat, +env: E, +fit: N.le(n, limit(env))) -> Table(O, Cell, n, out(env)):
  match n:
    case 0n:
      Unit{}
    case 1n+ +k:
      +small = N.lt_succ_self(k)
      (At(env, k, N.lt_of_lt_of_le(k, 1n+k, limit(env), small, fit)),
        make(E, O, Cell, out, limit, At, k, env, N.le_trans(k, 1n+k, limit(env), N.le_of_lt(k, 1n+k, small), fit)))

def choose(~E: Data, ~Cell: @+env:E -> @+p:U32 -> Data, same: Bool, +k: Nat, +i: Nat, +env: E,
    eq: {Nat.is_eq(k, i) == same : Bool}, below: {Bool.or(same, Nat.is_lt(i, k)) == True{} : Bool},
    head: Cell(env, U32.from_nat(k)), rest: N.lt(i, k) -> Cell(env, U32.from_nat(i))) -> Cell(env, U32.from_nat(i)):
  match same:
    case True{}:
      %Equal.cong(Nat, U32, U32.from_nat, k, i, N.eq_of_is_eq(k, i, eq)) : Cell(env, _)
      head
    case False{}:
      rest(below)

def at(~E: Data, ~Cell: @+env:E -> @+p:U32 -> Data, n: Nat, +i: Nat, +env: E, table: Table(E, Cell, n, env), within: N.lt(i, n)) ->
    Cell(env, U32.from_nat(i)):
  match n:
    case 0n:
      Empty.absurd(Cell(env, U32.from_nat(i)),
        Budget.impossible(Equal.trans(Bool, True{}, Nat.is_lt(i, 0n), False{},
          Equal.sym(Bool, Nat.is_lt(i, 0n), True{}, within), Range.below.zero(i))))
    case 1n+ +k:
      (head, rest) = table
      +same = Nat.is_eq(k, i)
      choose(E, Cell, same, k, i, env, {==}, Equal.trans(Bool, Bool.or(same, Nat.is_lt(i, k)), Nat.is_lt(i, 1n+k), True{},
        Equal.sym(Bool, Nat.is_lt(i, 1n+k), Bool.or(same, Nat.is_lt(i, k)), Range.below.next(k, i)), within),
        head, q => at(E, Cell, k, i, env, rest, q))

def word(~E: Data, ~Cell: @+env:E -> @+i:U32 -> Data, +n: Nat, +p: U32, +env: E, table: Table(E, Cell, n, env), within: N.lt(U32.to_nat(p), n)) ->
    Cell(env, p):
  %L.u32_from_to_nat(p) : Cell(env, _)
  at(E, Cell, n, U32.to_nat(p), env, table, within)
