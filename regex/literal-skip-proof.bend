import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# The returned suffix starts no later than any witnessed anchor.
def Before(+r: String, +s: String, +j: Nat) -> Type:
  &i: Nat -> N.le(i, j) & {r == R.str.drop(i, s) : String}

def keep(+s: String, +j: Nat) -> Before(s, s, j):
  (0n, (N.zero_le(j), {==}))

def pass.zero(hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +j: Nat) -> Before(R.lits.pass(0n, hit, s, m, sets), s, j):
  match hit:
    case True{}:
      keep(s, j)
    case False{}:
      keep(s, j)

def lift(+r: String, +c: Char, +t: String, +j: Nat, h: Before(r, t, j)) -> Before(r, SCon{c, t}, 1n+j):
  (+i, (le, eq)) = h
  (1n+i, (N.succ_le_succ(i, j, le), eq))

def pass(fuel: Nat, hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +j: Nat,
    now: {R.fst.head(s, m, sets) == hit : Bool}, anchor: {R.fst.head(R.str.drop(j, s), m, sets) == True{} : Bool}) ->
    Before(R.lits.pass(fuel, hit, s, m, sets), s, j):
  match fuel:
    case 0n:
      pass.zero(hit, s, m, sets, j)
    case 1n+ +f:
      match hit:
        case True{}:
          keep(s, j)
        case False{}:
          match s:
            case SNil{}:
              keep(SNil{}, j)
            case SCon{+c, +t}:
              match j:
                case 0n:
                  Empty.absurd(Before(R.lits.pass(1n+f, False{}, SCon{c, t}, m, sets), SCon{c, t}, 0n),
                    B.false_ne_true()(Equal.trans(Bool, False{}, R.fst.head(SCon{c, t}, m, sets), True{},
                      Equal.sym(Bool, R.fst.head(SCon{c, t}, m, sets), False{}, now), anchor)))
                case 1n+ +k:
                  +h = R.fst.head(t, m, sets)
                  lift(R.lits.pass(f, h, t, m, sets), c, t, k, pass(f, h, t, m, sets, k, {==}, anchor))

def suffix(r: String & U32) -> String:
  (s, _) = r
  s

def counted(fuel: Nat, hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +i: U32) ->
    {suffix(R.lits.passn(fuel, hit, s, i, m, sets)) == R.lits.pass(fuel, hit, s, m, sets) : String}:
  match fuel:
    case 0n:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case 1n+f:
      match hit:
        case True{}:
          {==}
        case False{}:
          match s:
            case SNil{}:
              {==}
            case SCon{_, +t}:
              counted(f, R.fst.head(t, m, sets), t, m, sets, (i + 1 : U32))
