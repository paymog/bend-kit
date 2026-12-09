import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ../bytes/append-proof.bend as Packed

# The returned suffix starts no later than any witnessed anchor.
def Before(+r: String, +s: String, +j: Nat) -> Type:
  &i: Nat -> N.le(i, j) & {r == R.str.drop(i, s) : String}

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

def Counted(-r: String & U32, +s: String, +i: U32, +j: Nat) -> Type:
  &k: Nat -> N.le(k, j) & {r == (R.str.drop(k, s), Packed.advance(k, i)) : String & U32}

def keep.counted(+s: String, +i: U32, +j: Nat) -> Counted((s, i), s, i, j):
  (0n, (N.zero_le(j), {==}))

def passn.zero(hit: Bool, +s: String, +i: U32, +m: R.Asc, +sets: List<&2, U32>, +j: Nat) -> Counted(R.lits.passn(0n, hit, s, i, m, sets), s, i, j):
  match hit:
    case True{}:
      keep.counted(s, i, j)
    case False{}:
      keep.counted(s, i, j)

def lift.counted(-r: String & U32, +c: Char, +t: String, +i: U32, +j: Nat,
    h: Counted(r, t, (i + 1 : U32), j)) -> Counted(r, SCon{c, t}, i, 1n+j):
  (+k, (le, eq)) = h
  (1n+k, (N.succ_le_succ(k, j, le), eq))

# The counted scan keeps the cursor synchronized with the suffix it returns.
def passn(fuel: Nat, hit: Bool, +s: String, +i: U32, +m: R.Asc, +sets: List<&2, U32>, +j: Nat,
    now: {R.fst.head(s, m, sets) == hit : Bool}, anchor: {R.fst.head(R.str.drop(j, s), m, sets) == True{} : Bool}) ->
    Counted(R.lits.passn(fuel, hit, s, i, m, sets), s, i, j):
  match fuel:
    case 0n:
      passn.zero(hit, s, i, m, sets, j)
    case 1n+ +f:
      match hit:
        case True{}:
          keep.counted(s, i, j)
        case False{}:
          match s:
            case SNil{}:
              keep.counted(SNil{}, i, j)
            case SCon{+c, +t}:
              match j:
                case 0n:
                  Empty.absurd(Counted(R.lits.passn(1n+f, False{}, SCon{c, t}, i, m, sets), SCon{c, t}, i, 0n),
                    B.false_ne_true()(Equal.trans(Bool, False{}, R.fst.head(SCon{c, t}, m, sets), True{},
                      Equal.sym(Bool, R.fst.head(SCon{c, t}, m, sets), False{}, now), anchor)))
                case 1n+ +k:
                  +h = R.fst.head(t, m, sets)
                  +next = (i + 1 : U32)
                  lift.counted(R.lits.passn(f, h, t, next, m, sets), c, t, i, k, passn(f, h, t, next, m, sets, k, {==}, anchor))

def uncount(-r: String & U32, +s: String, +i: U32, +j: Nat, proof: Counted(r, s, i, j)) -> Before(suffix(r), s, j):
  (+k, (le, eq)) = proof
  (k, (le, Equal.cong(String & U32, String, suffix, r, (R.str.drop(k, s), Packed.advance(k, i)), eq)))

def pass(+fuel: Nat, +hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +j: Nat,
    now: {R.fst.head(s, m, sets) == hit : Bool}, anchor: {R.fst.head(R.str.drop(j, s), m, sets) == True{} : Bool}) ->
    Before(R.lits.pass(fuel, hit, s, m, sets), s, j):
  %counted(fuel, hit, s, m, sets, 0) : Before(_, s, j)
  uncount(R.lits.passn(fuel, hit, s, 0, m, sets), s, 0, j, passn(fuel, hit, s, 0, m, sets, j, now, anchor))

def drop.nil(j: Nat) -> {R.str.drop(j, SNil{}) == SNil{} : String}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop.add(i: Nat, +j: Nat, +s: String) ->
    {R.str.drop(Nat.add(i, j), s) == R.str.drop(j, R.str.drop(i, s)) : String}:
  match i:
    case 0n:
      {==}
    case 1n+k:
      match s:
        case SNil{}:
          Equal.sym(String, R.str.drop(j, SNil{}), SNil{}, drop.nil(j))
        case SCon{_, +t}:
          drop.add(k, j, t)

def before.shift(+a: String, +b: String, +s: String, +j: Nat, +i: Nat, +k: Nat,
    +eb: {b == R.str.drop(i, s) : String}, add: {Nat.add(i, k) == j : Nat}, later: Before(a, b, k)) -> Before(a, s, j):
  (+h, (hk, ea)) = later
  +small : N.le(Nat.add(i, h), j) = (%add : N.le(Nat.add(i, h), _); N.add_le_add_left(h, k, i, hk))
  (Nat.add(i, h), (small, (
    %Equal.sym(String, R.str.drop(Nat.add(i, h), s), R.str.drop(h, R.str.drop(i, s)), drop.add(i, h, s)) :
      {a == _ : String}
    %eb : {a == R.str.drop(h, _) : String}
    ea)))

def before.then(+a: String, +b: String, +s: String, +j: Nat, first: Before(b, s, j),
    next: @k:Nat -> N.le(k, j) -> {R.str.drop(k, b) == R.str.drop(j, s) : String} -> Before(a, b, k)) -> Before(a, s, j):
  (+i, (le, +eb)) = first
  +k = Nat.sub(j, i)
  +sum = N.sub_add_cancel(j, i, le)
  +kj : N.le(k, j) = (%sum : N.le(k, _); N.le_add_right(k, i))
  +add = Equal.trans(Nat, Nat.add(i, k), Nat.add(k, i), j, N.add_comm(i, k), sum)
  +suffix : {R.str.drop(k, b) == R.str.drop(j, s) : String} = (
    %Equal.sym(String, b, R.str.drop(i, s), eb) : {R.str.drop(k, _) == R.str.drop(j, s) : String}
    %add : {R.str.drop(k, R.str.drop(i, s)) == R.str.drop(_, s) : String}
    Equal.sym(String, R.str.drop(Nat.add(i, k), s), R.str.drop(k, R.str.drop(i, s)), drop.add(i, k, s)))
  before.shift(a, b, s, j, i, k, eb, add, next(k, kj, suffix))

def keep(+s: String, +j: Nat) -> Before(s, s, j):
  (0n, (N.zero_le(j), {==}))

def lift(+r: String, +c: Char, +t: String, +j: Nat, h: Before(r, t, j)) -> Before(r, SCon{c, t}, 1n+j):
  (+k, (le, eq)) = h
  (1n+k, (N.succ_le_succ(k, j, le), eq))

# The head-anchored literal search cannot advance past a witnessed match.
def find(fuel: Nat, ok: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +ls: List<&2, List<&2, List<&2, U32>>>, +j: Nat,
    now: {R.lits.here(s, ls) == ok : Bool}, witness: {R.lits.here(R.str.drop(j, s), ls) == True{} : Bool},
    +anchor: {R.fst.head(R.str.drop(j, s), m, sets) == True{} : Bool}, fit: N.lt(j, fuel)) ->
    Before(R.lits.find(fuel, ok, s, m, sets, ls), s, j):
  match fuel:
    case 0n:
      Empty.absurd(Before(SNil{}, s, j), N.lt_zero(j)(fit))
    case 1n+ +f:
      match ok:
        case True{}:
          keep(s, j)
        case False{}:
          match s:
            case SNil{}:
              +end = R.str.drop(j, SNil{})
              +same = Equal.cong(String, Bool, x => R.lits.here(x, ls), end, SNil{}, drop.nil(j))
              +bad = Equal.trans(Bool, False{}, R.lits.here(end, ls), True{},
                Equal.sym(Bool, R.lits.here(end, ls), False{}, same), witness)
              Empty.absurd(Before(SNil{}, SNil{}, j), B.false_ne_true()(bad))
            case SCon{+c, +t}:
              match j:
                case 0n:
                  Empty.absurd(Before(R.lits.find(1n+f, False{}, SCon{c, t}, m, sets, ls), SCon{c, t}, 0n),
                    B.false_ne_true()(Equal.trans(Bool, False{}, R.lits.here(SCon{c, t}, ls), True{},
                      Equal.sym(Bool, R.lits.here(SCon{c, t}, ls), False{}, now), witness)))
                case 1n+ +k:
                  +head = R.fst.head(t, m, sets)
                  +r = R.lits.pass(f, head, t, m, sets)
                  +ok2 = R.lits.here(r, ls)
                  +out = R.lits.find(f, ok2, r, m, sets, ls)
                  lift(out, c, t, k, before.then(out, r, t, k, pass(f, head, t, m, sets, k, {==}, anchor),
                    +d => le => +e =>
                      find(f, ok2, r, m, sets, ls, d, {==},
                        (%Equal.sym(String, R.str.drop(d, r), R.str.drop(k, t), e) : {R.lits.here(_, ls) == True{} : Bool}; witness),
                        (%Equal.sym(String, R.str.drop(d, r), R.str.drop(k, t), e) : {R.fst.head(_, m, sets) == True{} : Bool}; anchor),
                        N.lt_of_le_of_lt(d, k, f, le, fit))))

def find.head(+big: U32, +fuel: Nat, +s: String, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>,
    +ls: List<&2, List<&2, List<&2, U32>>>, +j: Nat,
    witness: {R.lits.here(R.str.drop(j, s), ls) == True{} : Bool},
    +anchor: {R.fst.head(R.str.drop(j, s), m, sets) == True{} : Bool}, fit: N.lt(j, fuel)) ->
    Before(R.lits.find.by(True{}, big, fuel, s, m, sets, xs, ls), s, j):
  +head = R.fst.head(s, m, sets)
  +r = R.lits.pass(fuel, head, s, m, sets)
  +ok = R.lits.here(r, ls)
  before.then(R.lits.find(fuel, ok, r, m, sets, ls), r, s, j, pass(fuel, head, s, m, sets, j, {==}, anchor),
    +d => le => +e =>
      +same = Equal.sym(String, R.str.drop(d, r), R.str.drop(j, s), e)
      find(fuel, ok, r, m, sets, ls, d, {==},
        (%same : {R.lits.here(_, ls) == True{} : Bool}; witness),
        (%same : {R.fst.head(_, m, sets) == True{} : Bool}; anchor),
        N.lt_of_le_of_lt(d, j, fuel, le, fit)))

def find.start.head(+s: String, +ls: List<&2, List<&2, List<&2, U32>>>, +j: Nat,
    heads: {U32.is_eq(R.ancs.big(R.lits.ancs(ls, False{}), 0), 0) == True{} : Bool},
    witness: {R.lits.here(R.str.drop(j, s), ls) == True{} : Bool},
    anchor: {R.fst.head(R.str.drop(j, s), R.lits.asc(R.ancs.sets(R.lits.ancs(ls, False{}), Nil{}), R.Asc{0, 0, 0, 0}),
      R.ancs.sets(R.lits.ancs(ls, False{}), Nil{})) == True{} : Bool},
    fit: N.lt(j, Nat.add(String.length(s), 1n))) -> Before(R.lits.find.start(s, ls), s, j):
  +xs = R.lits.ancs(ls, False{})
  +sets = R.ancs.sets(xs, Nil{})
  +m = R.lits.asc(sets, R.Asc{0, 0, 0, 0})
  +fuel = Nat.add(String.length(s), 1n)
  +big = R.ancs.big(xs, 0)
  %Equal.sym(Bool, U32.is_eq(big, 0), True{}, heads) : Before(R.lits.find.by(_, big, fuel, s, m, sets, xs, ls), s, j)
  find.head(big, fuel, s, m, sets, xs, ls, j, witness, anchor, fit)
