import Base
import ./byte-literal-proof.bend as Search
import ./dfa-byte-fuel-proof.bend as Dfa
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as T

# A word costs at most three setup rounds and two for each of its four lanes.
# Reserve one more round to report the answer.
def base(+n: Nat) -> Nat:
  Nat.mul(n, 12n)

def cost(+n: Nat, extra: Nat) -> Nat:
  Nat.add(base(n), extra)

def base.le(+n: Nat, +m: Nat, order: N.le(n, m)) -> N.le(base(n), base(m)):
  match n m:
    case 0n _:
      N.zero_le(base(m))
    case 1n+_ 0n:
      Empty.absurd(N.le(base(n), 0n), N.lt_zero(m)(order))
    case 1n+ +p 1n+ +q:
      base.le(p, q, order)

def stay(+n: Nat, +m: Nat, +old: Nat, +next: Nat, +f: Nat,
    order: N.le(n, m), cheaper: N.le(1n+next, old), before: N.le(cost(m, old), 1n+f)) -> N.le(cost(n, next), f):
  +small = cost(n, next)
  +large = cost(m, next)
  +b = base(m)
  +have = N.le_trans(Nat.add(b, 1n+next), cost(m, old), 1n+f,
    N.add_le_add_left(1n+next, old, b, cheaper), before)
  +round : N.le(large, f) = (%N.add_succ(b, next) : N.le(_, 1n+f); have)
  N.le_trans(small, large, f, N.add_le_add_right(base(n), b, next, base.le(n, m, order)), round)

def move(+n: Nat, +m: Nat, +old: Nat, +next: Nat, +f: Nat, crossed: N.le(1n+n, m), next.fit: N.le(next, 12n),
    before: N.le(cost(m, 1n+old), 1n+f)) -> N.le(cost(n, next), f):
  +b = base(n)
  +end = base(m)
  +smaller = N.le_trans(cost(n, next), cost(n, 12n), end,
    N.add_le_add_left(next, 12n, b, next.fit),
    (%N.add_comm(12n, b) : N.le(_, end); base.le(1n+n, m, crossed)))
  +bound = N.le_trans(cost(n, next), end, Nat.add(end, old), smaller, N.le_add_right(end, old))
  +have : N.le(Nat.add(end, old), f) = (%N.add_succ(end, old) : N.le(_, 1n+f); before)
  N.le_trans(cost(n, next), Nat.add(end, old), f, bound, have)

def remain(+target: U32, +wi: U32) -> Nat:
  Nat.sub(U32.to_nat(target), U32.to_nat(wi))

def forward(+limit: Nat, +i: Nat, +j: Nat, order: N.le(i, j)) -> N.le(Nat.sub(limit, j), Nat.sub(limit, i)):
  match limit i j:
    case 0n _ _:
      N.le_refl(0n)
    case 1n+p 0n _:
      N.sub_le(1n+p, j)
    case 1n+_ 1n+_ 0n:
      Empty.absurd(N.le(Nat.sub(limit, j), Nat.sub(limit, i)), N.lt_zero(0n)(order))
    case 1n+p 1n+a 1n+b:
      forward(p, a, b, order)

def increment(+i: U32, +target: U32, less: N.lt(U32.to_nat(i), U32.to_nat(target))) ->
    {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(target)
  +fits = N.lt_of_le_of_lt(1n+a, b, L.pow2(32n), N.le_of_lt_succ(1n+a, b, less), L.u32_to_nat_lt(target))
  %Equal.sym(U32, (i + 1 : U32), U32.inc(i), L.u32_add_one(i)) : {U32.to_nat(_) == 1n+a : Nat}
  L.u32_inc_nat(i, fits)

def advance(+i: U32, +target: U32, +less: N.lt(U32.to_nat(i), U32.to_nat(target))) ->
    N.le(1n+remain(target, (i + 1 : U32)), remain(target, i)):
  +j = (i + 1 : U32)
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +cap = U32.to_nat(target)
  +eq = increment(i, target, less)
  +lt : N.lt(a, b) = (%Equal.sym(Nat, b, 1n+a, eq) : N.lt(a, _); N.lt_succ_self(a))
  Dfa.remaining.shrinks(cap, a, b, lt, Search.next.before(i, target, less))

def enough(+target: U32, +nw: U32, inside: N.lt(U32.to_nat(target), U32.to_nat(nw))) ->
    N.le(cost(remain(target, 0), 12n), Nat.add(Nat.mul(12n, U32.to_nat(nw)), 8n)):
  +n = U32.to_nat(target)
  +end = U32.to_nat(nw)
  +scaled = base(1n+n)
  %Equal.sym(Nat, Nat.sub(n, 0n), n, N.sub_zero(n)) :
    N.le(cost(_, 12n), Nat.add(Nat.mul(12n, end), 8n))
  %N.mul_comm(end, 12n) : N.le(cost(n, 12n), Nat.add(_, 8n))
  +equal = N.add_comm(12n, base(n))
  +bound : N.le(scaled, base(end)) = base.le(1n+n, end, N.le_of_lt_succ(1n+n, end, inside))
  N.le_trans(cost(n, 12n), base(end), Nat.add(base(end), 8n), (%equal : N.le(_, base(end)); bound), N.le_add_right(base(end), 8n))

def words.lower(fuel: Nat, hit: Bool, +t: T.Tree<U32>, +wi: U32, +target: U32, +nw: U32, +first: List<&2, U32>,
    before: N.le(U32.to_nat(wi), U32.to_nat(target)),
    h: {Search.probe(t, wi, nw, first) == hit : Bool}, +stop: {Search.probe(t, target, nw, first) == True{} : Bool}) ->
    N.le(U32.to_nat(wi), U32.to_nat(Search.words(fuel, hit, t, wi, nw, first))):
  match fuel hit:
    case 0n _:
      N.le_refl(U32.to_nat(wi))
    case 1n+_ True{}:
      N.le_refl(U32.to_nat(wi))
    case 1n+ +f False{}:
      +i = U32.to_nat(wi)
      +next = (wi + 1 : U32)
      +seen = Search.probe(t, next, nw, first)
      +less = Search.probe.more(Nat.is_lt(i, U32.to_nat(target)), t, wi, target, nw, first, {==}, before, h, stop)
      +inc = increment(wi, target, less)
      +order : N.le(i, U32.to_nat(next)) = (%Equal.sym(Nat, U32.to_nat(next), 1n+i, inc) : N.le(i, _); N.le_of_lt(i, 1n+i, N.lt_succ_self(i)))
      N.le_trans(i, U32.to_nat(next), U32.to_nat(Search.words(f, seen, t, next, nw, first)), order,
        words.lower(f, seen, t, next, target, nw, first, Search.next.before(wi, target, less), {==}, stop))

def skip.lower(+t: T.Tree<U32>, +wi: U32, +target: U32, +nw: U32, +first: List<&2, U32>,
    before: N.le(U32.to_nat(wi), U32.to_nat(target)), stop: {Search.probe(t, target, nw, first) == True{} : Bool}) ->
    N.le(U32.to_nat(wi), U32.to_nat(Search.skip(t, wi, nw, first))):
  words.lower(Nat.add(U32.to_nat((nw - wi : U32)), 1n), Search.probe(t, wi, nw, first), t, wi, target, nw, first, before, {==}, stop)
