import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./normalization-jamo-proof.bend as J

def add_room(+base: U32, +d: U32, +cap: Nat, bound: N.le(U32.to_nat(d), cap),
    h: N.lt(Nat.add(U32.to_nat(base), cap), L.pow2(32n))) -> N.lt(Nat.add(U32.to_nat(base), U32.to_nat(d)), L.pow2(32n)):
  +b = U32.to_nat(base)
  +x = U32.to_nat(d)
  N.lt_of_le_of_lt(Nat.add(b, x), Nat.add(b, cap), L.pow2(32n), N.add_le_add_left(x, cap, b, bound), h)

def below_range(is_below: Bool, +c: U32, +base: U32, +limit: U32, e: {U32.is_lt(c, base) == is_below : Bool},
    inside: {U32.is_lt(U32.sub(c, base), limit) == True{} : Bool}, bound: N.le(Nat.add(U32.to_nat(base), U32.to_nat(limit)), L.pow2(32n))) -> N.le(U32.to_nat(base), U32.to_nat(c)):
  match is_below:
    case False{}: J.lower(c, base, e)
    case True{}:
      +s = U32.sub(c, base)
      +bad = J.outside(c, base, limit, J.lt(c, base, e), bound)
      Empty.absurd(N.le(U32.to_nat(base), U32.to_nat(c)), N.internal_false_ne_true(Equal.trans(Bool, False{}, U32.is_lt(s, limit), True{},
        Equal.sym(Bool, U32.is_lt(s, limit), False{}, bad), inside)))

def fits(+base: U32, +c: U32, +limit: U32, +sum: N.lt(Nat.add(U32.to_nat(base), U32.to_nat(limit)), L.pow2(32n)),
    +inside: {U32.is_lt(U32.sub(c, base), limit) == True{} : Bool}) ->
    {U32.add(base, U32.sub(c, base)) == c : U32} & N.lt(U32.to_nat(U32.sub(c, base)), U32.to_nat(limit)):
  +b = U32.to_nat(base)
  +v = U32.to_nat(c)
  +d = U32.sub(c, base)
  +n = U32.to_nat(d)
  +bound = N.le_of_lt(Nat.add(b, U32.to_nat(limit)), L.pow2(32n), sum)
  +lo = below_range(U32.is_lt(c, base), c, base, limit, {==}, inside, bound)
  +small = J.lt(d, limit, inside)
  +proof = L.u32_add_nat(base, d, add_room(base, d, U32.to_nat(limit), N.le_of_lt(n, U32.to_nat(limit), small), sum))
  +exact : {Nat.add(b, n) == v : Nat} = (%Equal.sym(Nat, n, Nat.sub(v, b), L.u32_sub_nat(c, base, lo)) : {Nat.add(b, _) == v : Nat}; N.add_sub_of_le(b, v, lo))
  (L.u32_to_nat_inj(U32.add(base, d), c, Equal.trans(Nat, U32.to_nat(U32.add(base, d)), Nat.add(b, n), v, proof, exact)), small)

def open_sum(+base: U32, +d: U32, +limit: Nat, small: N.le(U32.to_nat(d), limit), bound: N.lt(Nat.add(U32.to_nat(base), limit), L.pow2(32n))) ->
    {U32.sub(U32.add(base, d), base) == d : U32}:
  +c = U32.add(base, d)
  +x = U32.to_nat(d)
  +b = U32.to_nat(base)
  +n = U32.to_nat(c)
  +sum = L.u32_add_nat(base, d, add_room(base, d, limit, small, bound))
  +ok : N.le(b, n) = (%Equal.sym(Nat, n, Nat.add(b, x), sum) : N.le(b, _); N.le_add_right(b, x))
  +actual : {Nat.sub(n, b) == x : Nat} = (
    %Equal.sym(Nat, n, Nat.add(b, x), sum) : {Nat.sub(_, b) == x : Nat}
    %N.add_comm(x, b) : {Nat.sub(_, b) == x : Nat}
    N.add_sub_cancel(x, b))
  L.u32_to_nat_inj(U32.sub(c, base), d, Equal.trans(Nat, U32.to_nat(U32.sub(c, base)), Nat.sub(n, b), x, L.u32_sub_nat(c, base, ok), actual))

def parts(+a: U32, +b: U32, +q: U32, +r: U32, +pos: N.lt(0n, U32.to_nat(b)), +rem: N.lt(U32.to_nat(r), U32.to_nat(b)),
    +e: {Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(b)), U32.to_nat(r)) == U32.to_nat(a) : Nat}) ->
    {U32.div(a, b) == q : U32} & {U32.mod(a, b) == r : U32}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +t = U32.to_nat(q)
  +u = U32.to_nat(r)
  +dq = L.div_unique(y, t, u, x, pos, rem, e)
  +dr = L.mod_unique(t, u, x, y, rem, e)
  (L.u32_to_nat_inj(U32.div(a, b), q, Equal.trans(Nat, U32.to_nat(U32.div(a, b)), Nat.div(x, y), t, L.u32_div_nat(a, b, pos), Equal.sym(Nat, t, Nat.div(x, y), dq))),
    L.u32_to_nat_inj(U32.mod(a, b), r, Equal.trans(Nat, U32.to_nat(U32.mod(a, b)), Nat.mod(x, y), u, L.u32_mod_nat(a, b, pos), Equal.sym(Nat, u, Nat.mod(x, y), dr))))

def group(+q: Nat, +cap: Nat, +b: Nat, +r: Nat, small: N.lt(q, cap), rem: N.lt(r, b)) -> N.lt(Nat.add(Nat.mul(q, b), r), Nat.mul(cap, b)):
  +x = Nat.mul(q, b)
  +y = Nat.add(b, x)
  +p = Nat.add(x, r)
  +step : N.lt(p, y) = (%N.add_comm(x, b) : N.lt(p, _); N.add_lt_add_left(r, b, x, rem))
  N.lt_of_lt_of_le(p, y, Nat.mul(cap, b), step, N.mul_le_mul_right(1n+q, cap, b, N.succ_le_of_lt(q, cap, small)))

def wrap_back(+c: U32, +base: U32, +p: Nat, +eq: {L.pow2(32n) == p : Nat}, small: N.lt(U32.to_nat(c), U32.to_nat(base))) ->
    {U32.add(base, U32.sub(c, base)) == c : U32}:
  +x = U32.to_nat(c)
  +b = U32.to_nat(base)
  +d = U32.sub(c, base)
  +k = U32.to_nat(d)
  +a = U32.add(base, d)
  +sum = Nat.add(x, p)
  +bw = N.le_of_lt(b, p, (%eq : N.lt(b, _); L.u32_to_nat_lt(base)))
  +sub : {k == Nat.sub(sum, b) : Nat} = (%eq : {k == Nat.sub(Nat.add(x, _), b) : Nat}; L.u32_sub_wrap(c, base, small))
  +merge : {Nat.add(b, k) == sum : Nat} = (%Equal.sym(Nat, k, Nat.sub(sum, b), sub) : {Nat.add(b, _) == sum : Nat};
    N.add_sub_of_le(b, sum, N.le_trans(b, p, sum, bw, N.le_add_left(p, x))))
  +mod : {U32.to_nat(a) == Nat.mod(Nat.add(b, k), p) : Nat} = (%eq : {U32.to_nat(a) == Nat.mod(Nat.add(b, k), _) : Nat}; L.u32_add_mod(base, d))
  L.u32_to_nat_inj(a, c, Equal.trans(Nat, U32.to_nat(a), Nat.mod(Nat.add(b, k), p), x, mod,
    (%Equal.sym(Nat, Nat.add(b, k), sum, merge) : {Nat.mod(_, p) == x : Nat}
     %Equal.sym(Nat, sum, Nat.add(p, x), N.add_comm(x, p)) : {Nat.mod(_, p) == x : Nat}
     %N.add_mod_left_sym(x, p) : {_ == x : Nat}
     N.mod_eq_of_lt(x, p, (%eq : N.lt(x, _); L.u32_to_nat_lt(c))))))

def readd_case(below: Bool, +c: U32, +base: U32, e: {U32.is_lt(c, base) == below : Bool}) -> {U32.add(base, U32.sub(c, base)) == c : U32}:
  match below:
    case True{}: wrap_back(c, base, L.pow2(32n), {==}, J.lt(c, base, e))
    case False{}:
      +x = U32.to_nat(c)
      +b = U32.to_nat(base)
      +d = U32.sub(c, base)
      +k = U32.to_nat(d)
      +lo = J.lower(c, base, e)
      +sum : {Nat.add(b, k) == x : Nat} = (%Equal.sym(Nat, k, Nat.sub(x, b), L.u32_sub_nat(c, base, lo)) : {Nat.add(b, _) == x : Nat}; N.add_sub_of_le(b, x, lo))
      +safe : N.lt(Nat.add(b, k), L.pow2(32n)) = (%Equal.sym(Nat, Nat.add(b, k), x, sum) : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(c))
      L.u32_to_nat_inj(U32.add(base, d), c, Equal.trans(Nat, U32.to_nat(U32.add(base, d)), Nat.add(b, k), x, L.u32_add_nat(base, d, safe), sum))

def readd(+c: U32, +base: U32) -> {U32.add(base, U32.sub(c, base)) == c : U32}:
  readd_case(U32.is_lt(c, base), c, base, {==})
