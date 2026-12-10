import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-fill-proof.bend as F
import ./huff-count-nat-proof.bend as WordProof

# Fill writes start, then advances by step for each remaining slot.
def endpoint(f: Nat, i: Nat, +step: Nat) -> Nat:
  match f:
    case 0n:
      i
    case 1n+p:
      endpoint(p, Nat.add(i, step), step)

def end_min(f: Nat, +i: Nat, +s: Nat) -> N.le(i, endpoint(f, i, s)):
  match f:
    case 0n:
      N.le_refl(i)
    case 1n+ +p:
      N.le_trans(i, Nat.add(i, s), endpoint(p, Nat.add(i, s), s), N.le_add_right(i, s), end_min(p, Nat.add(i, s), s))

def end_sum(f: Nat, +i: Nat, +s: Nat) -> {endpoint(f, i, s) == Nat.add(i, Nat.mul(f, s)) : Nat}:
  match f:
    case 0n:
      Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))
    case 1n+ +p:
      %N.add_assoc(i, s, Nat.mul(p, s)) : {endpoint(p, Nat.add(i, s), s) == _ : Nat}
      end_sum(p, Nat.add(i, s), s)

def next(+p: Nat, +i: U32, +s: U32, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    h: N.lt(endpoint(1n+p, U32.to_nat(i), U32.to_nat(s)), limit)) -> {U32.to_nat(U32.add(i, s)) == Nat.add(U32.to_nat(i), U32.to_nat(s)) : Nat}:
  +k = Nat.add(U32.to_nat(i), U32.to_nat(s))
  +z = U32.to_nat(s)
  WordProof.add(i, s, limit, width, N.lt_of_le_of_lt(k, endpoint(p, k, z), limit, end_min(p, k, z), h))

def end_rw(+f: Nat, +i: U32, +s: U32, +limit: Nat, e: {U32.to_nat(U32.add(i, s)) == Nat.add(U32.to_nat(i), U32.to_nat(s)) : Nat},
    h: N.lt(endpoint(1n+f, U32.to_nat(i), U32.to_nat(s)), limit)) -> N.lt(endpoint(f, U32.to_nat(U32.add(i, s)), U32.to_nat(s)), limit):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, s)), Nat.add(U32.to_nat(i), U32.to_nat(s)), e) : N.lt(endpoint(f, _, U32.to_nat(s)), limit)
  h

def last(f: Nat, i: Nat, step: Nat) -> Nat:
  match f:
    case 0n:
      i
    case 1n+p:
      endpoint(p, i, step)

def fits(+d: Nat, f: Nat, +i: U32, +s: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +room: N.lt(endpoint(f, U32.to_nat(i), U32.to_nat(s)), limit), +edge: N.lt(last(f, U32.to_nat(i), U32.to_nat(s)), L.pow2(d))) -> F.fits(d, f, i, s):
  match f:
    case 0n:
      Unit{}
    case 1n+0n:
      (edge, Unit{})
    case 1n+1n+ +p:
      +a = U32.to_nat(i)
      +b = U32.to_nat(s)
      +idx = Nat.add(a, b)
      +e = next(1n+p, i, s, limit, width, room)
      (N.lt_of_le_of_lt(a, endpoint(1n+p, a, b), L.pow2(d), end_min(1n+p, a, b), edge),
        fits(d, 1n+p, U32.add(i, s), s, limit, width, end_rw(1n+p, i, s, limit, e, room),
          (%Equal.sym(Nat, U32.to_nat(U32.add(i, s)), idx, e) : N.lt(endpoint(p, _, b), L.pow2(d)); edge)))

def visits(f: Nat, +i: Nat, +s: Nat, +q: Nat) -> Bool:
  match f:
    case 0n:
      False{}
    case 1n+p:
      Bool.or(Nat.is_eq(i, q), visits(p, Nat.add(i, s), s, q))

def visited(f: Nat, +i: U32, +s: U32, +q: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +room: N.lt(endpoint(f, U32.to_nat(i), U32.to_nat(s)), limit)) ->
    {F.visited(f, i, s, q) == visits(f, U32.to_nat(i), U32.to_nat(s), U32.to_nat(q)) : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +a = U32.to_nat(i)
      +b = U32.to_nat(s)
      +k = U32.to_nat(q)
      +e = next(p, i, s, limit, width, room)
      %Equal.sym(Bool, U32.is_eq(i, q), Nat.is_eq(a, k), L.u32_is_eq_nat(i, q)) :
        {Bool.or(_, F.visited(p, U32.add(i, s), s, q)) == Bool.or(Nat.is_eq(a, k), visits(p, Nat.add(a, b), b, k)) : Bool}
      %e : {Bool.or(Nat.is_eq(a, k), F.visited(p, U32.add(i, s), s, q)) == Bool.or(Nat.is_eq(a, k), visits(p, _, b, k)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(a, k), x), F.visited(p, U32.add(i, s), s, q), visits(p, U32.to_nat(U32.add(i, s)), b, k),
        visited(p, U32.add(i, s), s, q, limit, width, end_rw(p, i, s, limit, e, room)))

type Hit<-n: Nat, -i: Nat, -s: Nat, -q: Nat> is Data:
  HitAt{rank: Nat, in_range: N.lt(rank, n), index: {Nat.add(i, Nat.mul(rank, s)) == q : Nat}}

def extend(+n: Nat, +i: Nat, +s: Nat, +q: Nat, hit: Hit<n, Nat.add(i, s), s, q>) -> Hit<1n+n, i, s, q>:
  HitAt{r, ok, e} = hit
  HitAt{1n+r, ok, (%N.add_assoc(i, s, Nat.mul(r, s)) : {_ == q : Nat}; e)}

def zero_mul(+i: Nat, +s: Nat) -> {Nat.add(i, Nat.mul(0n, s)) == i : Nat}:
  N.add_zero(i)

def hit_now(+n: Nat, +i: Nat, +s: Nat, +q: Nat, e: {Nat.is_eq(i, q) == True{} : Bool}) -> Hit<1n+n, i, s, q>:
  HitAt{0n, N.lt_of_le_of_lt(0n, n, 1n+n, N.zero_le(n), N.lt_succ_self(n)),
    Equal.trans(Nat, Nat.add(i, Nat.mul(0n, s)), i, q, zero_mul(i, s), N.eq_of_is_eq(i, q, e))}

def sound_step(b: Bool, +n: Nat, +i: Nat, +s: Nat, +q: Nat, e: {Nat.is_eq(i, q) == b : Bool},
    h: {Bool.or(b, visits(n, Nat.add(i, s), s, q)) == True{} : Bool},
    tail: {visits(n, Nat.add(i, s), s, q) == True{} : Bool} -> Hit<n, Nat.add(i, s), s, q>) -> Hit<1n+n, i, s, q>:
  match b:
    case True{}:
      hit_now(n, i, s, q, e)
    case False{}:
      extend(n, i, s, q, tail(h))

def sound(f: Nat, +i: Nat, +s: Nat, +q: Nat, h: {visits(f, i, s, q) == True{} : Bool}) -> Hit<f, i, s, q>:
  match f:
    case 0n:
      Empty.absurd(Hit<0n, i, s, q>, N.internal_false_ne_true(h))
    case 1n+ +p:
      sound_step(Nat.is_eq(i, q), p, i, s, q, {==}, h, e => sound(p, Nat.add(i, s), s, q, e))

def hit_true(+i: Nat, +q: Nat, e: {i == q : Nat}) -> {Nat.is_eq(i, q) == True{} : Bool}:
  %Equal.sym(Nat, i, q, e) : {Nat.is_eq(_, q) == True{} : Bool}
  N.is_eq_refl(q)

def or_true_left(b: Bool) -> {Bool.or(True{}, b) == True{} : Bool}:
  {==}

def or_true_right(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def complete(f: Nat, r: Nat, +i: Nat, +s: Nat, +q: Nat, ok: N.lt(r, f), e: {Nat.add(i, Nat.mul(r, s)) == q : Nat}) ->
    {visits(f, i, s, q) == True{} : Bool}:
  match f r:
    case 0n _:
      Empty.absurd({False{} == True{} : Bool}, N.lt_zero(r)(ok))
    case 1n+ +p 0n:
      %Equal.sym(Bool, Nat.is_eq(i, q), True{}, hit_true(i, q, (%zero_mul(i, s) : {_ == q : Nat}; e))) :
        {Bool.or(_, visits(p, Nat.add(i, s), s, q)) == True{} : Bool}
      or_true_left(visits(p, Nat.add(i, s), s, q))
    case 1n+ +p 1n+ +r0:
      %Equal.sym(Bool, visits(p, Nat.add(i, s), s, q), True{},
        complete(p, r0, Nat.add(i, s), s, q, ok, (%Equal.sym(Nat, Nat.add(Nat.add(i, s), Nat.mul(r0, s)), Nat.add(i, Nat.add(s, Nat.mul(r0, s))), N.add_assoc(i, s, Nat.mul(r0, s))) : {_ == q : Nat}; e))) :
        {Bool.or(Nat.is_eq(i, q), _) == True{} : Bool}
      or_true_right(Nat.is_eq(i, q))
