import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scale(d: Nat, n: Nat) -> Nat:
  match d:
    case 0n:
      n
    case 1n+p:
      scale(p, Nat.double(n))

def scale_le(d: Nat, +a: Nat, +b: Nat, h: N.le(a, b)) -> N.le(scale(d, a), scale(d, b)):
  match d:
    case 0n:
      h
    case 1n+p:
      scale_le(p, Nat.double(a), Nat.double(b), N.double_le_double(a, b, h))

def scale_ge(d: Nat, +a: Nat) -> N.le(a, scale(d, a)):
  match d:
    case 0n:
      N.le_refl(a)
    case 1n+ +p:
      N.le_trans(a, Nat.double(a), scale(p, Nat.double(a)),
        (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), N.double_eq_add(a)) : N.le(a, _); N.le_add_right(a, a)),
        scale_ge(p, Nat.double(a)))

def scale_pow(d: Nat, +a: Nat) -> {scale(d, a) == Nat.mul(a, L.pow2(d)) : Nat}:
  match d:
    case 0n:
      Equal.sym(Nat, Nat.mul(a, 1n), a, N.mul_one(a))
    case 1n+ +p:
      %N.mul_double_sym(a, L.pow2(p)) : {scale(p, Nat.double(a)) == _ : Nat}
      %Equal.sym(Nat, Nat.mul(a, L.pow2(p)), Nat.mul(L.pow2(p), a), N.mul_comm(a, L.pow2(p))) : {scale(p, Nat.double(a)) == Nat.double(_) : Nat}
      %Equal.sym(Nat, Nat.double(Nat.mul(L.pow2(p), a)), Nat.mul(L.pow2(p), Nat.double(a)), N.mul_double_sym(L.pow2(p), a)) :
        {scale(p, Nat.double(a)) == _ : Nat}
      %N.mul_comm(Nat.double(a), L.pow2(p)) : {scale(p, Nat.double(a)) == _ : Nat}
      scale_pow(p, Nat.double(a))

# Integer Kraft weight: each length uses one slot for every suffix at max width.
def demand(~S: Data, ~counts: S -> Nat -> Nat, f: Nat, +s: S, +l: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+ +p:
      Nat.add(scale(p, counts(s, l)), demand(~S, ~counts, p, s, 1n+l))

def capacity(f: Nat, n: Nat) -> Nat:
  match f:
    case 0n:
      n
    case 1n+p:
      scale(p, n)

def accept(~S: Data, ~counts: S -> Nat -> Nat, f: Nat, +s: S, +l: Nat, +left: Nat) -> Bool:
  match f:
    case 0n:
      True{}
    case 1n+p:
      +c = counts(s, l)
      Bool.and(Nat.is_le(c, left), accept(~S, ~counts, p, s, 1n+l, Nat.double(Nat.sub(left, c))))

def scale_add(d: Nat, +a: Nat, +b: Nat) ->
    {scale(d, Nat.add(a, b)) == Nat.add(scale(d, a), scale(d, b)) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), N.double_add(a, b)) :
        {scale(p, _) == Nat.add(scale(p, Nat.double(a)), scale(p, Nat.double(b))) : Nat}
      scale_add(p, Nat.double(a), Nat.double(b))

def scale_lt(d: Nat, +a: Nat, +b: Nat, h: N.lt(a, b)) -> N.lt(scale(d, a), scale(d, b)):
  match d:
    case 0n:
      h
    case 1n+p:
      scale_lt(p, Nat.double(a), Nat.double(b), N.double_lt_double(a, b, h))

def not_le(a: Nat, b: Nat, h: N.lt(b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n _:
      Empty.absurd({Nat.is_le(0n, b) == False{} : Bool}, N.lt_zero(b)(h))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      not_le(p, q, h)

def rearrange(+d: Nat, +c: Nat, +left: Nat, +tail: Nat, h: N.le(c, left)) ->
    {Nat.is_le(tail, scale(d, Nat.sub(left, c))) == Nat.is_le(Nat.add(scale(d, c), tail), scale(d, left)) : Bool}:
  +rest = Nat.sub(left, c)
  %N.add_sub_of_le(c, left, h) : {Nat.is_le(tail, scale(d, rest)) == Nat.is_le(Nat.add(scale(d, c), tail), scale(d, _)) : Bool}
  %Equal.sym(Nat, scale(d, Nat.add(c, rest)), Nat.add(scale(d, c), scale(d, rest)), scale_add(d, c, rest)) :
    {Nat.is_le(tail, scale(d, rest)) == Nat.is_le(Nat.add(scale(d, c), tail), _) : Bool}
  N.add_le_add_iff_left(scale(d, c), tail, scale(d, rest))

def tail_capacity(~S: Data, ~counts: S -> Nat -> Nat, f: Nat, +s: S, +l: Nat, +left: Nat) ->
    {Nat.is_le(demand(~S, ~counts, f, s, l), capacity(f, Nat.double(left))) == Nat.is_le(demand(~S, ~counts, f, s, l), scale(f, left)) : Bool}:
  match f:
    case 0n:
      Equal.trans(Bool, Nat.is_le(0n, Nat.double(left)), True{}, Nat.is_le(0n, left),
        N.zero_le(Nat.double(left)), Equal.sym(Bool, Nat.is_le(0n, left), True{}, N.zero_le(left)))
    case 1n+p:
      {==}

def step(~S: Data, ~counts: S -> Nat -> Nat, ok: Bool, +p: Nat, +s: S, +l: Nat, +left: Nat, e: {Nat.is_le(counts(s, l), left) == ok : Bool},
    tail: {accept(~S, ~counts, p, s, 1n+l, Nat.double(Nat.sub(left, counts(s, l)))) == Nat.is_le(demand(~S, ~counts, p, s, 1n+l), capacity(p, Nat.double(Nat.sub(left, counts(s, l))))) : Bool}) ->
    {Bool.and(ok, accept(~S, ~counts, p, s, 1n+l, Nat.double(Nat.sub(left, counts(s, l))))) == Nat.is_le(demand(~S, ~counts, 1n+p, s, l), capacity(1n+p, left)) : Bool}:
  match ok:
    case True{}:
      +c = counts(s, l)
      +rem = Nat.sub(left, c)
      +need = demand(~S, ~counts, p, s, 1n+l)
      %rearrange(p, c, left, need, e) : {accept(~S, ~counts, p, s, 1n+l, Nat.double(rem)) == _ : Bool}
      %tail_capacity(~S, ~counts, p, s, 1n+l, rem) : {accept(~S, ~counts, p, s, 1n+l, Nat.double(rem)) == _ : Bool}
      tail
    case False{}:
      +c = counts(s, l)
      +needed = scale(p, c)
      +free = scale(p, left)
      +demand_tail = demand(~S, ~counts, p, s, 1n+l)
      Equal.sym(Bool, Nat.is_le(Nat.add(needed, demand_tail), free), False{},
        not_le(Nat.add(needed, demand_tail), free,
          N.lt_of_lt_of_le(free, needed, Nat.add(needed, demand_tail), scale_lt(p, left, c, N.lt_of_not_le(c, left, e)), N.le_add_right(needed, demand_tail))))

def exact(~S: Data, ~counts: S -> Nat -> Nat, f: Nat, +s: S, +l: Nat, +left: Nat) ->
    {accept(~S, ~counts, f, s, l, left) == Nat.is_le(demand(~S, ~counts, f, s, l), capacity(f, left)) : Bool}:
  match f:
    case 0n:
      Equal.sym(Bool, Nat.is_le(0n, left), True{}, N.zero_le(left))
    case 1n+ +p:
      +c = counts(s, l)
      step(~S, ~counts, Nat.is_le(c, left), p, s, l, left, {==}, exact(~S, ~counts, p, s, 1n+l, Nat.double(Nat.sub(left, c))))
