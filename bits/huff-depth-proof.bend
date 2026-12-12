import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-halving-proof.bend as H
import bend-mathlib@0.8.0.0/u32.bend as U

def gt_lt(+a: U32, +b: U32) -> {U32.is_gt(a, b) == Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) : Bool}:
  Equal.trans(Bool, U32.is_gt(a, b), Nat.is_gt(U32.to_nat(a), U32.to_nat(b)), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)),
    U.u32_is_gt_to_nat(a, b), N.is_gt_eq_is_lt(U32.to_nat(a), U32.to_nat(b)))

def inc(active: Bool, +a: Nat) -> {Bool.pick(Nat, active, 1n+1n+a, 1n+a) == 1n+Bool.pick(Nat, active, 1n+a, a) : Nat}:
  match active:
    case True{}: {==}
    case False{}: {==}

def lift(+fuel: Nat, +v: U32, +a: Nat) -> {B.depth(fuel, v, 1n+a) == 1n+B.depth(fuel, v, a) : Nat}:
  match fuel:
    case 0n: {==}
    case 1n+ +p:
      +act = U32.is_gt(v, 1)
      +next = H.next(v)
      +picked = Bool.pick(Nat, act, 1n+a, a)
      %Equal.sym(Nat, Bool.pick(Nat, act, 1n+1n+a, 1n+a), 1n+picked, inc(act, a)) : {B.depth(p, next, _) == 1n+B.depth(p, next, picked) : Nat}
      lift(p, next, picked)

def Bounds(+v: U32, +d: Nat, +fuel: Nat) -> Type:
  N.le(U32.to_nat(v), L.pow2(d)) & N.le(d, fuel)

def finish(active: Bool, +p: Nat, +v: U32, test: {U32.is_gt(v, 1) == active : Bool},
    restore: N.le(U32.to_nat(v), Nat.double(U32.to_nat(H.next(v)))), rec: Bounds(H.next(v), B.depth(p, H.next(v), 0n), p)) ->
    Bounds(v, B.depth(p, H.next(v), Bool.pick(Nat, active, 1n, 0n)), 1n+p):
  match active rec:
    case False{} Tuple{enough, fuel}:
      +q = H.next(v)
      +d = B.depth(p, q, 0n)
      ge : {Nat.is_lt(1n, U32.to_nat(v)) == False{} : Bool} = (%gt_lt(v, 1) : {_ == False{} : Bool}; test)
      (N.le_trans(U32.to_nat(v), 1n, L.pow2(d), N.le_of_not_lt(1n, U32.to_nat(v), ge), N.succ_le_of_lt(0n, L.pow2(d), F.pow2_pos(d))),
        N.le_trans(d, p, 1n+p, fuel, N.le_of_lt(p, 1n+p, N.lt_succ_of_le(p, p, N.le_refl(p)))))
    case True{} Tuple{enough, fuel}:
      +q = H.next(v)
      +d = B.depth(p, q, 0n)
      %Equal.sym(Nat, B.depth(p, q, 1n), 1n+d, lift(p, q, 0n)) : Bounds(v, _, 1n+p)
      (N.le_trans(U32.to_nat(v), Nat.double(U32.to_nat(q)), L.pow2(1n+d), restore, N.double_le_double(U32.to_nat(q), L.pow2(d), enough)), fuel)

def horizon(+p: Nat, +limit: Nat, cap: N.lt(1n+L.pow2(1n+p), limit)) -> N.lt(1n+L.pow2(p), limit):
  +a = L.pow2(p)
  +b = Nat.double(a)
  grow : N.le(a, b) = (%Equal.sym(Nat, b, Nat.add(a, a), N.double_eq_add(a)) : N.le(a, _); N.le_add_right(a, a))
  N.lt_of_le_of_lt(1n+a, 1n+b, limit, N.add_le_add_left(a, b, 1n, grow), cap)

def cover(fuel: Nat, +v: U32, +limit: Nat, +modulus: {L.pow2(32n) == limit : Nat},
    +safe: N.lt(1n+L.pow2(fuel), limit), +room: N.le(U32.to_nat(v), L.pow2(fuel))) -> Bounds(v, B.depth(fuel, v, 0n), fuel):
  match fuel:
    case 0n: (room, {==})
    case 1n+ +p:
      +q = H.next(v)
      +x = U32.to_nat(v)
      +b = L.pow2(p)
      +h = N.lt_of_le_of_lt(1n+x, 1n+Nat.double(b), limit, N.add_le_add_left(x, Nat.double(b), 1n, room), safe)
      +split = H.split(v, limit, modulus, h)
      next_room : N.le(U32.to_nat(q), b) = H.upper(x, U32.to_nat(q), H.rem(v), b, split, room)
      cover_rest : Bounds(q, B.depth(p, q, 0n), p) = cover(p, q, limit, modulus, horizon(p, limit, safe), next_room)
      finish(U32.is_gt(v, 1), p, v, {==}, H.restore(x, U32.to_nat(q), H.rem(v), split, H.rem_small(v)), cover_rest)
