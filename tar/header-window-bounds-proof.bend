import Base
import bend-mathlib@0.8.0.0/nat.bend as N

def unscale(+a: Nat, +b: Nat, h: N.le(Nat.mul(a, 4n), Nat.mul(b, 4n))) -> N.le(a, b):
  %N.mul_div_cancel(a, 3n) : N.le(_, b)
  %N.mul_div_cancel(b, 3n) : N.le(Nat.div(Nat.mul(a, 4n), 4n), _)
  N.div_le_div(Nat.mul(a, 4n), Nat.mul(b, 4n), 3n, h)

def words_room(+p: U32, +f: Nat, +m: Nat, +cap: Nat, +e: {m == Nat.mul(f, 4n) : Nat}, +align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat},
    fit: N.le(Nat.add(m, U32.to_nat(p)), Nat.mul(cap, 4n))) -> N.le(Nat.add(f, U32.to_nat(U32.shrn(p, 2n))), cap):
  +q = U32.to_nat(U32.shrn(p, 2n))
  +n = U32.to_nat(p)
  unscale(Nat.add(f, q), cap,
    (%Equal.sym(Nat, Nat.mul(Nat.add(f, q), 4n), Nat.add(Nat.mul(f, 4n), Nat.mul(q, 4n)), N.add_mul(f, q, 4n)) : N.le(_, Nat.mul(cap, 4n));
     %e : N.le(Nat.add(_, Nat.mul(q, 4n)), Nat.mul(cap, 4n));
     %align : N.le(Nat.add(m, _), Nat.mul(cap, 4n));
     fit))

def byte_room(+p: U32, +n: U32, +d: Nat, +w: Nat, frames: N.le(Nat.add(U32.to_nat(p), w), U32.to_nat(n)),
    cap: N.le(U32.to_nat(n), Nat.mul(d, 4n))) -> N.le(Nat.add(w, U32.to_nat(p)), Nat.mul(d, 4n)):
  %N.add_comm(U32.to_nat(p), w) : N.le(_, Nat.mul(d, 4n))
  N.le_trans(Nat.add(U32.to_nat(p), w), U32.to_nat(n), Nat.mul(d, 4n), frames, cap)
