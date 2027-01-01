import Base
import ./archive-bounds-proof.bend as B
import ./archive-copy-proof.bend as Copy
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def minus(+x: U32, +y: U32, +z: U32, +e: {U32.to_nat(x) == Nat.add(U32.to_nat(y), U32.to_nat(z)) : Nat}) -> {U32.sub(x, y) == z : U32}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  +c = U32.to_nat(z)
  +le : N.le(b, a) = (%Equal.sym(Nat, a, Nat.add(b, c), e) : N.le(b, _); N.le_add_right(b, c))
  L.u32_to_nat_inj(U32.sub(x, y), z,
    Equal.trans(Nat, U32.to_nat(U32.sub(x, y)), Nat.sub(a, b), c, L.u32_sub_nat(x, y, le),
      (%Equal.sym(Nat, a, Nat.add(b, c), e) : {Nat.sub(_, b) == c : Nat};
       %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), N.add_comm(b, c)) : {Nat.sub(_, b) == c : Nat};
       N.add_sub_cancel(c, b))))

def remaining(+p: U32, +hi: U32, +n: U32, +exact: {U32.to_nat(hi) == Nat.add(U32.to_nat(p), U32.to_nat(n)) : Nat},
    step: N.lt(U32.to_nat(p), U32.to_nat(hi))) -> {U32.sub(hi, U32.min(p, hi)) == n : U32}:
  %Equal.sym(U32, U32.min(p, hi), p, Copy.min_left(p, hi, N.le_of_lt(U32.to_nat(p), U32.to_nat(hi), step))) : {U32.sub(hi, _) == n : U32}
  minus(hi, p, n, exact)

def before_size(+a: U32, +b: U32, +len: U32, +c: U32,
    +total: {U32.to_nat(b) == Nat.add(U32.to_nat(a), U32.to_nat(c)) : Nat}, +last: N.le(U32.to_nat(b), U32.to_nat(len))) ->
    {U32.add(a, c) == b : U32}:
  +x = U32.to_nat(b)
  +s = Nat.add(U32.to_nat(a), U32.to_nat(c))
  L.u32_to_nat_inj(U32.add(a, c), b,
    (%Equal.sym(Nat, x, s, total) : {U32.to_nat(U32.add(a, c)) == _ : Nat};
     B.exact(a, c, len, (%total : N.le(_, U32.to_nat(len)); last))))
