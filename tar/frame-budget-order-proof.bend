import Base
import ./tar.bend as Tar
import bend-mathlib@0.8.0.0/nat.bend as N

def rotate(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(b, a), c) : Nat}:
  %N.add_comm(a, b) : {Nat.add(a, Nat.add(b, c)) == Nat.add(_, c) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.add_assoc(a, b, c))

def order(+o: Nat, +x: Nat, +h: Nat, +p: Nat, +lim: Nat,
    fit: N.le(Nat.add(o, Nat.add(x, Nat.add(h, p))), lim)) -> N.le(Nat.add(o, Nat.add(Nat.add(h, x), p)), lim):
  %rotate(x, h, p) : N.le(Nat.add(o, _), lim)
  fit

def path_budget(+o: U32, +h: U32, +d: U32, +l: U32, +r: Nat, +s: Nat, +lim: U32,
    sum: {s == Nat.add(Nat.add(U32.to_nat(h), r), U32.to_nat(Tar.pad(d))) : Nat},
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(h), r), Nat.add(U32.to_nat(Tar.pad(d)), Nat.add(U32.to_nat(h), U32.to_nat(Tar.pad(l)))))), U32.to_nat(lim))) ->
    N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(h), s), U32.to_nat(Tar.pad(l)))), U32.to_nat(lim)):
  +x = U32.to_nat(o)
  +hn = U32.to_nat(h)
  +pd = U32.to_nat(Tar.pad(d))
  +pl = U32.to_nat(Tar.pad(l))
  +z = U32.to_nat(lim)
  +a = Nat.add(hn, r)
  %Equal.sym(Nat, s, Nat.add(a, pd), sum) : N.le(Nat.add(x, Nat.add(Nat.add(hn, _), pl)), z)
  order(x, Nat.add(a, pd), hn, pl, z,
    (%Equal.sym(Nat, Nat.add(Nat.add(a, pd), Nat.add(hn, pl)), Nat.add(a, Nat.add(pd, Nat.add(hn, pl))), N.add_assoc(a, pd, Nat.add(hn, pl))) : N.le(Nat.add(x, _), z); fit))

def body_budget(+o: U32, +h: U32, +d: U32, +r: Nat, +s: Nat, +lim: U32,
    sum: {s == Nat.add(Nat.add(U32.to_nat(h), r), U32.to_nat(Tar.pad(d))) : Nat},
    fit: N.le(Nat.add(U32.to_nat(o), s), U32.to_nat(lim))) ->
    N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(h), r), U32.to_nat(Tar.pad(d)))), U32.to_nat(lim)):
  %sum : N.le(Nat.add(U32.to_nat(o), _), U32.to_nat(lim))
  fit
