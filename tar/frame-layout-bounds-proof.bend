import Base
import ./archive-bounds-proof.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def extend(+offset: Nat, +used: Nat, +want: Nat, +max: Nat, +h: N.le(want, used), b: N.le(Nat.add(offset, used), max)) -> N.le(Nat.add(offset, want), max):
  N.le_trans(Nat.add(offset, want), Nat.add(offset, used), max, N.add_le_add_left(want, used, offset, h), b)

def range(+p: Nat, +h: Nat, +d: Nat, +r: Nat, +cap: Nat, +limit: Nat, +size: N.le(d, cap), +use: N.le(h, r),
    budget: N.le(Nat.add(p, Nat.add(r, cap)), limit)) -> N.le(Nat.add(Nat.add(p, h), d), limit):
  %Equal.sym(Nat, Nat.add(Nat.add(p, h), d), Nat.add(p, Nat.add(h, d)), N.add_assoc(p, h, d)) : N.le(_, limit)
  extend(p, Nat.add(r, cap), Nat.add(h, d), limit, N.add_le_add(h, d, r, cap, use, size), budget)

def after_header(+p: U32, +h: U32, +d: U32, +pad: U32, +reserve: Nat, +limit: U32,
    +use: N.le(U32.to_nat(h), reserve), +sd: N.le(U32.to_nat(d), U32.to_nat(pad)),
    +budget: N.le(Nat.add(U32.to_nat(p), Nat.add(reserve, U32.to_nat(pad))), U32.to_nat(limit))) ->
    N.le(Nat.add(U32.to_nat(U32.add(p, h)), U32.to_nat(d)), U32.to_nat(limit)):
  +a = U32.to_nat(p)
  +b = U32.to_nat(h)
  +c = U32.to_nat(d)
  +x = U32.to_nat(pad)
  +l = U32.to_nat(limit)
  +head : N.le(Nat.add(a, b), l) = extend(a, Nat.add(reserve, x), b, l, N.le_trans(b, reserve, Nat.add(reserve, x), use, N.le_add_right(reserve, x)), budget)
  %Equal.sym(Nat, U32.to_nat(U32.add(p, h)), Nat.add(a, b), B.exact(p, h, limit, head)) : N.le(Nat.add(_, c), l)
  range(a, b, c, reserve, x, l, sd, use, budget)

def biased(+p: U32, +h: U32, +d: U32, +pad: U32, +b: Nat, +reserve: Nat, +limit: U32,
    +use: N.le(Nat.add(U32.to_nat(h), b), reserve), +sd: N.le(U32.to_nat(d), U32.to_nat(pad)),
    +budget: N.le(Nat.add(U32.to_nat(p), Nat.add(reserve, U32.to_nat(pad))), U32.to_nat(limit))) ->
    N.le(Nat.add(Nat.add(U32.to_nat(U32.add(p, h)), U32.to_nat(d)), b), U32.to_nat(limit)):
  +a = U32.to_nat(p)
  +hn = U32.to_nat(h)
  +dn = U32.to_nat(d)
  +pd = U32.to_nat(pad)
  +l = U32.to_nat(limit)
  +pre : N.le(hn, reserve) = N.le_trans(hn, Nat.add(hn, b), reserve, N.le_add_right(hn, b), use)
  +head : N.le(Nat.add(a, hn), l) = extend(a, Nat.add(reserve, pd), hn, l, N.le_trans(hn, reserve, Nat.add(reserve, pd), pre, N.le_add_right(reserve, pd)), budget)
  +x : {Nat.add(Nat.add(Nat.add(a, hn), dn), b) == Nat.add(Nat.add(a, Nat.add(hn, b)), dn) : Nat} =
    (%Equal.sym(Nat, Nat.add(Nat.add(Nat.add(a, hn), dn), b), Nat.add(Nat.add(a, hn), Nat.add(dn, b)), N.add_assoc(Nat.add(a, hn), dn, b)) : {_ == Nat.add(Nat.add(a, Nat.add(hn, b)), dn) : Nat};
     %N.add_assoc(a, hn, b) : {Nat.add(Nat.add(a, hn), Nat.add(dn, b)) == Nat.add(_, dn) : Nat};
     %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(a, hn), b), dn), Nat.add(Nat.add(a, hn), Nat.add(b, dn)), N.add_assoc(Nat.add(a, hn), b, dn)) :
       {Nat.add(Nat.add(a, hn), Nat.add(dn, b)) == _ : Nat};
     Equal.cong(Nat, Nat, y => Nat.add(Nat.add(a, hn), y), Nat.add(dn, b), Nat.add(b, dn), N.add_comm(dn, b)))
  %Equal.sym(Nat, U32.to_nat(U32.add(p, h)), Nat.add(a, hn), B.exact(p, h, limit, head)) : N.le(Nat.add(Nat.add(_, dn), b), l)
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(a, hn), dn), b), Nat.add(Nat.add(a, Nat.add(hn, b)), dn), x) : N.le(_, l)
  range(a, Nat.add(hn, b), dn, reserve, pd, l, sd, use, budget)
