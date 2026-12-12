import Base
import ./archive-alignment-proof.bend as Align
import ./archive-bounds-proof.bend as B
import ./frame-layout-bounds-proof.bend as Fit
import ./frame-room-proof.bend as R
import ./tar.bend as Tar
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_block(+q: Nat, +b: Nat, +p: Nat, +out: Nat, +align: {p == Nat.mul(q, b) : Nat}, eq: {out == Nat.add(p, b) : Nat}) ->
    {out == Nat.mul(1n+q, b) : Nat}:
  %Equal.sym(Nat, Nat.mul(1n+q, b), Nat.add(Nat.mul(q, b), b), Align.next_mul(q, b)) : {out == _ : Nat}
  %align : {out == Nat.add(_, b) : Nat}
  eq

def three_slack(+a: Nat, +r: Nat, +max: Nat, h: N.le(Nat.add(a, r), max), rest: N.le(3n, r)) -> N.le(Nat.add(a, 3n), max):
  Fit.extend(a, r, 3n, max, rest, h)

def lt_bound(+x: Nat, +lim: U32, h: N.le(x, U32.to_nat(lim))) -> N.lt(x, L.pow2(32n)):
  N.lt_of_le_of_lt(x, U32.to_nat(lim), L.pow2(32n), h, L.u32_to_nat_lt(lim))

def ge(+a: U32, +m: U32, +pad: U32, +g: U32, +lim: U32, +e: {U32.to_nat(g) == Nat.add(U32.to_nat(a), U32.to_nat(pad)) : Nat},
    +bounded: N.le(Nat.add(U32.to_nat(a), U32.to_nat(m)), U32.to_nat(lim)), le: N.le(U32.to_nat(m), U32.to_nat(pad))) -> N.le(U32.to_nat(U32.add(a, m)), U32.to_nat(g)):
  %Equal.sym(Nat, U32.to_nat(U32.add(a, m)), Nat.add(U32.to_nat(a), U32.to_nat(m)), B.exact(a, m, lim, bounded)) : N.le(_, U32.to_nat(g))
  %Equal.sym(Nat, U32.to_nat(g), Nat.add(U32.to_nat(a), U32.to_nat(pad)), e) : N.le(Nat.add(U32.to_nat(a), U32.to_nat(m)), _)
  N.add_le_add_left(U32.to_nat(m), U32.to_nat(pad), U32.to_nat(a), le)

def reserve(+a: U32, +m: U32, +g: U32, +r: Nat, +limit: U32,
    eq: {U32.to_nat(g) == Nat.add(U32.to_nat(a), U32.to_nat(m)) : Nat},
    fit: N.le(Nat.add(U32.to_nat(a), Nat.add(r, U32.to_nat(m))), U32.to_nat(limit))) -> N.le(Nat.add(U32.to_nat(g), r), U32.to_nat(limit)):
  +x = U32.to_nat(a)
  +y = U32.to_nat(m)
  +l = U32.to_nat(limit)
  %Equal.sym(Nat, U32.to_nat(g), Nat.add(x, y), eq) : N.le(Nat.add(_, r), l)
  %Equal.sym(Nat, Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), N.add_assoc(x, y, r)) : N.le(_, l)
  %N.add_comm(r, y) : N.le(Nat.add(x, _), l)
  fit

def Save(+o: U32, +h: U32, +d: U32, +r: Nat, +limit: U32) -> Type:
  +p = U32.add(o, h)
  +pd = Tar.pad(d)
  +g = Tar.pad(U32.add(p, d))
  {U32.to_nat(p) == Nat.add(U32.to_nat(o), U32.to_nat(h)) : Nat} &
  {g == U32.add(p, pd) : U32} &
  {U32.to_nat(g) == Nat.add(U32.to_nat(p), U32.to_nat(pd)) : Nat} &
  {U32.to_nat(U32.add(p, d)) == Nat.add(U32.to_nat(p), U32.to_nat(d)) : Nat} &
  N.le(U32.to_nat(U32.add(p, d)), U32.to_nat(g)) &
  N.le(Nat.add(U32.to_nat(g), r), U32.to_nat(limit))

def finish(+o: U32, +h: U32, +d: U32, +r: Nat, +lim: U32,
    hor: {U32.to_nat(U32.add(o, h)) == Nat.add(U32.to_nat(o), U32.to_nat(h)) : Nat},
    +fit_d: N.le(Nat.add(U32.to_nat(U32.add(o, h)), U32.to_nat(d)), U32.to_nat(lim)),
    +le: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    fit_r: N.le(Nat.add(U32.to_nat(U32.add(o, h)), Nat.add(r, U32.to_nat(Tar.pad(d)))), U32.to_nat(lim)),
    tail: {Tar.pad(U32.add(U32.add(o, h), d)) == U32.add(U32.add(o, h), Tar.pad(d)) : U32} &
      {U32.to_nat(Tar.pad(U32.add(U32.add(o, h), d))) == Nat.add(U32.to_nat(U32.add(o, h)), U32.to_nat(Tar.pad(d))) : Nat}) -> Save(o, h, d, r, lim):
  (+exact, +nat) = tail
  +p = U32.add(o, h)
  +pd = Tar.pad(d)
  +g = Tar.pad(U32.add(p, d))
  (hor, exact, nat, B.exact(p, d, lim, fit_d), ge(p, d, pd, g, lim, nat, fit_d, le), reserve(p, pd, g, r, lim, nat, fit_r))

def frame(+o: U32, +h: U32, +d: U32, +r: Nat, +lim: U32, +k: Nat, +q: Nat,
    +block: {U32.to_nat(h) == 1n+k : Nat}, +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat},
    +ostart: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat}, +rb: N.le(k, r), +sz: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    +fit: N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(h), r), U32.to_nat(Tar.pad(d)))), U32.to_nat(lim))) -> Save(o, h, d, r, lim):
  +x = U32.to_nat(o)
  +y = U32.to_nat(h)
  +p = U32.add(o, h)
  +pd = Tar.pad(d)
  +pn = U32.to_nat(pd)
  +max = U32.to_nat(lim)
  +rem = Nat.add(r, pn)
  +hp = Nat.add(x, y)
  +p_room : N.le(hp, max) =
    Fit.extend(x, Nat.add(Nat.add(y, r), pn), y, max, N.le_trans(y, Nat.add(y, r), Nat.add(Nat.add(y, r), pn),
      N.le_add_right(y, r), N.le_add_right(Nat.add(y, r), pn)), fit)
  +ep = B.exact(o, h, lim, p_room)
  +frame_fits : N.le(Nat.add(U32.to_nat(p), rem), max) =
    (%Equal.sym(Nat, U32.to_nat(p), hp, ep) : N.le(Nat.add(_, rem), max);
     %Equal.sym(Nat, Nat.add(hp, rem), Nat.add(x, Nat.add(y, rem)), N.add_assoc(x, y, rem)) : N.le(_, max);
     %N.add_assoc(y, r, pn) : N.le(Nat.add(x, _), max);
     fit)
  +a : {U32.to_nat(p) == Nat.mul(1n+q, 1n+k) : Nat} =
    add_block(q, 1n+k, x, U32.to_nat(p), ostart, (%block : {U32.to_nat(p) == Nat.add(x, _) : Nat}; ep))
  +body = Fit.after_header(o, h, d, pd, Nat.add(y, r), lim, N.le_add_right(y, r), sz, fit)
  +pad_fits = Fit.biased(o, h, d, pd, k, Nat.add(y, r), lim, N.add_le_add_left(k, r, y, rb), sz, fit)
  finish(o, h, d, r, lim, ep, body, sz, frame_fits,
    R.frame_end(k, p, d, 1n+q, scale, bias, a, lt_bound(Nat.add(Nat.add(U32.to_nat(p), U32.to_nat(d)), k), lim, pad_fits)))
