import Base
import ./archive-grow-proof.bend as G
import ./frame-advance-proof.bend as Advance
import ./frame-built-proof.bend as Built
import ./frame-geometry-proof.bend as Geo
import ./encoder-frame-proof.bend as F
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Ready(+o: U32, +d: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +b: Tree.Tree<U32>, +r: Nat, +limit: U32, +max: Nat, +k: Nat) -> Type:
  +p = U32.add(o, 512)
  +u = U32.add(p, d)
  +n = Tar.pad(u)
  {U32.to_nat(p) == Nat.add(U32.to_nat(o), 512n) : Nat} &
  {n == U32.add(p, Tar.pad(d)) : U32} &
  {U32.to_nat(n) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))) : Nat} &
  N.le(Nat.add(U32.to_nat(p), U32.to_nat(d)), U32.to_nat(n)) &
  N.le(Nat.add(U32.to_nat(n), r), U32.to_nat(limit)) &
  N.lt(Nat.add(U32.to_nat(n), 3n), max) &
  (&q: Nat -> {U32.to_nat(n) == Nat.mul(q, 1n+k) : Nat} & N.le(1n+U32.to_nat(U32.shrn(o, 9n)), U32.to_nat(U32.shrn(n, 9n)))) &
  Built.View(o, d, a, h, b)

def finished(+o: U32, +d: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +b: Tree.Tree<U32>, +q: Nat, +k: Nat, +r: Nat, +lim: U32, +max: Nat,
    +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat}, +block: {512n == 1n+k : Nat},
    +begin: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat}, +keep: N.le(k, r), +small: N.le(3n, r),
    +hu: N.le(max, L.pow2(32n)), +hlim: N.lt(U32.to_nat(lim), max), +size: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    +ca: {G.Canon(o, a) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool}, +cb: {G.Canon(d, b) == True{} : Bool},
    got: Geo.Save(o, 512, d, r, lim)) -> Ready(o, d, a, h, b, r, lim, max, k):
  (+hdr, +end, +total, +raw, +inside, kept) = got
  +p = U32.add(o, 512)
  +n = F.next(o, d)
  +on = U32.to_nat(o)
  +pn = U32.to_nat(p)
  +dn = U32.to_nat(d)
  +nn = U32.to_nat(n)
  +pd = U32.to_nat(Tar.pad(d))
  +gn = U32.to_nat(U32.add(p, d))
  +reserve : N.le(Nat.add(nn, r), U32.to_nat(lim)) = kept
  +room = N.lt_of_le_of_lt(Nat.add(nn, 3n), U32.to_nat(lim), max, Geo.three_slack(nn, r, U32.to_nat(lim), reserve, small), hlim)
  +head_fit : N.le(pn, nn) =
    (%Equal.sym(Nat, nn, Nat.add(pn, pd), total) : N.le(pn, _); N.le_add_right(pn, pd))
  +old_fit : N.le(on, nn) =
    N.le_trans(on, pn, nn, (%Equal.sym(Nat, pn, Nat.add(on, 512n), hdr) : N.le(on, _); N.le_add_right(on, 512n)), head_fit)
  +hdr_fit : N.le(512n, nn) =
    N.le_trans(512n, pn, nn, (%Equal.sym(Nat, pn, Nat.add(on, 512n), hdr) : N.le(512n, _); N.le_add_left(512n, on)), head_fit)
  +data_fit : N.le(dn, nn) =
    N.le_trans(dn, gn, nn, (%Equal.sym(Nat, gn, Nat.add(pn, dn), raw) : N.le(dn, _); N.le_add_left(dn, pn)), inside)
  (hdr, end, total, (%raw : N.le(_, nn); inside), reserve, room,
    Advance.advance(o, p, n, d, q, k, r, lim, (%block : {pn == Nat.add(on, _) : Nat}; hdr), scale, bias, begin, total, size, keep, reserve),
    Built.views(o, d, a, h, b, hdr,
      G.content_len(o, a, ca, max, Built.grow_lt(on, nn, max, old_fit, room), hu),
      G.content_len(512, h, ch, max, Built.grow_lt(512n, nn, max, hdr_fit, room), hu),
      G.content_len(d, b, cb, max, Built.grow_lt(dn, nn, max, data_fit, room), hu),
      Built.placement(o, d, r, lim, max, a, h, b, ca, ch, cb, small, hlim, hu, (hdr, end, total, raw, inside, reserve))))
