import Base
import ./archive-copy-proof.bend as A
import ./archive-frame-layout-proof.bend as Layout
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./frame-geometry-proof.bend as Geo
import ./frame-write-proof.bend as F
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def grow_lt(+x: Nat, +y: Nat, +l: Nat, +h: N.le(x, y), fit: N.lt(Nat.add(y, 3n), l)) -> N.lt(Nat.add(x, 3n), l):
  N.lt_of_le_of_lt(Nat.add(x, 3n), Nat.add(y, 3n), l, N.add_le_add_right(x, y, 3n, h), fit)

def placement(+o: U32, +d: U32, +r: Nat, +lim: U32, +max: Nat, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +body: Tree.Tree<U32>,
    +ca: {G.Canon(o, a) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool}, +cb: {G.Canon(d, body) == True{} : Bool},
    +slack: N.le(3n, r), +below: N.lt(U32.to_nat(lim), max), +hu: N.le(max, L.pow2(32n)),
    facts: Geo.Save(o, 512, d, r, lim)) -> Layout.Layout(o, a, h, d, body):
  (head, _, _, +raw, +inside, term) = facts
  +p = U32.add(o, 512)
  +u = U32.add(p, d)
  +g = Tar.pad(u)
  +pn = U32.to_nat(p)
  +un = U32.to_nat(u)
  +gn = U32.to_nat(g)
  +dn = U32.to_nat(d)
  +room_g : N.lt(Nat.add(gn, 3n), max) =
    N.lt_of_le_of_lt(Nat.add(gn, 3n), U32.to_nat(lim), max, Geo.three_slack(gn, r, U32.to_nat(lim), term, slack), below)
  +room_u = grow_lt(un, gn, max, inside, room_g)
  +p_le : N.le(pn, un) = (%Equal.sym(Nat, un, Nat.add(pn, dn), raw) : N.le(pn, _); N.le_add_right(pn, dn))
  +room_p = grow_lt(pn, un, max, p_le, room_u)
  Layout.layout(o, a, h, d, body, max, ca, ch, cb,
    (%head : N.lt(Nat.add(_, 3n), max); room_p), (%raw : N.lt(Nat.add(_, 3n), max); room_u), room_g, inside, hu)

def View(+o: U32, +d: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +body: Tree.Tree<U32>) -> Type:
  +p = U32.add(o, 512)
  +out = Tar.pad(U32.add(p, d))
  +r = F.frame_tree(o, a, h, d, body)
  +all = A.content(out, r)
  {G.Canon(out, r) == True{} : Bool} & Prefix.Prefix(A.content(o, a), all) &
  {W.window(U32.to_nat(o), 512n, all) == A.content(512, h) : String} &
  {W.window(U32.to_nat(p), U32.to_nat(d), all) == A.content(d, body) : String}

def views(+o: U32, +d: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +body: Tree.Tree<U32>,
    +pos: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +la: {String.length(A.content(o, a)) == U32.to_nat(o) : Nat},
    +lh: {String.length(A.content(512, h)) == 512n : Nat}, +lb: {String.length(A.content(d, body)) == U32.to_nat(d) : Nat},
    lay: Layout.Layout(o, a, h, d, body)) -> View(o, d, a, h, body):
  (+canon, +eq, z) = lay
  +p = U32.add(o, 512)
  +raw = U32.add(p, d)
  +out = Tar.pad(raw)
  +t = F.frame_tree(o, a, h, d, body)
  (canon, Prefix.layout_prefix(o, a, h, d, body, (canon, eq, z)),
    Prefix.slices(o, a, h, d, body, p, out, t, G.suffix(raw, out, t), pos, la, lh, lb, eq))
