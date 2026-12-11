import Base
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./frame-write-proof.bend as F
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Appended(+n: U32, +a: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>) -> Type:
  +t = Packed.append(n, a, m, b)
  {A.content(U32.add(n, m), t) == A.content(n, a) ++ A.content(m, b) : String} &
  {G.Canon(U32.add(n, m), t) == True{} : Bool}

def append_frame(+n: U32, +a: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>, +h: U32, +head: Tree.Tree<U32>,
    +bc: {G.Canon(m, b) == True{} : Bool}, +limit: Nat,
    +need: N.lt(Nat.add(Nat.add(U32.to_nat(U32.add(n, h)), U32.to_nat(m)), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    p: Appended(n, a, h, head)) ->
    {A.content(U32.add(U32.add(n, h), m), Packed.append(U32.add(n, h), Packed.append(n, a, h, head), m, b)) ==
      (A.content(n, a) ++ A.content(h, head)) ++ A.content(m, b) : String} &
    {G.Canon(U32.add(U32.add(n, h), m), Packed.append(U32.add(n, h), Packed.append(n, a, h, head), m, b)) == True{} : Bool}:
  (ea, ha) = p
  +j = U32.add(n, h)
  +t = Packed.append(n, a, h, head)
  (eb, hb) = Buffer.append_tree(j, t, m, b, ha, bc, limit, need, hu)
  (%ea : {A.content(U32.add(j, m), Packed.append(j, t, m, b)) == _ ++ A.content(m, b) : String}; eb, hb)

def Layout(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>) -> Type:
  +e = U32.add(U32.add(n, 512), m)
  +p = Tar.pad(e)
  +t = F.frame_tree(n, a, h, m, b)
  {G.Canon(p, t) == True{} : Bool} &
  {A.content(p, t) == ((A.content(n, a) ++ A.content(512, h)) ++ A.content(m, b)) ++ G.suffix(e, p, t) : String} &
  Lane.Zero(G.suffix(e, p, t))

def pad_frame(+n: U32, +a: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>, +h: Tree.Tree<U32>, +lim: Nat,
    +need: N.lt(Nat.add(U32.to_nat(Tar.pad(U32.add(U32.add(n, 512), m))), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +ge: N.le(U32.to_nat(U32.add(U32.add(n, 512), m)), U32.to_nat(Tar.pad(U32.add(U32.add(n, 512), m)))),
    payload: {A.content(U32.add(U32.add(n, 512), m), F.payload_tree(n, a, h, m, b)) ==
      (A.content(n, a) ++ A.content(512, h)) ++ A.content(m, b) : String} &
    {G.Canon(U32.add(U32.add(n, 512), m), F.payload_tree(n, a, h, m, b)) == True{} : Bool}) -> Layout(n, a, h, m, b):
  (eq, c) = payload
  +e = U32.add(U32.add(n, 512), m)
  +p = Tar.pad(e)
  +t = F.payload_tree(n, a, h, m, b)
  +g = F.frame_tree(n, a, h, m, b)
  +s = G.suffix(e, p, g)
  (cg, eg, zg) = G.grow(e, p, t, lim, c, need, hu, ge)
  (cg, (%eq : {A.content(p, g) == _ ++ s : String}; eg), zg)
