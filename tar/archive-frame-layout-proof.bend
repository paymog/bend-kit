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

def append_layout(+j: U32, +t: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>, +a: String,
    prior: {A.content(j, t) == a : String}, facts: Appended(j, t, m, b)) ->
    {A.content(U32.add(j, m), Packed.append(j, t, m, b)) == a ++ A.content(m, b) : String} &
    {G.Canon(U32.add(j, m), Packed.append(j, t, m, b)) == True{} : Bool}:
  (e, c) = facts
  (%prior : {A.content(U32.add(j, m), Packed.append(j, t, m, b)) == _ ++ A.content(m, b) : String}; e, c)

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
  append_layout(j, t, m, b, A.content(n, a) ++ A.content(h, head), ea, Buffer.append_tree(j, t, m, b, ha, bc, limit, need, hu))

def Layout(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>) -> Type:
  +e = U32.add(U32.add(n, 512), m)
  +p = Tar.pad(e)
  +t = F.frame_tree(n, a, h, m, b)
  {G.Canon(p, t) == True{} : Bool} &
  {A.content(p, t) == ((A.content(n, a) ++ A.content(512, h)) ++ A.content(m, b)) ++ G.suffix(e, p, t) : String} &
  Lane.Zero(G.suffix(e, p, t))

def grow_layout(+e: U32, +p: U32, +t: Tree.Tree<U32>, +g: Tree.Tree<U32>, +raw: String, eq: {A.content(e, t) == raw : String},
    facts: {G.Canon(p, g) == True{} : Bool} & {A.content(p, g) == A.content(e, t) ++ G.suffix(e, p, g) : String} & Lane.Zero(G.suffix(e, p, g))) ->
    {G.Canon(p, g) == True{} : Bool} & {A.content(p, g) == raw ++ G.suffix(e, p, g) : String} & Lane.Zero(G.suffix(e, p, g)):
  (c, e0, z) = facts
  (c, (%eq : {A.content(p, g) == _ ++ G.suffix(e, p, g) : String}; e0), z)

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
  grow_layout(e, p, t, g, (A.content(n, a) ++ A.content(512, h)) ++ A.content(m, b), eq, G.grow(e, p, t, lim, c, need, hu, ge))

def layout(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>, +lim: Nat,
    +ac: {G.Canon(n, a) == True{} : Bool}, +hc: {G.Canon(512, h) == True{} : Bool}, +bc: {G.Canon(m, b) == True{} : Bool},
    +head: N.lt(Nat.add(Nat.add(U32.to_nat(n), 512n), 3n), lim),
    +body: N.lt(Nat.add(Nat.add(U32.to_nat(U32.add(n, 512)), U32.to_nat(m)), 3n), lim),
    +padded: N.lt(Nat.add(U32.to_nat(Tar.pad(U32.add(U32.add(n, 512), m))), 3n), lim),
    +ge: N.le(U32.to_nat(U32.add(U32.add(n, 512), m)), U32.to_nat(Tar.pad(U32.add(U32.add(n, 512), m)))),
    +hu: N.le(lim, L.pow2(32n))) -> Layout(n, a, h, m, b):
  pad_frame(n, a, m, b, h, lim, padded, hu, ge, append_frame(n, a, m, b, 512, h, bc, lim, body, hu,
    Buffer.append_tree(n, a, 512, h, ac, hc, lim, head, hu)))
