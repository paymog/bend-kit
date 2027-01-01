import Base
import ./archive-copy-proof.bend as A
import ./archive-frame-prefix-proof.bend as Pre
import ./archive-grow-proof.bend as G
import ./frame-retained-proof.bend as Retain
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def byte_bounds(+o: Nat, +p: Nat, +d: Nat, +padded: Nat, +n: Nat, +m: Nat,
    +head: {p == Nat.add(o, 512n) : Nat}, +end: {n == Nat.add(p, padded) : Nat},
    +data: N.le(Nat.add(p, d), n), +fit: N.le(n, m)) -> N.le(Nat.add(o, 512n), m) & N.le(Nat.add(p, d), m) & N.le(Nat.add(p, padded), m):
  (N.le_trans(Nat.add(o, 512n), n, m,
     (%head : N.le(_, n); %Equal.sym(Nat, n, Nat.add(p, padded), end) : N.le(p, _); N.le_add_right(p, padded)), fit),
   N.le_trans(Nat.add(p, d), n, m, data, fit),
   (%end : N.le(_, m); fit))

def retained(+o: U32, +p: U32, +sz: U32, +n: U32, +dst: U32, +t: Tree.Tree<U32>, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: Tree.Tree<U32>, +max: Nat,
    +ca: {G.Canon(n, a) == True{} : Bool}, +ct: {G.Canon(dst, t) == True{} : Bool},
    +room_a: N.lt(Nat.add(U32.to_nat(n), 3n), max), +room_t: N.lt(Nat.add(U32.to_nat(dst), 3n), max), +hu: N.le(max, L.pow2(32n)),
    +head: N.le(Nat.add(U32.to_nat(o), 512n), U32.to_nat(n)), +data: N.le(Nat.add(U32.to_nat(p), U32.to_nat(sz)), U32.to_nat(n)),
    own_head: {W.window(U32.to_nat(o), 512n, A.content(n, a)) == A.content(512, h) : String},
    own_data: {W.window(U32.to_nat(p), U32.to_nat(sz), A.content(n, a)) == A.content(sz, d) : String},
    pre: Pre.Prefix(A.content(n, a), A.content(dst, t))) -> N.le(U32.to_nat(n), U32.to_nat(dst)) &
    {W.window(U32.to_nat(o), 512n, A.content(dst, t)) == A.content(512, h) : String} &
    {W.window(U32.to_nat(p), U32.to_nat(sz), A.content(dst, t)) == A.content(sz, d) : String}:
  (+rest, +same, _) = pre
  +src = A.content(n, a)
  +dst_text = A.content(dst, t)
  +have = G.content_len(n, a, ca, max, room_a, hu)
  (Retain.extends(src, dst_text, U32.to_nat(n), U32.to_nat(dst), have, G.content_len(dst, t, ct, max, room_t, hu), (rest, same, Unit{})),
   Retain.keep(src, dst_text, A.content(512, h), U32.to_nat(o), 512n, U32.to_nat(n), have, head, own_head, (rest, same, Unit{})),
   Retain.keep(src, dst_text, A.content(sz, d), U32.to_nat(p), U32.to_nat(sz), U32.to_nat(n), have, data, own_data, (rest, same, Unit{})))
