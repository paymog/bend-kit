import Base
import ./archive-copy-proof.bend as A
import ./archive-window-bridge-proof.bend as Bridge
import ./archive-grow-proof.bend as G
import ./header-emitted-proof.bend as E
import ./header-proof.bend as H
import ./header-roundtrip-proof.bend as Read
import ./header-window-bounds-proof.bend as Bound
import ./header-window-native-proof.bend as Rel
import ./pax-record-layout-proof.bend as Canon
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as M
import ../bytes/reverse-proof.bend as R
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pairs(+d: Nat, +t: Tree.Tree<U32>, a: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    b: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)), c: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)):
  match a b:
    case Tuple{x, y} Tuple{u, v}: (x, y, u, v, c)

def six(+d: Nat, +t: Tree.Tree<U32>, sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)):
  (a, b, c) = sh
  pairs(d, t, Shape.shape_copy(d, Packed.as_bits(t), a), Shape.shape_copy(d, Packed.as_bits(t), b), Shape.shape_copy(d, Packed.as_bits(t), c))

def byte_cap(+d: Nat, hd: N.lt(d, 31n)) -> N.le(Nat.mul(L.pow2(d), 4n), L.pow2(32n)):
  %Packed.pow2_four(30n) : N.le(Nat.mul(L.pow2(d), 4n), _)
  N.mul_le_mul_right(L.pow2(d), L.pow2(30n), 4n, Packed.pow2_le(d, 30n, N.le_of_lt_succ(d, 30n, hd)))

def word_cap(+d: Nat, hd: N.lt(d, 31n)) -> N.le(L.pow2(d), L.pow2(32n)):
  Packed.pow2_le(d, 32n, N.le_of_lt(d, 32n, N.lt_trans(d, 31n, 32n, hd, {==})))

def whole(+n: U32, +a: Tree.Tree<U32>, +lim: Nat, +live: {G.Canon(n, a) == True{} : Bool},
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n))) ->
    {W.window(0n, U32.to_nat(n), A.content(n, a)) == A.content(n, a) : String}:
  +s = A.content(n, a)
  %G.content_len(n, a, live, lim, room, hu) : {W.window(0n, _, s) == s : String}
  %Packed.append_nil(s) : {W.window(0n, String.length(s), _) == s : String}
  M.take_append_len(s, SNil{})

def raw_view(+m: Nat, +n: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +lim: Nat,
    +eh: {m == 512n : Nat}, +ha: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +hb: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +ca: {G.Canon(512, a) == True{} : Bool}, +cb: {G.Canon(n, b) == True{} : Bool},
    +bounds: N.le(Nat.add(U32.to_nat(p), m), U32.to_nat(n)),
    wire: {W.window(U32.to_nat(p), m, A.content(n, b)) == A.content(512, a) : String}) -> Rel.ByteView(m, a, b, p):
  +head : {W.window(0n, m, A.content(512, a)) == A.content(512, a) : String} =
    (%Equal.sym(Nat, m, 512n, eh) : {W.window(0n, _, A.content(512, a)) == A.content(512, a) : String}; whole(512, a, lim, ca, ha, hu))
  Bridge.bridge(a, 512, b, n, 0n, U32.to_nat(p), m,
    Equal.trans(String, W.window(0n, m, A.content(512, a)), A.content(512, a), W.window(U32.to_nat(p), m, A.content(n, b)), head,
      Equal.sym(String, W.window(U32.to_nat(p), m, A.content(n, b)), A.content(512, a), wire)),
    Bridge.from_content(a, 512, 0n, m, lim, Canon.shape(512, a, ca), ha, hu, (%Equal.sym(Nat, m, 512n, eh) : N.le(Nat.add(0n, _), 512n); {==})),
    Bridge.from_content(b, n, U32.to_nat(p), m, lim, Canon.shape(n, b, cb), hb, hu, bounds))

def evidence(+f: Nat, +m: Nat, +n: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +ck: U32, +sz: U32, +kind: U32, +lim: Nat,
    +ef: {f == 128n : Nat}, +em: {m == Nat.mul(f, 4n) : Nat}, +eh: {m == 512n : Nat},
    +ha: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +hb: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +ca: {G.Canon(512, a) == True{} : Bool}, +cb: {G.Canon(n, b) == True{} : Bool},
    +fa: N.le(Nat.add(m, 0n), Nat.mul(L.pow2(7n), 4n)), +e_align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat},
    +wa: N.le(Nat.add(f, 0n), L.pow2(7n)), +bounds: N.le(Nat.add(U32.to_nat(p), m), U32.to_nat(n)),
    +l37: N.lt(U32.to_nat(37), f), +l38: N.lt(U32.to_nat(38), f), +l124: N.lt(U32.to_nat(124), m), +l148: N.lt(U32.to_nat(148), m), +l156: N.lt(U32.to_nat(156), m),
    +s124: N.le(Nat.add(U32.to_nat(124), 12n), m), +s148: N.le(Nat.add(U32.to_nat(148), 8n), m),
    wire: {W.window(U32.to_nat(p), m, A.content(n, b)) == A.content(512, a) : String}, ev: E.Evidence(f, a, ck, sz, kind)) ->
    Read.HeaderRead(n, b, H.sum(f, a, 0, 0), sz, kind, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, b)}, p)):
  +db = Local.depth(Local.words(n))
  +cap = L.pow2(db)
  +hd = R.depth_of(n, lim, hb, hu)
  +fb = Bound.byte_room(p, n, cap, m, bounds, R.cap_of(n, lim, hb, hu))
  +view = raw_view(m, n, a, b, p, lim, eh, ha, hb, hu, ca, cb, bounds, wire)
  Rel.from_views(f, m, n, a, b, p, ck, sz, kind, 7n, db, ef, {==}, hd, byte_cap(7n, {==}), byte_cap(db, hd), word_cap(7n, {==}), word_cap(db, hd),
    wa, Bound.words_room(p, f, m, cap, em, e_align, fb), fa, fb, l37, l38, l124, l148, l156, s124, s148,
    six(7n, a, E.more_shapes(7n, a, Shape.shape_copy(7n, Packed.as_bits(a), Canon.shape(512, a, ca)))),
    six(db, b, E.more_shapes(db, b, Shape.shape_copy(db, Packed.as_bits(b), Canon.shape(n, b, cb)))),
    Rel.word_view(m, f, a, b, p, em, e_align, view), view, ev)