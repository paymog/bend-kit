import Base
import ./archive-copy-proof.bend as A
import ./window-proof.bend as Win
import ../bytes/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as R
import ../bytes/copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Shape
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Canon(+n: U32, +t: Tree.Tree<U32>) -> Bool:
  Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)})

def shape(+n: U32, +t: Tree.Tree<U32>, +h: {Canon(n, t) == True{} : Bool}) -> Shape.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(t)):
  +d = Bytes.depth(Bytes.words(n))
  R.shape_of_canon(d, t, n, M.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), h))

def content_len(+n: U32, +t: Tree.Tree<U32>, +h: {Canon(n, t) == True{} : Bool}, +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: N.le(limit, L.pow2(32n))) -> {String.length(A.content(n, t)) == U32.to_nat(n) : Nat}:
  +d = Bytes.depth(Bytes.words(n))
  +b = M.bytes_of(t)
  +k = U32.to_nat(n)
  %Equal.sym(String, A.content(n, t), M.take_s(k, b), Ops.str_tree(n, t, shape(n, t, h), limit, hn, hu)) : {String.length(_) == k : Nat}
  M.length_take(k, b,
    (%Equal.sym(Nat, String.length(b), Nat.mul(L.pow2(d), 4n), M.len_bytes(d, t, shape(n, t, h))) : N.le(k, _); R.cap_of(n, limit, hn, hu)))

def suffix(+l: U32, +n: U32, +g: Tree.Tree<U32>) -> String:
  Win.window(U32.to_nat(l), Nat.sub(U32.to_nat(n), U32.to_nat(l)), M.bytes_of(g))

def grow_finish(+l: U32, +n: U32, +a: Tree.Tree<U32>, +g: Tree.Tree<U32>, +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: N.le(limit, L.pow2(32n)), ge: N.le(U32.to_nat(l), U32.to_nat(n)),
    sg: Shape.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(g)), st: Shape.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(g)),
    whole: {M.take_s(U32.to_nat(n), M.bytes_of(g)) == A.content(l, a) ++ suffix(l, n, g) : String},
    zeros: +Sigma<Lane.Zero(suffix(l, n, g)), _ => Lane.Zero(Lane.drop_s(Nat.sub(U32.to_nat(n), U32.to_nat(l)), Lane.drop_s(U32.to_nat(l), M.bytes_of(g))))>) ->
    {Canon(n, g) == True{} : Bool} & {A.content(n, g) == A.content(l, a) ++ suffix(l, n, g) : String} & Lane.Zero(suffix(l, n, g)):
  (head, rest) = zeros
  +ln = U32.to_nat(l)
  +nn = U32.to_nat(n)
  +r = Nat.sub(nn, ln)
  +all = M.bytes_of(g)
  z : Lane.Zero(Lane.drop_s(nn, all)) =
    (%N.add_sub_of_le(ln, nn, ge) : Lane.Zero(Lane.drop_s(_, all));
     %Equal.sym(String, Lane.drop_s(Nat.add(ln, r), all), Lane.drop_s(r, Lane.drop_s(ln, all)), Pad.drop_add(ln, r, all)) : Lane.Zero(_);
     rest)
  (R.canonical_tree(n, g, limit, hn, hu, sg, z),
   Equal.trans(String, A.content(n, g), M.take_s(nn, all), A.content(l, a) ++ suffix(l, n, g), Ops.str_tree(n, g, st, limit, hn, hu), whole), head)

def growth(+l: U32, +n: U32, +a: Tree.Tree<U32>, +g: Tree.Tree<U32>, +limit: Nat,
    +h: {Canon(l, a) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: N.le(limit, L.pow2(32n)), +ge: N.le(U32.to_nat(l), U32.to_nat(n)),
    facts: Buffer.GrowFacts(l, n, a, g)) ->
    {Canon(n, g) == True{} : Bool} & {A.content(n, g) == A.content(l, a) ++ suffix(l, n, g) : String} & Lane.Zero(suffix(l, n, g)):
  ((sg, st, _), (prefix, zero)) = facts
  +ln = U32.to_nat(l)
  +nn = U32.to_nat(n)
  +extra = Nat.sub(nn, ln)
  +all = M.bytes_of(g)
  +tail = Lane.drop_s(ln, all)
  +hl = N.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(nn, 3n), limit, N.add_le_add_right(ln, nn, 3n, ge), hn)
  +str = Ops.str_tree(l, a, shape(l, a, h), limit, hl, hu)
  +start : {M.take_s(ln, all) == A.content(l, a) : String} =
    Equal.trans(String, M.take_s(ln, all), M.take_s(ln, M.bytes_of(a)), A.content(l, a), prefix,
      Equal.sym(String, A.content(l, a), M.take_s(ln, M.bytes_of(a)), str))
  +whole : {M.take_s(nn, all) == A.content(l, a) ++ suffix(l, n, g) : String} =
    (%N.add_sub_of_le(ln, nn, ge) : {M.take_s(_, all) == A.content(l, a) ++ suffix(l, n, g) : String};
     %Equal.sym(String, M.take_s(Nat.add(ln, extra), all), M.take_s(ln, all) ++ M.take_s(extra, tail), Copy.take_add(ln, extra, all)) :
       {_ == A.content(l, a) ++ suffix(l, n, g) : String};
     %Equal.sym(String, M.take_s(ln, all), A.content(l, a), start) : {_ ++ suffix(l, n, g) == A.content(l, a) ++ suffix(l, n, g) : String}; {==})
  +rest = Lane.drop_s(extra, tail)
  +pad = suffix(l, n, g)
  grow_finish(l, n, a, g, limit, hn, hu, ge, sg, st, whole,
    M.zero_split(pad, rest, Ops.zero_rw(pad ++ rest, tail, M.take_drop(extra, tail), zero)))

def grow(+l: U32, +n: U32, +a: Tree.Tree<U32>, +lim: Nat,
    +h: {Canon(l, a) == True{} : Bool}, +need: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +hu: N.le(lim, L.pow2(32n)), +ge: N.le(U32.to_nat(l), U32.to_nat(n))) ->
    {Canon(n, Packed.grow(l, a, n)) == True{} : Bool} &
    {A.content(n, Packed.grow(l, a, n)) == A.content(l, a) ++ suffix(l, n, Packed.grow(l, a, n)) : String} &
    Lane.Zero(suffix(l, n, Packed.grow(l, a, n))):
  growth(l, n, a, Packed.grow(l, a, n), lim, h, need, hu, ge,
    Buffer.grow_facts(Bytes.room(l, n), l, a, n, h, lim, need, hu, ge, {==}))
