import Base
import ./pure.bend as J
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import ../llm/sse-packed-proof.bend as HubCopy
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cur(+len: U32, +t: Tree.Tree<U32>, pos: U32) -> J.Cur:
  J.Cur{Bytes.Bytes{len, Tree.reify(U32, t)}, pos}

def fits(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +at: U32, +n: U32, hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {(cur(len, t, pos), Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(n)), Nat.sub(U32.to_nat(len), U32.to_nat(pos)))) == J.cur.fits(cur(len, t, pos), at, n) : J.Cur & Bool}:
  +remain = U32.sub(len, pos)
  +model = Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(n)), U32.to_nat(remain))
  %Equal.sym(Bool, Bytes.fits(remain, at, n), model, L.u32_fits_nat(remain, at, n)) : {(cur(len, t, pos), Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(n)), Nat.sub(U32.to_nat(len), U32.to_nat(pos)))) == (cur(len, t, pos), _) : J.Cur & Bool}
  %L.u32_sub_nat(len, pos, hp) : {(cur(len, t, pos), Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(n)), _)) == (cur(len, t, pos), Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(n)), U32.to_nat(remain))) : J.Cur & Bool}
  {==}

def word(+t: Tree.Tree<U32>, +at: U32) -> U32:
  +j = U32.sub(U32.add(at, 4), 1)
  RT.ugo(4n, t, j, False{}, 0, Packed.peek(t, j))

def get4.yes(+len: U32, +t: Tree.Tree<U32>, +at: U32) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{word(t, at)}) == Bytes.uint.if(True{}, len, Tree.reify(U32, t), at, 4, False{}) : Bytes.Bytes & Maybe<&2, U32>}:
  +j = U32.sub(U32.add(at, 4), 1)
  +r = Packed.peek(t, j)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), r), Hub.peek(t, j)) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{word(t, at)}) == Bytes.get.some(len, Bytes.uint.go(4n, _, j, False{}, 0)) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(4n, (Tree.reify(U32, t), r), j, False{}, 0), (Tree.reify(U32, t), word(t, at)), Hub.ugo(4n, t, j, False{}, 0, r)) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{word(t, at)}) == Bytes.get.some(len, _) : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def get4(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +at: U32, e: {Bytes.fits(len, U32.add(pos, at), 4) == True{} : Bool}) ->
    {(cur(len, t, pos), word(t, U32.add(pos, at))) == J.cur.u32(cur(len, t, pos), at) : J.Cur & U32}:
  +i = U32.add(pos, at)
  %Equal.sym(Bool, Bytes.fits(len, i, 4), True{}, e) : {(cur(len, t, pos), word(t, i)) == J.cur.u32.fin(pos, Bytes.uint.if(_, len, Tree.reify(U32, t), i, 4, False{})) : J.Cur & U32}
  %get4.yes(len, t, i) : {(cur(len, t, pos), word(t, i)) == J.cur.u32.fin(pos, _) : J.Cur & U32}
  {==}

def cut_tree(+t: Tree.Tree<U32>, +i: U32, +n: U32) -> Tree.Tree<U32>:
  Packed.copy(n, t, Packed.alloc(n), i, 0)

def cut(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +hs: U32, +n: U32,
    es: {U32.min(U32.add(pos, hs), len) == U32.add(pos, hs) : U32}, en: {U32.min(n, U32.sub(len, U32.add(pos, hs))) == n : U32}) ->
    {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, U32.add(pos, hs), n))}) == J.cur.cut(cur(len, t, pos), hs, n) : J.Cur & Bytes.Bytes}:
  +i = U32.add(pos, hs)
  %Equal.sym(U32, U32.min(i, len), i, es) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, Bytes.slice.at(len, Tree.reify(U32, t), _, U32.min(n, U32.sub(len, _)))) : J.Cur & Bytes.Bytes}
  %Equal.sym(U32, U32.min(n, U32.sub(len, i)), n, en) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, Bytes.slice.at(len, Tree.reify(U32, t), i, _)) : J.Cur & Bytes.Bytes}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice.at(len, Tree.reify(U32, t), i, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}), HubCopy.slice_at_bridge(len, t, i, n)) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, _) : J.Cur & Bytes.Bytes}
  {==}
