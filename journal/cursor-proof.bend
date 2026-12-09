import Base
import ./pure.bend as J
import ../bytes/append-proof.bend as Packed
import ../bytes/copy-model.bend as Copy
import ../bytes/b64rt-proof.bend as RT
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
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

def slice_at(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32) ->
    {(Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == Bytes.slice.at(len, Tree.reify(U32, t), i, n) : Bytes.Bytes & Bytes.Bytes}:
  %Hub.alloc.model(n) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == Bytes.slice.fin(len, n, Bytes.copy(n, Tree.reify(U32, t), _, i, 0)) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, Tree.reify(U32, t), Tree.reify(U32, Packed.alloc(n)), i, 0), (Tree.reify(U32, t), Tree.reify(U32, cut_tree(t, i, n))), Hub.copy_bridge(n, t, Packed.alloc(n), i, 0)) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == Bytes.slice.fin(len, n, _) : Bytes.Bytes & Bytes.Bytes}
  {==}

def cut(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +hs: U32, +n: U32,
    es: {U32.min(U32.add(pos, hs), len) == U32.add(pos, hs) : U32}, en: {U32.min(n, U32.sub(len, U32.add(pos, hs))) == n : U32}) ->
    {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, U32.add(pos, hs), n))}) == J.cur.cut(cur(len, t, pos), hs, n) : J.Cur & Bytes.Bytes}:
  +i = U32.add(pos, hs)
  %Equal.sym(U32, U32.min(i, len), i, es) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, Bytes.slice.at(len, Tree.reify(U32, t), _, U32.min(n, U32.sub(len, _)))) : J.Cur & Bytes.Bytes}
  %Equal.sym(U32, U32.min(n, U32.sub(len, i)), n, en) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, Bytes.slice.at(len, Tree.reify(U32, t), i, _)) : J.Cur & Bytes.Bytes}
  %slice_at(len, t, i, n) : {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, i, n))}) == J.cur.cut.fin(pos, _) : J.Cur & Bytes.Bytes}
  {==}

def within(+len: U32, +pos: U32, +at: U32, +n: U32, hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    hw: N.le(Nat.add(U32.to_nat(at), U32.to_nat(n)), Nat.sub(U32.to_nat(len), U32.to_nat(pos)))) ->
    N.le(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(at)), U32.to_nat(n)), U32.to_nat(len)):
  +l = U32.to_nat(len)
  +p = U32.to_nat(pos)
  +a = U32.to_nat(at)
  +k = U32.to_nat(n)
  %N.add_assoc_sym(p, a, k) : N.le(_, l)
  %N.add_sub_of_le(p, l, hp) : N.le(Nat.add(p, Nat.add(a, k)), _)
  N.add_le_add_left(Nat.add(a, k), Nat.sub(l, p), p, hw)

def before_limit(+limit: U32, +x: Nat, h: N.le(x, U32.to_nat(limit))) -> N.lt(x, L.pow2(32n)):
  N.lt_of_le_of_lt(x, U32.to_nat(limit), L.pow2(32n), h, L.u32_to_nat_lt(limit))

def add_at(+len: U32, +pos: U32, +at: U32, +n: U32,
    whole: N.le(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(at)), U32.to_nat(n)), U32.to_nat(len))) ->
    {U32.to_nat(U32.add(pos, at)) == Nat.add(U32.to_nat(pos), U32.to_nat(at)) : Nat}:
  +p = Nat.add(U32.to_nat(pos), U32.to_nat(at))
  +k = U32.to_nat(n)
  +l = U32.to_nat(len)
  L.u32_add_nat(pos, at, before_limit(len, p, N.le_trans(p, Nat.add(p, k), l, N.le_add_right(p, k), whole)))

def fits_absolute(+len: U32, +pos: U32, +at: U32, +n: U32,
    +whole: N.le(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(at)), U32.to_nat(n)), U32.to_nat(len))) ->
    {Bytes.fits(len, U32.add(pos, at), n) == True{} : Bool}:
  %Equal.sym(Bool, Bytes.fits(len, U32.add(pos, at), n), Nat.is_le(Nat.add(U32.to_nat(U32.add(pos, at)), U32.to_nat(n)), U32.to_nat(len)), L.u32_fits_nat(len, U32.add(pos, at), n)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.add(pos, at)), Nat.add(U32.to_nat(pos), U32.to_nat(at)), add_at(len, pos, at, n, whole)) : N.le(Nat.add(_, U32.to_nat(n)), U32.to_nat(len))
  whole

def skip_absolute(+len: U32, +pos: U32, +at: U32, +n: U32,
    +whole: N.le(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(at)), U32.to_nat(n)), U32.to_nat(len))) ->
    {U32.to_nat(U32.add(U32.add(pos, at), n)) == Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(at)), U32.to_nat(n)) : Nat}:
  +j = U32.add(pos, at)
  +p = Nat.add(U32.to_nat(pos), U32.to_nat(at))
  +k = U32.to_nat(n)
  +eq = add_at(len, pos, at, n, whole)
  %eq : {U32.to_nat(U32.add(j, n)) == Nat.add(_, k) : Nat}
  L.u32_add_nat(j, n, (
    %Equal.sym(Nat, U32.to_nat(j), p, eq) : N.lt(Nat.add(_, k), L.pow2(32n))
    before_limit(len, Nat.add(p, k), whole)))

def min_case(c: Bool, +a: U32, +b: U32, ec: {U32.is_lt(a, b) == c : Bool}, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {Bool.pick(U32, c, a, b) == a : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      +an = U32.to_nat(a)
      +bn = U32.to_nat(b)
      +no : {Nat.is_lt(an, bn) == False{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(an, bn), U32.is_lt(a, b), Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(an, bn), L.u32_is_lt_nat(a, b))) : {_ == False{} : Bool}; ec)
      L.u32_to_nat_inj(b, a, N.le_antisymm(bn, an, N.le_of_not_lt(an, bn, no), h))

def min_left(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      min_case(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==}, h)

def cut_exact(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +hs: U32, +n: U32,
    +whole: N.le(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(hs)), U32.to_nat(n)), U32.to_nat(len))) ->
    {(cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, cut_tree(t, U32.add(pos, hs), n))}) == J.cur.cut(cur(len, t, pos), hs, n) : J.Cur & Bytes.Bytes}:
  +i = U32.add(pos, hs)
  +p = Nat.add(U32.to_nat(pos), U32.to_nat(hs))
  +l = U32.to_nat(len)
  +k = U32.to_nat(n)
  +ei = add_at(len, pos, hs, n, whole)
  +bound : N.le(Nat.add(U32.to_nat(i), k), l) =
    (%Equal.sym(Nat, U32.to_nat(i), p, ei) : N.le(Nat.add(_, k), l); whole)
  +hi = N.le_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), k), l, N.le_add_right(U32.to_nat(i), k), bound)
  +hn : N.le(k, U32.to_nat(U32.sub(len, i))) =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(len, i)), Nat.sub(l, U32.to_nat(i)), L.u32_sub_nat(len, i, hi)) : N.le(k, _)
     Copy.le_sub_of_add_le(U32.to_nat(i), k, l, bound))
  cut(len, t, pos, hs, n, min_left(i, len, hi), min_left(n, U32.sub(len, i), hn))
