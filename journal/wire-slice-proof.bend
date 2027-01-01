import Base
import ./cursor-proof.bend as C
import ./wire-model.bend as W
import ./wire-proof.bend as P
import ./wire-packed-proof.bend as PackedWire
import ../bytes/append-proof.bend as Packed
import ../bytes/copy-model.bend as Copy
import ../bytes/slice-proof.bend as Slice
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def start(+len: U32, +i: U32, +n: U32, h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) -> {Slice.slice_start(i, len) == i : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(n)
  C.min_left(i, len, N.le_trans(a, Nat.add(a, b), U32.to_nat(len), N.le_add_right(a, b), h))

def count(+len: U32, +i: U32, +n: U32, +h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) -> {Slice.slice_count(i, n, len) == n : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(n)
  +l = U32.to_nat(len)
  +hi = N.le_trans(a, Nat.add(a, b), l, N.le_add_right(a, b), h)
  %Equal.sym(U32, Slice.slice_start(i, len), i, start(len, i, n, h)) : {U32.min(n, U32.sub(len, _)) == n : U32}
  C.min_left(n, U32.sub(len, i), (
    %Equal.sym(Nat, U32.to_nat(U32.sub(len, i)), Nat.sub(l, a), L.u32_sub_nat(len, i, hi)) : N.le(b, _)
    Copy.le_sub_of_add_le(a, b, l, h)))

def tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +ei: {Slice.slice_start(i, len) == i : U32}, en: {Slice.slice_count(i, n, len) == n : U32}) ->
    {Slice.slice_tree(i, n, len, t) == C.cut_tree(t, i, n) : Tree.Tree<U32>}:
  %Equal.sym(U32, Slice.slice_count(i, n, len), n, en) : {Packed.copy(_, t, Packed.alloc(_), Slice.slice_start(i, len), 0) == C.cut_tree(t, i, n) : Tree.Tree<U32>}
  %Equal.sym(U32, Slice.slice_start(i, len), i, ei) : {Packed.copy(n, t, Packed.alloc(n), _, 0) == C.cut_tree(t, i, n) : Tree.Tree<U32>}
  {==}

def canonical(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), +h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) ->
    PackedWire.Canon(n, C.cut_tree(t, i, n)):
  +en = count(len, i, n, h)
  %en : PackedWire.Canon(_, C.cut_tree(t, i, n))
  %tree(len, t, i, n, start(len, i, n, h), en) : PackedWire.Canon(Slice.slice_count(i, n, len), _)
  Slice.slice_canonical.tree(len, t, i, n, hc, limit, hn, hu)

def pack_text(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), +h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) ->
    {Packed.to_string(n, C.cut_tree(t, i, n)) == String.take(String.drop(Packed.to_string(len, t), U32.to_nat(i)), U32.to_nat(n)) : String}:
  +en = count(len, i, n, h)
  +m = Slice.slice_count(i, n, len)
  +p = Slice.slice_tree(i, n, len, t)
  +s = Packed.to_string(len, t)
  +window = String.take(String.drop(s, U32.to_nat(i)), U32.to_nat(n))
  %en : {Packed.to_string(_, C.cut_tree(t, i, n)) == window : String}
  %tree(len, t, i, n, start(len, i, n, h), en) : {Packed.to_string(m, _) == window : String}
  %Packed.to_bridge(m, p) : {_ == window : String}
  %Packed.to_bridge(len, t) : {Local.to_string(Local.Bytes{m, Tree.reify(U32, p)}) == String.take(String.drop(_, U32.to_nat(i)), U32.to_nat(n)) : String}
  Slice.slice_str.tree(len, t, i, n, hc, limit, hn, hu)

def codes_window(+s: String, +i: Nat, +k: Nat) ->
    {P.codes(String.take(String.drop(s, i), k)) == W.take(W.drop(P.codes(s), i), k) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, P.codes(String.take(String.drop(s, i), k)), W.take(P.codes(String.drop(s, i)), k), P.codes_take(k, String.drop(s, i))) : {_ == W.take(W.drop(P.codes(s), i), k) : List<&2, U32>}
  %P.codes_drop(i, s) : {W.take(P.codes(String.drop(s, i)), k) == W.take(_, k) : List<&2, U32>}
  {==}

def payload(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) ->
    {PackedWire.data(n, C.cut_tree(t, i, n)) == W.take(W.drop(PackedWire.data(len, t), U32.to_nat(i)), U32.to_nat(n)) : List<&2, U32>}:
  +s = Packed.to_string(len, t)
  +win = String.take(String.drop(s, U32.to_nat(i)), U32.to_nat(n))
  %Equal.sym(String, Packed.to_string(n, C.cut_tree(t, i, n)), win, pack_text(len, t, i, n, hc, limit, hn, hu, h)) : {P.codes(_) == W.take(W.drop(P.codes(s), U32.to_nat(i)), U32.to_nat(n)) : List<&2, U32>}
  codes_window(s, U32.to_nat(i), U32.to_nat(n))
