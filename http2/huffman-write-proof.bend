import Base
import ./huffman.bend as Huff
import ./huffman-prefix-proof.bend as Prefix
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/ops-proof.bend as Ops
import ../bytes/hub-proof.bend as Hub
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def source(+n: U32, +t: Tree.Tree<U32>) -> Local.Bytes:
  Local.Bytes{n, Tree.reify(U32, t)}

def after_poke(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, ok: {U32.is_lt(i, n) == True{} : Bool}) ->
    {Local.set(source(n, t), i, v) == source(n, Packed.poke(t, i, v)) : Local.Bytes}:
  %Equal.sym(Bool, U32.is_lt(i, n), True{}, ok) : {Local.set.if(_, n, Tree.reify(U32, t), i, v) == source(n, Packed.poke(t, i, v)) : Local.Bytes}
  Ops.set_bridge(True{}, n, t, i, v)

def same_text(+n: U32, +t: Tree.Tree<U32>) -> {Wire.text(n, t) == Local.to_string(source(n, t)) : String}:
  Equal.trans(String, Wire.text(n, t), Packed.to_string(n, t), Local.to_string(source(n, t)),
    Hub.to_string.tree(n, t), Equal.sym(String, Local.to_string(source(n, t)), Packed.to_string(n, t), Packed.to_bridge(n, t)))

def transfer_text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32,
    updated: {Local.to_string(source(n, Packed.poke(t, i, v))) == Ops.upd_s(Local.to_string(source(n, t)), U32.to_nat(i), Chr{Local.b8(v)}) : String}) ->
    {Wire.text(n, Packed.poke(t, i, v)) == Ops.upd_s(Wire.text(n, t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  %Equal.sym(String, Wire.text(n, Packed.poke(t, i, v)), Local.to_string(source(n, Packed.poke(t, i, v))), same_text(n, Packed.poke(t, i, v))) :
    {_ == Ops.upd_s(Wire.text(n, t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}
  %Equal.sym(String, Wire.text(n, t), Local.to_string(source(n, t)), same_text(n, t)) :
    {Local.to_string(source(n, Packed.poke(t, i, v))) == Ops.upd_s(_, U32.to_nat(i), Chr{Bytes.b8(v)}) : String}
  updated

def local_text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32,
    full: {Local.set(source(n, t), i, v) == source(n, Packed.poke(t, i, v)) : Local.Bytes},
    updated: {Local.to_string(Local.set(source(n, t), i, v)) == Ops.upd_s(Local.to_string(source(n, t)), U32.to_nat(i), Chr{Local.b8(v)}) : String}) ->
    {Local.to_string(source(n, Packed.poke(t, i, v))) == Ops.upd_s(Local.to_string(source(n, t)), U32.to_nat(i), Chr{Local.b8(v)}) : String}:
  %full : {Local.to_string(_) == Ops.upd_s(Local.to_string(source(n, t)), U32.to_nat(i), Chr{Local.b8(v)}) : String}
  updated

def text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +lim: Nat, safe: Wire.Bounded(n, lim),
    fits: MNat.le(lim, Lemmas.pow2(32n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(n)), can: Wire.Canon(n, t)) ->
    {Wire.text(n, Packed.poke(t, i, v)) == Ops.upd_s(Wire.text(n, t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  transfer_text(n, t, i, v, local_text(n, t, i, v, after_poke(n, t, i, v, Head.byte_fits(n, i, inside)),
    Ops.set_model.tree(n, t, i, v, can, lim, safe, fits)))

def canon(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +lim: Nat, safe: Wire.Bounded(n, lim),
    fits: MNat.le(lim, Lemmas.pow2(32n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(n)), can: Wire.Canon(n, t)) -> Wire.Canon(n, Packed.poke(t, i, v)):
  +eq = Head.byte_fits(n, i, inside)
  %after_poke(n, t, i, v, eq) : {Local.canonical(_) == True{} : Bool}
  Ops.canonical_set.tree(n, t, i, v, can, lim, safe, fits)

def increment(+n: U32, +i: U32, inside: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  +j = U32.to_nat(i)
  +len = U32.to_nat(n)
  Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+j, len, Lemmas.pow2(32n), MNat.succ_le_of_lt(j, len, inside), Lemmas.u32_to_nat_lt(n)))

def prefix(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, in_range: MNat.lt(U32.to_nat(i), String.length(Wire.text(n, t))),
    i_next: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat},
    updated: {Wire.text(n, Packed.poke(t, i, v)) == Ops.upd_s(Wire.text(n, t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}) ->
    {Model.take_s(U32.to_nat(U32.add(i, 1)), Wire.text(n, Packed.poke(t, i, v))) ==
      Model.take_s(U32.to_nat(i), Wire.text(n, t)) ++ SCon{Chr{Bytes.b8(v)}, SNil{}} : String}:
  +j = U32.to_nat(i)
  +s = Wire.text(n, t)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+j, i_next) :
    {Model.take_s(_, Wire.text(n, Packed.poke(t, i, v))) == Model.take_s(j, s) ++ SCon{Chr{Bytes.b8(v)}, SNil{}} : String}
  %Equal.sym(String, Wire.text(n, Packed.poke(t, i, v)), Ops.upd_s(s, j, Chr{Bytes.b8(v)}), updated) :
    {Model.take_s(1n+j, _) == Model.take_s(j, s) ++ SCon{Chr{Bytes.b8(v)}, SNil{}} : String}
  Prefix.extend(s, j, Chr{Bytes.b8(v)}, in_range)

def store(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +bits: U32,
    set: {Bytes.set(Head.buf(n, t), i, v) == Head.buf(n, Packed.poke(t, i, v)) : Bytes.Bytes}) ->
    {Huff.emit.full(True{}, Head.buf(n, t), i, v, bits) == Huff.Builder{Head.buf(n, Packed.poke(t, i, v)), U32.add(i, 1), 0, 0} : Huff.Builder}:
  Equal.cong(Bytes.Bytes, Huff.Builder, b => Huff.Builder{b, U32.add(i, 1), 0, 0}, Bytes.set(Head.buf(n, t), i, v), Head.buf(n, Packed.poke(t, i, v)), set)
