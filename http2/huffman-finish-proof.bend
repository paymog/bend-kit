import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-decode-proof.bend as Decode
import ./huffman-observe-proof.bend as Obs
import ./huffman-prefix-proof.bend as Prefix
import ./huffman-align-proof.bend as Align
import ./huffman-pad-proof.bend as Pad
import ./huffman-fold-proof.bend as Fold
import ./huffman-write-proof.bend as Write
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ./frame-encode-flags.bend as Set
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

# The remaining output bytes measured from the builder's write cursor.
def Room(+left: Nat, +n: U32, +i: U32) -> Data:
  {Nat.add(left, U32.to_nat(i)) == U32.to_nat(n) : Nat}

def buffer(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +used: U32) -> Huff.Builder:
  Huff.Builder{Head.buf(n, t), i, v, used}

def take_all(+n: U32, +t: Tree.Tree<U32>, +i: U32, at_end: Room(0n, n, i), len: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}) ->
    {Model.take_s(U32.to_nat(i), Wire.text(n, t)) == Wire.text(n, t) : String}:
  +s = Wire.text(n, t)
  %Equal.sym(Nat, U32.to_nat(i), U32.to_nat(n), at_end) : {Model.take_s(_, s) == s : String}
  %len : {Model.take_s(_, s) == s : String}
  Prefix.take_full(s)

def closed_prefix(+n: U32, +t: Tree.Tree<U32>, +i: U32, all: {Model.take_s(U32.to_nat(i), Wire.text(n, t)) == Wire.text(n, t) : String}) ->
    {Obs.observed(n, t, i, 0n, 0, Nil{}) == Decode.unpack(Wire.text(n, t)) : List<&2, U32>}:
  %Equal.sym(String, Model.take_s(U32.to_nat(i), Wire.text(n, t)), Wire.text(n, t), all) :
    {List.append(&2, U32, Decode.unpack(_), Nil{}) == Decode.unpack(Wire.text(n, t)) : List<&2, U32>}
  MList.append_nil(&2, U32, Decode.unpack(Wire.text(n, t)))

def full_room(+r: Nat, +n: U32, +i: U32, room: Room(1n+r, n, i)) -> MNat.lt(U32.to_nat(i), U32.to_nat(n)):
  +j = U32.to_nat(i)
  %room : MNat.lt(j, _)
  MNat.lt_of_lt_of_le(j, 1n+j, 1n+Nat.add(r, j), MNat.lt_succ_self(j), MNat.succ_le_succ(j, Nat.add(r, j), Packed.le_add_left(j, r)))

def next_room(+r: Nat, +n: U32, +i: U32, room: Room(1n+r, n, i), inc: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
    Room(r, n, U32.add(i, 1)):
  +j = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+j, inc) : {Nat.add(r, _) == U32.to_nat(n) : Nat}
  %Equal.sym(Nat, Nat.add(r, 1n+j), 1n+Nat.add(r, j), MNat.add_succ(r, j)) : {_ == U32.to_nat(n) : Nat}
  room

def pad_nat(+used: Nat, +p: Nat, +w: U32, +e: {U32.to_nat(w) == used : Nat}, +sum: {Nat.add(used, p) == 8n : Nat}) ->
    {U32.to_nat(U32.sub(8, w)) == p : Nat}:
  +le : MNat.le(U32.to_nat(w), 8n) = (
    %Equal.sym(Nat, U32.to_nat(w), used, e) : MNat.le(_, 8n)
    %sum : MNat.le(used, _)
    MNat.le_add_right(used, p))
  %Equal.sym(Nat, U32.to_nat(U32.sub(8, w)), Nat.sub(8n, U32.to_nat(w)), Lemmas.u32_sub_nat(8, w, le)) : {_ == p : Nat}
  %Equal.sym(Nat, U32.to_nat(w), used, e) : {Nat.sub(8n, _) == p : Nat}
  %sum : {Nat.sub(_, used) == p : Nat}
  %Equal.sym(Nat, Nat.add(used, p), Nat.add(p, used), MNat.add_comm(used, p)) : {Nat.sub(_, used) == p : Nat}
  MNat.add_sub_cancel(p, used)

def padded_bits(+used: Nat, +p: Nat, +v: U32, sum: {Nat.add(used, p) == 8n : Nat}) ->
    {Stream.emit(8n, Pad.padded(p, v), Nil{}) == Stream.emit(used, v, Pad.ones(p, Nil{})) : List<&2, U32>}:
  +e = Equal.trans(Nat, Nat.add(p, used), Nat.add(used, p), 8n, MNat.add_comm(p, used), sum)
  %e : {Stream.emit(_, Pad.padded(p, v), Nil{}) == Stream.emit(used, v, Pad.ones(p, Nil{})) : List<&2, U32>}
  Pad.emit(p, used, v, Nil{}, (%Equal.sym(Nat, Nat.add(p, used), 8n, e) : MNat.le(_, 8n); {==}))

def finish_word(+v: U32, +w: U32, +p: Nat, pad: {U32.to_nat(U32.sub(8, w)) == p : Nat}) ->
    {U32.or(U32.shln(v, U32.to_nat(U32.sub(8, w))), U32.sub(U32.shln(1, U32.to_nat(U32.sub(8, w))), 1)) == Pad.padded(p, v) : U32}:
  %Equal.sym(U32, U32.or(U32.shln(v, U32.to_nat(U32.sub(8, w))), U32.sub(U32.shln(1, U32.to_nat(U32.sub(8, w))), 1)),
      Pad.padded(U32.to_nat(U32.sub(8, w)), v), Fold.padding_word(v, U32.sub(8, w))) : {_ == Pad.padded(p, v) : U32}
  Equal.cong(Nat, U32, k => Pad.padded(k, v), U32.to_nat(U32.sub(8, w)), p, pad)

def store(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +p: Nat,
    more: {U32.is_ne(w, 0) == True{} : Bool}, pad: {U32.to_nat(U32.sub(8, w)) == p : Nat},
    write: {Bytes.set(Head.buf(n, t), i, Pad.padded(p, v)) == Head.buf(n, Packed.poke(t, i, Pad.padded(p, v))) : Bytes.Bytes}) ->
    {Huff.encode.finish(buffer(n, t, i, v, w)) == Head.buf(n, Packed.poke(t, i, Pad.padded(p, v))) : Bytes.Bytes}:
  %Equal.sym(Bool, U32.is_ne(w, 0), True{}, more) : {Huff.encode.last(_, Head.buf(n, t), i, v, w) == Head.buf(n, Packed.poke(t, i, Pad.padded(p, v))) : Bytes.Bytes}
  +val = U32.or(U32.shln(v, U32.to_nat(U32.sub(8, w))), U32.sub(U32.shln(1, U32.to_nat(U32.sub(8, w))), 1))
  %Equal.sym(U32, val, Pad.padded(p, v), finish_word(v, w, p, pad)) :
    {Bytes.set(Head.buf(n, t), i, _) == Head.buf(n, Packed.poke(t, i, Pad.padded(p, v))) : Bytes.Bytes}
  write

def nonempty(+w: U32, +used: Nat, h: {U32.to_nat(w) == 1n+used : Nat}) -> {U32.is_ne(w, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(w, 0), Nat.is_eq(U32.to_nat(w), 0n), Lemmas.u32_is_eq_nat(w, 0)) : {Bool.not(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(w), 1n+used, h) : {Bool.not(Nat.is_eq(_, 0n)) == True{} : Bool}
  {==}

def in_text(+n: U32, +t: Tree.Tree<U32>, +i: U32, inside: MNat.lt(U32.to_nat(i), U32.to_nat(n)), len: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}) ->
    MNat.lt(U32.to_nat(i), String.length(Wire.text(n, t))):
  %Equal.sym(Nat, String.length(Wire.text(n, t)), U32.to_nat(n), len) : MNat.lt(U32.to_nat(i), _)
  inside

def padded_result(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +used: Nat, +p: Nat, +next: Tree.Tree<U32>,
    fresh: {Obs.observed(n, next, U32.add(i, 1), 0n, 0, Nil{}) == Decode.unpack(Wire.text(n, next)) : List<&2, U32>},
    prefix: {Model.take_s(U32.to_nat(U32.add(i, 1)), Wire.text(n, next)) ==
      Model.take_s(U32.to_nat(i), Wire.text(n, t)) ++ SCon{Chr{Bytes.b8(Pad.padded(p, v))}, SNil{}} : String},
    emitted: {Stream.emit(8n, Pad.padded(p, v), Nil{}) == Stream.emit(used, v, Pad.ones(p, Nil{})) : List<&2, U32>}) ->
    {Decode.unpack(Wire.text(n, next)) == Obs.observed(n, t, i, used, v, Pad.ones(p, Nil{})) : List<&2, U32>}:
  +old = Obs.observed(n, t, i, used, v, Pad.ones(p, Nil{}))
  +new = Obs.observed(n, next, U32.add(i, 1), 0n, 0, Nil{})
  %fresh : {_ == old : List<&2, U32>}
  Equal.sym(List<&2, U32>, old, new, Obs.saved(Model.take_s(U32.to_nat(i), Wire.text(n, t)),
    Model.take_s(U32.to_nat(U32.add(i, 1)), Wire.text(n, next)), Pad.padded(p, v), Nil{},
    Stream.emit(used, v, Pad.ones(p, Nil{})), prefix, emitted))

def final_byte(+used: Nat, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +lim: Nat,
    +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +can: Wire.Canon(n, t), +room: Room(1n, n, i),
    +eq: {U32.to_nat(w) == 1n+used : Nat}, +sum: {Nat.add(1n+used, p) == 8n : Nat}) ->
    Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, 1n+used, v, Pad.ones(p, Nil{}))):
  +inside = full_room(0n, n, i, room)
  +byte = Pad.padded(p, v)
  +next = Packed.poke(t, i, byte)
  +j = U32.add(i, 1)
  +inc = Write.increment(n, i, inside)
  +cn = Write.canon(n, t, i, byte, lim, safe, fits, inside, can)
  +old_len = Wire.length(n, t, lim, can, safe, fits)
  +new_len = Wire.length(n, next, lim, cn, safe, fits)
  +pref = Write.prefix(n, t, i, byte, in_text(n, t, i, inside, old_len), inc, Write.text(n, t, i, byte, lim, safe, fits, inside, can))
  +fresh = closed_prefix(n, next, j, take_all(n, next, j, next_room(0n, n, i, room, inc), new_len))
  (next, (store(n, t, i, v, w, p, nonempty(w, used, eq), pad_nat(1n+used, p, w, eq, sum), Set.set(n, t, i, byte, inside)),
    (cn, padded_result(n, t, i, v, 1n+used, p, next, fresh, pref, padded_bits(1n+used, p, v, sum)))))

def zero_byte(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, can: Wire.Canon(n, t),
    all: {Model.take_s(U32.to_nat(i), Wire.text(n, t)) == Wire.text(n, t) : String}, e: {U32.to_nat(w) == 0n : Nat}) ->
    Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, 0n, v, Nil{})):
  %Equal.sym(U32, w, 0, Lemmas.u32_to_nat_inj(w, 0, e)) :
    Obs.Written(Huff.encode.finish(buffer(n, t, i, v, _)), n, Obs.observed(n, t, i, 0n, v, Nil{}))
  (t, ({==}, (can, Equal.sym(List<&2, U32>, Obs.observed(n, t, i, 0n, v, Nil{}), Decode.unpack(Wire.text(n, t)), closed_prefix(n, t, i, all)))))

def positive_ne_zero(+x: Nat, e: {1n+x == 0n : Nat}) -> Empty:
  MNat.lt_zero(0n)((%e : MNat.lt(0n, _); {==}))

def too_many(+r: Nat, +used: Nat, +p: Nat, hu: MNat.lt(used, 8n), hp: MNat.lt(p, 8n), sum: {Nat.add(used, p) == 16n+Align.whole(r) : Nat}) -> Empty:
  +le14 = MNat.add_le_add(used, p, 7n, 7n, MNat.le_of_lt_succ(used, 7n, hu), MNat.le_of_lt_succ(p, 7n, hp))
  +bad : MNat.le(16n+Align.whole(r), 14n) = (%sum : MNat.le(_, 14n); le14)
  MNat.lt_irrefl(14n)(MNat.lt_of_lt_of_le(14n, 16n+Align.whole(r), 14n, {==}, bad))

def finish(left: Nat, used: Nat, p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +lim: Nat,
    +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +can: Wire.Canon(n, t), +room: Room(left, n, i),
    eq: {U32.to_nat(w) == used : Nat}, hu: MNat.lt(used, 8n), hp: MNat.lt(p, 8n), sum: {Nat.add(used, p) == Align.whole(left) : Nat}) ->
    Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, used, v, Pad.ones(p, Nil{}))):
  match left used p:
    case 0n 0n 0n:
      zero_byte(n, t, i, v, w, can, take_all(n, t, i, room, Wire.length(n, t, lim, can, safe, fits)), eq)
    case 0n 0n 1n+k:
      Empty.absurd(Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, 0n, v, Pad.ones(1n+k, Nil{}))),
        positive_ne_zero(k, sum))
    case 0n 1n+k j:
      Empty.absurd(Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, 1n+k, v, Pad.ones(j, Nil{}))),
        positive_ne_zero(Nat.add(k, j), sum))
    case 1n 0n j:
      Empty.absurd(Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, 0n, v, Pad.ones(j, Nil{}))),
        MNat.lt_irrefl(8n)((%sum : MNat.lt(_, 8n); hp)))
    case 1n 1n+k j:
      final_byte(k, j, n, t, i, v, w, lim, safe, fits, can, room, eq, sum)
    case 2n+r k j:
      Empty.absurd(Obs.Written(Huff.encode.finish(buffer(n, t, i, v, w)), n, Obs.observed(n, t, i, k, v, Pad.ones(j, Nil{}))),
        too_many(r, k, j, hu, hp, sum))
