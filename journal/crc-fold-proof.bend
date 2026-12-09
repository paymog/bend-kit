import Base
import ./crc-proof.bend as CRC
import ./crc-word-proof.bend as WordCRC
import ./pure.bend as J
import ./wire-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as Tree
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The same byte update as list.crc, without building an intermediate list.
def fold(s: String, h: U32) -> U32:
  match s:
    case SNil{}:
      h
    case SCon{Chr{+c}, t}:
      fold(t, Hash.crc.byte(h, c))

def fold_cat(+a: String, +b: String, +h: U32) -> {fold(a ++ b, h) == fold(b, fold(a, h)) : U32}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      fold_cat(t, b, Hash.crc.byte(h, c))

def fold_list(+s: String, +h: U32) -> {fold(s, h) == List.foldl(~&2, ~U32, ~U32, ~(x => c => Hash.crc.byte(x, c)), Wire.codes(s), h) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      fold_list(t, Hash.crc.byte(h, c))

def tail_lanes(n: Nat, +h: U32, +w: U32) -> {Hash.tail(~U32, ~Hash.crc.byte, n, w, h) == fold(Lane.lanes(n, w), h) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      tail_lanes(p, Hash.crc.byte(h, U32.and(w, 255)), U32.shrn(w, 8n))

def word_lanes(+h: U32, +w: U32) -> {Hash.crc.word(h, w) == fold(Lane.lanes(4n, w), h) : U32}:
  %Equal.sym(U32, Hash.crc.word(h, w), WordCRC.tail(h, w), WordCRC.word_tail(h, w)) : {_ == fold(Lane.lanes(4n, w), h) : U32}
  tail_lanes(4n, h, w)

def text(+t: Tree.Tree<U32>, +i: U32, +bytes: Nat) -> String:
  Model.take_s(bytes, Lane.drop_s(Nat.mul(U32.to_nat(i), 4n), Model.bytes_of(t)))

def words(n: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32, sh: Model.Shape3(d, t), +hd: N.lt(d, 31n),
    +cap: N.le(Nat.add(U32.to_nat(i), n), L.pow2(d))) ->
    {CRC.words(~Hash.crc.word, n, t, i, h) == fold(text(t, i, Nat.mul(n, 4n)), h) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      (s1, sr) = sh
      (s2, _) = sr
      +k = U32.to_nat(i)
      +pos = Nat.mul(k, 4n)
      +w = Tree.read(U32, t, i)
      +j = U32.add(i, 1)
      +rest = Nat.mul(p, 4n)
      +body = Model.bytes_of(t)
      +suffix = Lane.drop_s(pos, body)
      +x = text(t, i, 4n)
      +y = Model.take_s(rest, Lane.drop_s(4n, suffix))
      +up = N.lt_of_le_of_lt(1n+k, L.pow2(d), L.pow2(32n), Copy.one_le(k, p, L.pow2(d), cap), Copy.pow2_u32(d, hd))
      +ej = Packed.add_one_nat(i, up)
      +next : N.le(Nat.add(U32.to_nat(j), p), L.pow2(d)) =
        (%Equal.sym(Nat, U32.to_nat(j), 1n+k, ej) : N.le(Nat.add(_, p), L.pow2(d)); Copy.succ_le(k, p, L.pow2(d), cap))
      +wl = Ops.word_lanes(d, t, i, Model.triple(d, t, s1), hd, Copy.head_le_lt(k, p, L.pow2(d), cap))
      +ih = words(p, d, t, j, Hash.crc.word(h, w), Model.triple(d, t, s2), hd, next)
      +eq_suffix : {text(t, j, rest) == y : String} = (
        %Equal.sym(String, Lane.drop_s(4n, suffix), Lane.drop_s(Nat.add(4n, pos), body), Copy.drop_comm(pos, 4n, body)) : {text(t, j, rest) == Model.take_s(rest, _) : String}
        %Equal.sym(Nat, U32.to_nat(j), 1n+k, ej) : {Model.take_s(rest, Lane.drop_s(Nat.mul(_, 4n), body)) == Model.take_s(rest, Lane.drop_s(Nat.add(4n, pos), body)) : String}
        {==})
      %Equal.sym(U32, CRC.words(~Hash.crc.word, p, t, j, Hash.crc.word(h, w)), fold(text(t, j, rest), Hash.crc.word(h, w)), ih) : {_ == fold(text(t, i, Nat.mul(1n+p, 4n)), h) : U32}
      %Equal.sym(String, text(t, j, rest), y, eq_suffix) : {fold(_, Hash.crc.word(h, w)) == fold(text(t, i, Nat.mul(1n+p, 4n)), h) : U32}
      %Equal.sym(U32, Hash.crc.word(h, w), fold(Lane.lanes(4n, w), h), word_lanes(h, w)) : {fold(y, _) == fold(text(t, i, Nat.mul(1n+p, 4n)), h) : U32}
      %Equal.sym(String, Lane.lanes(4n, w), x, wl) : {fold(y, fold(_, h)) == fold(text(t, i, Nat.mul(1n+p, 4n)), h) : U32}
      %Equal.sym(String, text(t, i, Nat.mul(1n+p, 4n)), x ++ y, Copy.take_add(4n, rest, suffix)) : {fold(y, fold(x, h)) == fold(_, h) : U32}
      Equal.sym(U32, fold(x ++ y, h), fold(y, fold(x, h)), fold_cat(x, y, h))
