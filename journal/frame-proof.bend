import Base
import ./pure.bend as J
import ./crc-proof.bend as CRC
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/PROOF.bend as BytesProof
import ../bytes/hub-proof.bend as Hub
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as Tree
import ../runner/codec-proof.bend as WordCodec
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def head(+len: U32, +inv: U32, +sum: U32) -> Tree.Tree<U32>:
  Tree.Node{Tree.Node{Tree.Leaf{len}, Tree.Leaf{inv}}, Tree.Node{Tree.Leaf{sum}, Tree.Leaf{0}}}

def header(+len: U32, +inv: U32, +sum: U32) -> Bytes.Bytes:
  Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.new(12), 0, len), 4, inv), 8, sum)

def header_tree(+len: U32, +inv: U32, +sum: U32) ->
    {header(len, inv, sum) == Bytes.Bytes{12, Tree.reify(U32, head(len, inv, sum))} : Bytes.Bytes}:
  %WordCodec.put.word.exact(0, len) : {header(len, inv, sum) == Bytes.Bytes{12, Tree.reify(U32, head(_, inv, sum))} : Bytes.Bytes}
  %WordCodec.put.word.exact(0, inv) : {header(len, inv, sum) == Bytes.Bytes{12, Tree.reify(U32, head(WordCodec.put.word(0, len), _, sum))} : Bytes.Bytes}
  %WordCodec.put.word.exact(0, sum) : {header(len, inv, sum) == Bytes.Bytes{12, Tree.reify(U32, head(WordCodec.put.word(0, len), WordCodec.put.word(0, inv), _))} : Bytes.Bytes}
  {==}

def frame_tree(+len: U32, +t: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.append(12, head(len, U32.not(len), CRC.crc(len, t)), len, t)

def frame_packed(+len: U32, +t: Tree.Tree<U32>) ->
    {J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}) == Bytes.Bytes{U32.add(12, len), Tree.reify(U32, frame_tree(len, t))} : Bytes.Bytes}:
  +inv = U32.not(len)
  +sum = CRC.crc(len, t)
  %CRC.crc_tree(len, t) : {J.frame.of(len, _) == Bytes.Bytes{U32.add(12, len), Tree.reify(U32, frame_tree(len, t))} : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, header(len, inv, sum), Bytes.Bytes{12, Tree.reify(U32, head(len, inv, sum))}, header_tree(len, inv, sum)) :
    {Bytes.append(_, Bytes.Bytes{len, Tree.reify(U32, t)}) == Bytes.Bytes{U32.add(12, len), Tree.reify(U32, frame_tree(len, t))} : Bytes.Bytes}
  Hub.append_bridge(12, head(len, inv, sum), len, t)

def full(+w: U32) -> {U32.is_eq(U32.shrn(w, 32n), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.shrn(w, 32n), 0, Field.shrn_shrn_zero(0n, 32n, w, {==})) : {U32.is_eq(_, 0) == True{} : Bool}
  {==}

def canonical_head(+len: U32, +inv: U32, +sum: U32) -> {Local.canonical(Local.Bytes{12, Tree.reify(U32, head(len, inv, sum))}) == True{} : Bool}:
  +s = U32.is_eq(U32.shrn(sum, 32n), 0)
  %Equal.sym(Bool, U32.is_eq(U32.shrn(len, 32n), 0), True{}, full(len)) : {Bool.and(Bool.and(_, U32.is_eq(U32.shrn(inv, 32n), 0)), Bool.and(s, True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.shrn(inv, 32n), 0), True{}, full(inv)) : {Bool.and(_, Bool.and(s, True{})) == True{} : Bool}
  %Equal.sym(Bool, s, True{}, full(sum)) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def head_text(+len: U32, +inv: U32, +sum: U32) -> String:
  Lane.lanes(4n, len) ++ (Lane.lanes(4n, inv) ++ Lane.lanes(4n, sum))

# Keep the generic append proof separate from the fixed header and checksum:
# https://github.com/bendlang/bend/issues/1071.
def append_text(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    ha: {Local.canonical(Local.Bytes{a, Tree.reify(U32, x)}) == True{} : Bool},
    hb: {Local.canonical(Local.Bytes{b, Tree.reify(U32, y)}) == True{} : Bool},
    hn: N.lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Bytes.to_string(Bytes.append(Bytes.Bytes{a, Tree.reify(U32, x)}, Bytes.Bytes{b, Tree.reify(U32, y)})) == (Packed.to_string(a, x) ++ Packed.to_string(b, y)) : String}:
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{a, Tree.reify(U32, x)}, Bytes.Bytes{b, Tree.reify(U32, y)}), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.append_bridge(a, x, b, y)) :
    {Bytes.to_string(_) == (Packed.to_string(a, x) ++ Packed.to_string(b, y)) : String}
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), Packed.to_string(n, t), Hub.to_string.tree(n, t)) :
    {_ == (Packed.to_string(a, x) ++ Packed.to_string(b, y)) : String}
  %Packed.to_bridge(n, t) : {_ == (Packed.to_string(a, x) ++ Packed.to_string(b, y)) : String}
  %Packed.to_bridge(a, x) : {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == (_ ++ Packed.to_string(b, y)) : String}
  %Packed.to_bridge(b, y) : {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == (Local.to_string(Local.Bytes{a, Tree.reify(U32, x)}) ++ _) : String}
  Ops.fst({Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == (Local.to_string(Local.Bytes{a, Tree.reify(U32, x)}) ++ Local.to_string(Local.Bytes{b, Tree.reify(U32, y)})) : String},
    {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}, Buffer.append_tree(a, x, b, y, ha, hb, limit, hn, hu))

def header_text(+len: U32, +inv: U32, +sum: U32) -> {Packed.to_string(12, head(len, inv, sum)) == head_text(len, inv, sum) : String}:
  {==}

def frame_text_of(+len: U32, +t: Tree.Tree<U32>, +sum: U32, +limit: Nat, hc: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
    hl: N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Bytes.to_string(J.frame.of(len, (Bytes.Bytes{len, Tree.reify(U32, t)}, sum))) == (head_text(len, U32.not(len), sum) ++ Packed.to_string(len, t)) : String}:
  +inv = U32.not(len)
  +h = head(len, inv, sum)
  %Equal.sym(Bytes.Bytes, header(len, inv, sum), Bytes.Bytes{12, Tree.reify(U32, h)}, header_tree(len, inv, sum)) :
    {Bytes.to_string(Bytes.append(_, Bytes.Bytes{len, Tree.reify(U32, t)})) == (head_text(len, inv, sum) ++ Packed.to_string(len, t)) : String}
  %header_text(len, inv, sum) : {Bytes.to_string(Bytes.append(Bytes.Bytes{12, Tree.reify(U32, h)}, Bytes.Bytes{len, Tree.reify(U32, t)})) == (_ ++ Packed.to_string(len, t)) : String}
  append_text(12, h, len, t, limit, canonical_head(len, inv, sum), hc, hl, hu)

def frame_text(+len: U32, +t: Tree.Tree<U32>, +limit: Nat, hc: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
    hl: N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)})) == (head_text(len, U32.not(len), CRC.crc(len, t)) ++ Packed.to_string(len, t)) : String}:
  %CRC.crc_tree(len, t) : {Bytes.to_string(J.frame.of(len, _)) == (head_text(len, U32.not(len), CRC.crc(len, t)) ++ Packed.to_string(len, t)) : String}
  frame_text_of(len, t, CRC.crc(len, t), limit, hc, hl, hu)
