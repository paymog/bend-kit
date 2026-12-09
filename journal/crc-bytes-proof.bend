import Base
import ./pure.bend as J
import ./crc-proof.bend as CRC
import ./crc-layout-proof.bend as Layout
import ./crc-fold-proof.bend as Fold
import ./wire-proof.bend as Wire
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def lanes_take(n: Nat, +m: Nat, +w: U32, h: N.le(n, m)) -> {Model.take_s(n, Lane.lanes(m, w)) == Lane.lanes(n, w) : String}:
  match n m:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd({Model.take_s(1n+p, Lane.lanes(0n, w)) == Lane.lanes(1n+p, w) : String}, BoolProof.false_ne_true(h))
    case 1n+ +p 1n+ +q:
      +r = U32.shrn(w, 8n)
      Equal.cong(String, String, s => SCon{Chr{Local.b8(w)}, s}, Model.take_s(p, Lane.lanes(q, r)), Lane.lanes(p, r), lanes_take(p, q, r, h))

def tail_piece(n: Nat, +i: U32, +d: Nat, +t: Tree.Tree<U32>, +h: U32, sh: Model.Shape3(d, t), hd: N.lt(d, 31n),
    cap: N.le(Nat.add(Nat.mul(U32.to_nat(i), 4n), n), Nat.mul(L.pow2(d), 4n)), hn: N.le(n, 4n)) ->
    {Hash.tail(~U32, ~Hash.crc.byte, n, Tree.read(U32, t, i), h) == Fold.fold(Fold.text(t, i, n), h) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +k = U32.to_nat(i)
      +word = Tree.read(U32, t, i)
      +s = Lane.drop_s(Nat.mul(k, 4n), Model.bytes_of(t))
      +r = 1n+p
      +hk = N.lt_of_mul_lt_mul_right(k, L.pow2(d), 4n, Copy.head_le_lt(Nat.mul(k, 4n), p, Nat.mul(L.pow2(d), 4n), cap))
      %Equal.sym(U32, Hash.tail(~U32, ~Hash.crc.byte, r, word, h), Fold.fold(Lane.lanes(r, word), h), Fold.tail_lanes(r, h, word)) : {_ == Fold.fold(Fold.text(t, i, r), h) : U32}
      %Slice.take_take(r, 4n, s, hn) : {Fold.fold(Lane.lanes(r, word), h) == Fold.fold(_, h) : U32}
      %Ops.word_lanes(d, t, i, sh, hd, hk) : {Fold.fold(Lane.lanes(r, word), h) == Fold.fold(Model.take_s(r, _), h) : U32}
      Equal.cong(String, U32, z => Fold.fold(z, h), Lane.lanes(r, word), Model.take_s(r, Lane.lanes(4n, word)), Equal.sym(String, Model.take_s(r, Lane.lanes(4n, word)), Lane.lanes(r, word), lanes_take(r, 4n, word, hn)))

def tail_bound(+len: U32) -> N.le(Layout.rem(len), 4n):
  +k = Nat.mod(U32.to_nat(len), 4n)
  %Equal.sym(Nat, Layout.rem(len), k, Field.mask_mod(len, 2, {==})) : N.le(_, 4n)
  N.le_of_lt(k, 4n, N.mod_lt(U32.to_nat(len), 3n))

def fold_tree(+len: U32, +d: Nat, +t: Tree.Tree<U32>, +h: U32, sh: Model.Shape3(d, t), +hd: N.lt(d, 31n), capacity: N.le(U32.to_nat(len), Nat.mul(L.pow2(d), 4n))) ->
    {CRC.tail(len, t, CRC.initial(U32.is_lt(len, 32), len, t, h)) == Fold.fold(Model.take_s(U32.to_nat(len), Model.bytes_of(t)), h) : U32}:
  (s1, rest) = sh
  (s2, _) = rest
  +q = Layout.q(len)
  +n = U32.to_nat(q)
  +r = Layout.rem(len)
  +k = Nat.mul(n, 4n)
  +text = Model.bytes_of(t)
  +nx = Model.take_s(k, text)
  +ny = Fold.text(t, q, r)
  +raw = CRC.initial(U32.is_lt(len, 32), len, t, h)
  +wd = CRC.words(~Hash.crc.word, n, t, 0, h)
  +f = Fold.fold(nx, h)
  +dc = Nat.mul(L.pow2(d), 4n)
  +full : N.le(Nat.add(k, r), dc) = (%Layout.byte_count(len) : N.le(_, dc); capacity)
  +wcap = Copy.le_div4(n, L.pow2(d), N.le_trans(k, Nat.add(k, r), dc, N.le_add_right(k, r), full))
  +ww : {wd == f : U32} = (
    %Lane.drop_zero(text) : {wd == Fold.fold(Model.take_s(k, _), h) : U32}
    Fold.words(n, d, t, 0, h, Model.triple(d, t, s1), hd, wcap))
  %Equal.sym(U32, raw, wd, Layout.initial(U32.is_lt(len, 32), len, t, h)) : {CRC.tail(len, t, _) == Fold.fold(Model.take_s(U32.to_nat(len), text), h) : U32}
  %Equal.sym(U32, wd, f, ww) : {CRC.tail(len, t, _) == Fold.fold(Model.take_s(U32.to_nat(len), text), h) : U32}
  %Equal.sym(U32, CRC.tail(len, t, f), Fold.fold(ny, f), tail_piece(r, q, d, t, f, Model.triple(d, t, s2), hd, full, tail_bound(len))) : {_ == Fold.fold(Model.take_s(U32.to_nat(len), text), h) : U32}
  %Layout.byte_count(len) : {Fold.fold(ny, f) == Fold.fold(Model.take_s(_, text), h) : U32}
  %Equal.sym(String, Model.take_s(Nat.add(k, r), text), nx ++ ny, Copy.take_add(k, r, text)) : {Fold.fold(ny, f) == Fold.fold(_, h) : U32}
  Equal.sym(U32, Fold.fold(nx ++ ny, h), Fold.fold(ny, f), Fold.fold_cat(nx, ny, h))

def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def xor_true(b: Bool) -> {Bool.xor(b, True{}) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def xor_not_word(n: Nat, +w: Word(n)) -> {Word.xor(n, w, ones(n)) == Word.not(n, w) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+x, +t}:
          %xor_true(x) : {WCon{Bool.xor(x, True{}), Word.xor(p, t, ones(p))} == WCon{_, Word.not(p, t)} : Word(1n+p)}
          %xor_not_word(p, t) : {WCon{Bool.xor(x, True{}), Word.xor(p, t, ones(p))} == WCon{Bool.xor(x, True{}), _} : Word(1n+p)}
          {==}

def xor_not(+v: U32) -> {U32.xor(v, 4294967295) == U32.not(v) : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, w, ones(32n)), Word.not(32n, w), xor_not_word(32n, w))

def compare(+len: U32, +d: Nat, +t: Tree.Tree<U32>, sh: Model.Shape3(d, t), hd: N.lt(d, 31n), capacity: N.le(U32.to_nat(len), Nat.mul(L.pow2(d), 4n))) ->
    {CRC.crc(len, t) == J.list.crc(Wire.codes(Model.take_s(U32.to_nat(len), Model.bytes_of(t)))) : U32}:
  +s = Model.take_s(U32.to_nat(len), Model.bytes_of(t))
  +h = CRC.tail(len, t, CRC.initial(U32.is_lt(len, 32), len, t, 4294967295))
  +f = Fold.fold(s, 4294967295)
  %Equal.sym(U32, h, f, fold_tree(len, d, t, 4294967295, sh, hd, capacity)) : {U32.xor(_, 4294967295) == J.list.crc(Wire.codes(s)) : U32}
  %Equal.sym(U32, U32.xor(f, 4294967295), U32.not(f), xor_not(f)) : {_ == J.list.crc(Wire.codes(s)) : U32}
  %Fold.fold_list(s, 4294967295) : {U32.not(f) == U32.not(_) : U32}
  {==}

def checksum(+len: U32, +t: Tree.Tree<U32>, +limit: Nat, hc: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {CRC.crc(len, t) == J.list.crc(Wire.codes(Packed.to_string(len, t))) : U32}:
  +d = Local.depth(Local.words(len))
  +h = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), hc)
  +shape = Reverse.shape_of_canon(d, t, len, h)
  +text = Model.take_s(U32.to_nat(len), Model.bytes_of(t))
  %Equal.sym(String, Packed.to_string(len, t), text, (
    %Packed.to_bridge(len, t) : {_ == text : String}
    Ops.str_tree(len, t, Bound.shape_copy(d, Packed.as_bits(t), shape), limit, hn, hu))) : {CRC.crc(len, t) == J.list.crc(Wire.codes(_)) : U32}
  compare(len, d, t, Model.triple(d, t, shape), Reverse.depth_of(len, limit, hn, hu), Reverse.cap_of(len, limit, hn, hu))
