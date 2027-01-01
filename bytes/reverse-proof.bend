# Canonical buffers are determined by their bytes: from_string(to_string(b)) == b.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def shape_of_canon(d: Nat, +t: Tree.Tree<U32>, +n: U32, +h: {Bytes.canonical.go(d, Tree.reify(U32, t), n) == True{} : Bool}) -> Bound.shape(d, Packed.as_bits(t)):
  match d t:
    case 0n Tree.Leaf{w}:
      Unit{}
    case 1n++p Tree.Node{+xs, +ys}:
      +lo = U32.min(n, U32.shln(4, p))
      +left = Bytes.canonical.go(p, Tree.reify(U32, xs), lo)
      +right = Bytes.canonical.go(p, Tree.reify(U32, ys), U32.sub(n, lo))
      (shape_of_canon(p, xs, lo, Model.and_left(left, right, h)), shape_of_canon(p, ys, U32.sub(n, lo), Model.and_right(left, right, h)))
    case 0n Tree.Node{xs, ys}:
      Empty.absurd(Bound.shape(0n, Packed.as_bits(t)), MBool.false_ne_true()(h))
    case 1n+p Tree.Leaf{w}:
      Empty.absurd(Bound.shape(1n+p, Packed.as_bits(t)), MBool.false_ne_true()(h))

# Keep the wrapped constant behind variables so the checker never expands 2^32.
def le_cap.at(+n: U32, +m: U32, +big: Nat, e: {U32.to_nat(m) == Nat.sub(big, U32.to_nat(4)) : Nat}, h: MNat.lt(Nat.add(U32.to_nat(n), 3n), big)) -> {U32.is_le(n, m) == True{} : Bool}:
  +nn = U32.to_nat(n)
  +h4 : MNat.le(Nat.add(nn, 4n), big) = (%Equal.sym(Nat, Nat.add(nn, 4n), 1n+Nat.add(nn, 3n), MNat.add_succ(nn, 3n)) : MNat.le(_, big); MNat.succ_le_of_lt(Nat.add(nn, 3n), big, h))
  +hs : MNat.le(nn, Nat.sub(big, 4n)) = (%MNat.add_sub_cancel(nn, 4n) : MNat.le(_, Nat.sub(big, 4n)); MNat.sub_le_sub_right(Nat.add(nn, 4n), big, h4, 4n))
  %Equal.sym(Bool, U32.is_le(n, m), Nat.is_le(nn, U32.to_nat(m)), Lemmas.u32_is_le_nat(n, m)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(m), Nat.sub(big, U32.to_nat(4)), e) : {Nat.is_le(nn, _) == True{} : Bool}
  hs

def lt_zero_add(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> MNat.lt(a, Nat.add(U32.to_nat(0), b)):
  h

def le_cap(+n: U32, +limit: Nat, h: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n))) -> {U32.is_le(n, 4294967292) == True{} : Bool}:
  +big = Nat.add(U32.to_nat(0), Lemmas.pow2(32n))
  le_cap.at(n, U32.sub(0, 4), big, Lemmas.u32_sub_wrap(0, 4, {==}), lt_zero_add(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(32n), MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(n), 3n), limit, Lemmas.pow2(32n), h, hu)))

def depth_of.of(+n: U32, cap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)) & MNat.le(Bytes.depth(Bytes.words(n)), 30n)) -> MNat.lt(Bytes.depth(Bytes.words(n)), 31n):
  (hc, hd) = cap
  MNat.lt_succ_of_le(Bytes.depth(Bytes.words(n)), 30n, hd)

def cap_of.of(+n: U32, cap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)) & MNat.le(Bytes.depth(Bytes.words(n)), 30n)) -> MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)):
  (hc, hd) = cap
  hc

def depth_of(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.lt(Bytes.depth(Bytes.words(n)), 31n):
  depth_of.of(n, Packed.alloc_capacity(n, limit, hn, hu))

def cap_of(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)):
  cap_of.of(n, Packed.alloc_capacity(n, limit, hn, hu))

def canonical_tree(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sh: Bound.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(t)), z: Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(t)))) -> {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}:
  +d = Bytes.depth(Bytes.words(n))
  Model.and_true(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), le_cap(n, limit, hn, hu),
    Model.zero_canon(d, t, n, U32.is_lt(n, Model.half_u(d)), {==}, Model.triple(d, t, sh), depth_of(n, limit, hn, hu), z))

# from_string makes canonical buffers.
def canonical_from_string(+s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.from_string(s)) == True{} : Bool}:
  +n = Bytes.count(s, 0)
  +en = Packed.canonical_length(s, limit, hn, hu)
  +hn2 : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), String.length(s), en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  z : Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(Packed.from_string(s)))) = (%Equal.sym(Nat, U32.to_nat(n), String.length(s), en) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.from_string(s)))); Pad.from_string_pad(s, limit, hn, hu))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))}, Packed.from_bridge(s)) : {Bytes.canonical(_) == True{} : Bool}
  canonical_tree(n, Packed.from_string(s), limit, hn2, hu, Packed.canonical_shape(s), z)

def reads_from(m: Nat, +s: String, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +k: Nat, +es: {Lane.drop_s(k, Model.bytes_of(t)) == s : String}, +ek: {U32.to_nat(i) == k : Nat}, hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +limit: Nat, +hl: MNat.le(limit, 1n+Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hb: MNat.lt(Nat.add(m, k), limit)) -> Packed.Reads(Model.take_s(m, s), t, i):
  match m s:
    case 0n _:
      Unit{}
    case 1n+q SNil{}:
      Unit{}
    case 1n++q SCon{Chr{+c}, +rest}:
      (ha, hb2) = hs
      +bb = Model.bytes_of(t)
      +step : MNat.lt(1n+k, limit) = MNat.lt_of_le_of_lt(1n+k, 1n+Nat.add(q, k), limit, Packed.le_add_left(k, q), hb)
      +hk : MNat.lt(k, Nat.mul(Lemmas.pow2(d), 4n)) = MNat.lt_of_lt_of_le(1n+k, limit, 1n+Nat.mul(Lemmas.pow2(d), 4n), step, hl)
      +hi : MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, U32.to_nat(i), k, ek) : MNat.lt(_, Nat.mul(Lemmas.pow2(d), 4n)); hk)
      +pb = Model.peek_bytes(d, t, i, Nat.is_lt(U32.to_nat(i), Model.half_bytes(d)), {==}, Model.triple(d, t, ha), hd, hi)
      +head : {Packed.peek(t, i) == c : U32} = Equal.trans(U32, Packed.peek(t, i), Model.byte_at(bb, U32.to_nat(i)), c, pb,
        (%Equal.sym(Nat, U32.to_nat(i), k, ek) : {Model.byte_at(bb, _) == c : U32}
         %Equal.sym(U32, Model.byte_at(bb, k), Model.byte_at(Lane.drop_s(k, bb), 0n), Model.byte_at_drop(k, bb)) : {_ == c : U32}
         %Equal.sym(String, Lane.drop_s(k, bb), SCon{Chr{c}, rest}, es) : {Model.byte_at(_, 0n) == c : U32}
         {==}))
      +he = Packed.add_one_nat(i, (%Equal.sym(Nat, U32.to_nat(i), k, ek) : MNat.lt(1n+_, Lemmas.pow2(32n)); MNat.lt_of_lt_of_le(1n+k, limit, Lemmas.pow2(32n), step, hu)))
      +es2 : {Lane.drop_s(1n+k, bb) == rest : String} = Equal.trans(String, Lane.drop_s(1n+k, bb), Lane.tail_str(Lane.drop_s(k, bb)), rest, Model.drop_succ(k, bb), Equal.cong(String, String, Lane.tail_str, Lane.drop_s(k, bb), SCon{Chr{c}, rest}, es))
      +ek2 : {U32.to_nat(U32.add(i, 1)) == 1n+k : Nat} = Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), 1n+k, he, Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(i), k, ek))
      +hb3 : MNat.lt(Nat.add(q, 1n+k), limit) = (%Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), MNat.add_succ(q, k)) : MNat.lt(_, limit); hb)
      Packed.reads_cons(Model.take_s(q, rest), t, i, c, head,
        reads_from(q, rest, d, t, U32.add(i, 1), 1n+k, es2, ek2, Bound.shape_copy(d, Packed.as_bits(t), hb2), hd, limit, hl, hu, hb3))

# Every packed byte below len reads back from the lane string.
def to_string_take.of(+d: Nat, +t: Tree.Tree<U32>, +len: U32, hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hc: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(d), 4n)), +hn: MNat.lt(U32.to_nat(len), Lemmas.pow2(32n))) -> {Packed.to_string(len, t) == Model.take_s(U32.to_nat(len), Model.bytes_of(t)) : String}:
  (h1, h2) = hs
  +nn = U32.to_nat(len)
  +bb = Model.bytes_of(t)
  +s = Model.take_s(nn, bb)
  +hlen : MNat.le(nn, String.length(bb)) = (%Equal.sym(Nat, String.length(bb), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, h1)) : MNat.le(nn, _); hc)
  +ls = Model.length_take(nn, bb, hlen)
  +end : MNat.lt(Nat.add(nn, 0n), 1n+nn) = (%Equal.sym(Nat, Nat.add(nn, 0n), nn, MNat.add_zero(nn)) : MNat.lt(_, 1n+nn); MNat.lt_succ_self(nn))
  +end2 : MNat.lt(Nat.add(String.length(s), 0n), 1n+nn) = (%Equal.sym(Nat, String.length(s), nn, ls) : MNat.lt(Nat.add(_, 0n), 1n+nn); end)
  Packed.reads_to(s, t, len, 1n+nn, Equal.sym(Nat, String.length(s), nn, ls), MNat.succ_le_of_lt(nn, Lemmas.pow2(32n), hn), end2,
    reads_from(nn, bb, d, t, 0, 0n, {==}, {==}, Bound.shape_copy(d, Packed.as_bits(t), h2), hd, 1n+nn, hc, MNat.succ_le_of_lt(nn, Lemmas.pow2(32n), hn), end))

def to_string_take(+d: Nat, +t: Tree.Tree<U32>, +len: U32, sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hc: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(d), 4n)), +hn: MNat.lt(U32.to_nat(len), Lemmas.pow2(32n))) -> {Packed.to_string(len, t) == Model.take_s(U32.to_nat(len), Model.bytes_of(t)) : String}:
  to_string_take.of(d, t, len, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hc, hn)

def len_drop(+d: Nat, +t: Tree.Tree<U32>, +nn: Nat, sh: Bound.shape(d, Packed.as_bits(t))) -> {String.length(Lane.drop_s(nn, Model.bytes_of(t))) == Nat.sub(Nat.mul(Lemmas.pow2(d), 4n), nn) : Nat}:
  %Model.len_bytes(d, t, sh) : {String.length(Lane.drop_s(nn, Model.bytes_of(t))) == Nat.sub(_, nn) : Nat}
  Model.length_drop(nn, Model.bytes_of(t))

def str_of_from.tail(+s: String) -> {Bytes.to_string(Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, Packed.from_string(s))}) == Bytes.to_string(Bytes.from_string(s)) : String}:
  Equal.cong(Bytes.Bytes, String, x => Bytes.to_string(x), Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, Packed.from_string(s))}, Bytes.from_string(s), Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, Packed.from_string(s))}, Packed.from_bridge(s)))

def str_of_from.len(+s: String, +len: U32, +ec: {Bytes.count(s, 0) == len : U32}) -> {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, Packed.from_string(s))}) == Bytes.to_string(Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, Packed.from_string(s))}) : String}:
  Equal.cong(U32, String, n => Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))}), len, Bytes.count(s, 0), Equal.sym(U32, Bytes.count(s, 0), len, ec))

def str_of_from(+s: String, +len: U32, +d: Nat, +ec: {Bytes.count(s, 0) == len : U32}, sh: Bound.shape(d, Packed.as_bits(Packed.from_string(s))), +ed: {Bytes.depth(Bytes.words(len)) == d : Nat}, +hd: MNat.lt(d, 31n), +hcap: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(d), 4n)), +hN: MNat.lt(U32.to_nat(len), Lemmas.pow2(32n))) -> {Model.take_s(U32.to_nat(len), Model.bytes_of(Packed.from_string(s))) == Bytes.to_string(Bytes.from_string(s)) : String}:
  +t2 = Packed.from_string(s)
  +x0 = Model.take_s(U32.to_nat(len), Model.bytes_of(t2))
  +x1 = Packed.to_string(len, t2)
  +x2 = Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t2)})
  +x3 = Bytes.to_string(Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, t2)})
  +x4 = Bytes.to_string(Bytes.from_string(s))
  Equal.trans(String, x0, x1, x4, Equal.sym(String, x1, x0, to_string_take(d, t2, len, sh, hd, hcap, hN)),
    Equal.trans(String, x1, x2, x4, Equal.sym(String, x2, x1, Packed.to_bridge(len, t2)),
      Equal.trans(String, x2, x3, x4, str_of_from.len(s, len, ec), str_of_from.tail(s))))

def masked_prefix(+nn: Nat, +t: Tree.Tree<U32>) -> {Packed.mask(Model.take_s(nn, Model.bytes_of(t))) == Model.take_s(nn, Model.bytes_of(t)) : String}:
  %Equal.sym(String, Packed.mask(Model.take_s(nn, Model.bytes_of(t))), Model.take_s(nn, Packed.mask(Model.bytes_of(t))), Model.mask_take(nn, Model.bytes_of(t))) : {_ == Model.take_s(nn, Model.bytes_of(t)) : String}
  %Equal.sym(String, Packed.mask(Model.bytes_of(t)), Model.bytes_of(t), Model.mask_bytes(t)) : {Model.take_s(nn, _) == Model.take_s(nn, Model.bytes_of(t)) : String}
  {==}

def shape_from(+s: String, +len: U32, +ec: {Bytes.count(s, 0) == len : U32}) -> Bound.shape(Bytes.depth(Bytes.words(len)), Packed.as_bits(Packed.from_string(s))):
  %ec : Bound.shape(Bytes.depth(Bytes.words(_)), Packed.as_bits(Packed.from_string(s)))
  Packed.canonical_shape(s)

def same_bytes(+nn: Nat, +x: String, +y: String, +s: String, +tx: {Model.take_s(nn, x) == s : String}, +ty: {Model.take_s(nn, y) == s : String}, zx: Lane.Zero(Lane.drop_s(nn, x)), zy: Lane.Zero(Lane.drop_s(nn, y)), +el: {String.length(Lane.drop_s(nn, x)) == String.length(Lane.drop_s(nn, y)) : Nat}) -> {x == y : String}:
  +ed = Model.zero_unique(Lane.drop_s(nn, x), Lane.drop_s(nn, y), zx, zy, el)
  %Model.take_drop(nn, x) : {_ == y : String}
  %Equal.sym(String, Lane.drop_s(nn, x), Lane.drop_s(nn, y), ed) : {Model.take_s(nn, x) ++ _ == y : String}
  %Equal.sym(String, Model.take_s(nn, x), s, tx) : {_ ++ Lane.drop_s(nn, y) == y : String}
  %ty : {_ ++ Lane.drop_s(nn, y) == y : String}
  Model.take_drop(nn, y)

def reverse.final(+len: U32, +t: Tree.Tree<U32>, +s: String, +es: {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == s : String}, +ec: {Bytes.count(s, 0) == len : U32}, +et: {Packed.from_string(s) == t : Tree.Tree<U32>}) -> {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}:
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), s, es) : {Bytes.from_string(_) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{Bytes.count(s, 0), Tree.reify(U32, Packed.from_string(s))}, Packed.from_bridge(s)) : {_ == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  %Equal.sym(U32, Bytes.count(s, 0), len, ec) : {Bytes.Bytes{_, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  %Equal.sym(Tree.Tree<U32>, Packed.from_string(s), t, et) : {Bytes.Bytes{len, Tree.reify(U32, _)} == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  {==}

def reverse.tree(+len: U32, +t: Tree.Tree<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}:
  +d = Bytes.depth(Bytes.words(len))
  +nn = U32.to_nat(len)
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  +hd = depth_of(len, limit, hn, hu)
  +hcap = cap_of(len, limit, hn, hu)
  +hN : MNat.lt(nn, Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn), hu)
  +bb = Model.bytes_of(t)
  +s = Model.take_s(nn, bb)
  +es : {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == s : String} = Equal.trans(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), Packed.to_string(len, t), s, Packed.to_bridge(len, t), to_string_take(d, t, len, shape_of_canon(d, t, len, hc), hd, hcap, hN))
  +hlen : MNat.le(nn, String.length(bb)) = (%Equal.sym(Nat, String.length(bb), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, shape_of_canon(d, t, len, hc))) : MNat.le(nn, _); hcap)
  +ls = Model.length_take(nn, bb, hlen)
  +hns : MNat.lt(Nat.add(String.length(s), 3n), limit) = (%Equal.sym(Nat, String.length(s), nn, ls) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +ec : {Bytes.count(s, 0) == len : U32} = Lemmas.u32_to_nat_inj(Bytes.count(s, 0), len, Equal.trans(Nat, U32.to_nat(Bytes.count(s, 0)), String.length(s), nn, Packed.canonical_length(s, limit, hns, hu), ls))
  +t2 = Packed.from_string(s)
  +bb2 = Model.bytes_of(t2)
  +tk2 : {Model.take_s(nn, bb2) == s : String} = Equal.trans(String, Model.take_s(nn, bb2), Bytes.to_string(Bytes.from_string(s)), s,
    str_of_from(s, len, d, ec, shape_from(s, len, ec), {==}, hd, hcap, hN),
    Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), Packed.mask(s), s, Packed.canonical_roundtrip(s, limit, hns, hu), masked_prefix(nn, t)))
  z1 = Model.canon_zero(d, t, len, U32.is_lt(len, Model.half_u(d)), {==}, Model.triple(d, t, shape_of_canon(d, t, len, hc)), hd, hc)
  z2 : Lane.Zero(Lane.drop_s(nn, bb2)) = (%ls : Lane.Zero(Lane.drop_s(_, bb2)); Pad.from_string_pad(s, limit, hns, hu))
  +elen : {String.length(Lane.drop_s(nn, bb2)) == String.length(Lane.drop_s(nn, bb)) : Nat} = Equal.trans(Nat, String.length(Lane.drop_s(nn, bb2)), Nat.sub(Nat.mul(Lemmas.pow2(d), 4n), nn), String.length(Lane.drop_s(nn, bb)),
    len_drop(d, t2, nn, shape_from(s, len, ec)),
    Equal.sym(Nat, String.length(Lane.drop_s(nn, bb)), Nat.sub(Nat.mul(Lemmas.pow2(d), 4n), nn), len_drop(d, t, nn, shape_of_canon(d, t, len, hc))))
  +eb = same_bytes(nn, bb2, bb, s, tk2, {==}, z2, z1, elen)
  +et = Model.ext(d, t2, t, Model.triple(d, t2, shape_from(s, len, ec)), Model.triple(d, t, shape_of_canon(d, t, len, hc)), eb)
  reverse.final(len, t, s, es, ec, et)

def reverse.snapshot(+len: U32, -a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, a})) == Bytes.Bytes{len, a} : Bytes.Bytes}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = reverse.tree(len, t, ht, limit, hn, hu)
      %et : {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, _})) == Bytes.Bytes{len, _} : Bytes.Bytes}
      proof

# A canonical buffer is the buffer of its own byte string.
def reverse(+len: U32, a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, a})) == Bytes.Bytes{len, a} : Bytes.Bytes}:
  reverse.snapshot(len, a, h, limit, hn, hu, Tree.snapshot(U32, a))

# Canonical buffers with the same bytes are the same buffer.
def bytes_ext(+la: U32, a: Array<U32>, +lb: U32, b: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, a}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, b}) == True{} : Bool}, +limit: Nat, +hna: MNat.lt(Nat.add(U32.to_nat(la), 3n), limit), +hnb: MNat.lt(Nat.add(U32.to_nat(lb), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +e: {Bytes.to_string(Bytes.Bytes{la, a}) == Bytes.to_string(Bytes.Bytes{lb, b}) : String}) -> {Bytes.Bytes{la, a} == Bytes.Bytes{lb, b} : Bytes.Bytes}:
  Equal.trans(Bytes.Bytes, Bytes.Bytes{la, a}, Bytes.from_string(Bytes.to_string(Bytes.Bytes{la, a})), Bytes.Bytes{lb, b},
    Equal.sym(Bytes.Bytes, Bytes.from_string(Bytes.to_string(Bytes.Bytes{la, a})), Bytes.Bytes{la, a}, reverse(la, a, ha, limit, hna, hu)),
    Equal.trans(Bytes.Bytes, Bytes.from_string(Bytes.to_string(Bytes.Bytes{la, a})), Bytes.from_string(Bytes.to_string(Bytes.Bytes{lb, b})), Bytes.Bytes{lb, b},
      Equal.cong(String, Bytes.Bytes, x => Bytes.from_string(x), Bytes.to_string(Bytes.Bytes{la, a}), Bytes.to_string(Bytes.Bytes{lb, b}), e),
      reverse(lb, b, hb, limit, hnb, hu)))
