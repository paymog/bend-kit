import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./copy-model.bend as Copy
import ./lane-proof.bend as Lane
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./bytes.bend as B
import ./slice-proof.bend as Slice
import ./reverse-proof.bend as Reverse

def word_bytes(+i: U32) -> Nat:
  Nat.mul(U32.to_nat(i), 4n)

def BytesAfter(+k: Nat, +t: Tree.Tree<U32>) -> String:
  Lane.drop_s(k, Model.bytes_of(t))

def word_step(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +w: U32, +hd: N.lt(d, 31n), +hi: N.lt(U32.to_nat(i), L.pow2(d)), sh: Model.Shape3(d, t)) ->
    {BytesAfter(Nat.add(word_bytes(i), 4n), Packed.set(t, i, w)) == BytesAfter(Nat.add(word_bytes(i), 4n), t) : String}:
  (a, (b, c)) = sh
  +j = word_bytes(i)
  +s = Model.bytes_of(t)
  +lanes = Lane.lanes(4n, w)
  +fits : N.le(j, String.length(s)) =
    %Equal.sym(Nat, String.length(s), Nat.mul(L.pow2(d), 4n), Model.len_bytes(d, t, b)) : N.le(j, _)
    N.mul_le_mul_right(U32.to_nat(i), L.pow2(d), 4n, N.le_of_lt(U32.to_nat(i), L.pow2(d), hi))
  %Equal.sym(String, Model.bytes_of(Packed.set(t, i, w)), Model.splice(s, j, lanes),
    Model.set_bytes(d, t, i, w, Nat.is_lt(U32.to_nat(i), Model.half_w(d)), {==}, Model.triple(d, t, a), hd, hi)) :
    {Lane.drop_s(Nat.add(j, 4n), _) == BytesAfter(Nat.add(j, 4n), t) : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(j, 4n), Model.splice(s, j, lanes)), Lane.drop_s(4n, lanes ++ Lane.drop_s(Nat.add(j, 4n), s)),
    Pad.drop_splice(s, j, 4n, lanes, fits)) :
    {_ == BytesAfter(Nat.add(j, 4n), t) : String}
  Model.drop_append_len(lanes, Lane.drop_s(Nat.add(j, 4n), s))

def suffix(+a: Nat, +k: Nat, +t: Tree.Tree<U32>, +u: Tree.Tree<U32>, eq: {BytesAfter(a, u) == BytesAfter(a, t) : String}) ->
    {BytesAfter(Nat.add(a, k), u) == BytesAfter(Nat.add(a, k), t) : String}:
  %Equal.sym(String, BytesAfter(Nat.add(a, k), u), Lane.drop_s(k, BytesAfter(a, u)), Pad.drop_add(a, k, Model.bytes_of(u))) :
    {_ == BytesAfter(Nat.add(a, k), t) : String}
  %Equal.sym(String, BytesAfter(Nat.add(a, k), t), Lane.drop_s(k, BytesAfter(a, t)), Pad.drop_add(a, k, Model.bytes_of(t))) :
    {Lane.drop_s(k, BytesAfter(a, u)) == _ : String}
  Equal.cong(String, String, s => Lane.drop_s(k, s), BytesAfter(a, u), BytesAfter(a, t), eq)

def word_end(+n: Nat, +i: U32) -> Nat:
  Nat.mul(Nat.add(U32.to_nat(i), n), 4n)

def next_word(+n: Nat, +i: U32, +d: Nat, hd: N.lt(d, 31n), room: N.le(Nat.add(U32.to_nat(i), 1n+n), L.pow2(d))) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  +j = U32.to_nat(i)
  Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+j, L.pow2(d), L.pow2(32n), Copy.one_le(j, n, L.pow2(d), room), Copy.pow2_u32(d, hd)))

def word_end_next(+n: Nat, +i: U32, e: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
    {word_end(n, U32.add(i, 1)) == word_end(1n+n, i) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), e) :
    {Nat.mul(Nat.add(_, n), 4n) == word_end(1n+n, i) : Nat}
  %N.add_succ(U32.to_nat(i), n) : {Nat.mul(_, 4n) == Nat.mul(Nat.add(U32.to_nat(i), 1n+n), 4n) : Nat}
  {==}

def word_end_more(+n: Nat, +i: U32) -> {word_end(1n+n, i) == Nat.add(Nat.add(word_bytes(i), 4n), Nat.mul(n, 4n)) : Nat}:
  +a = U32.to_nat(i)
  +b = Nat.mul(n, 4n)
  %Equal.sym(Nat, Nat.add(a, 1n+n), 1n+Nat.add(a, n), N.add_succ(a, n)) :
    {Nat.mul(_, 4n) == Nat.add(Nat.add(word_bytes(i), 4n), b) : Nat}
  %N.add_mul_sym(a, n, 4n) :
    {4n+_ == Nat.add(Nat.add(word_bytes(i), 4n), b) : Nat}
  %Equal.sym(Nat, Nat.add(word_bytes(i), 4n), 4n+word_bytes(i), N.add_comm(word_bytes(i), 4n)) :
    {4n+Nat.add(word_bytes(i), b) == Nat.add(_, b) : Nat}
  {==}

def after_word(+n: Nat, +d: Nat, +t: Tree.Tree<U32>, +u: Tree.Tree<U32>, +i: U32, +w: U32, +hd: N.lt(d, 31n),
    +room: N.le(Nat.add(U32.to_nat(i), 1n+n), L.pow2(d)), sh: Bound.shape(d, Packed.as_bits(t)),
    r: {BytesAfter(word_end(n, U32.add(i, 1)), u) == BytesAfter(word_end(n, U32.add(i, 1)), Packed.set(t, i, w)) : String}) ->
    {BytesAfter(word_end(1n+n, i), u) == BytesAfter(word_end(1n+n, i), t) : String}:
  +end = word_end(1n+n, i)
  +eq = word_end_next(n, i, next_word(n, i, d, hd, room))
  +step = word_step(d, t, i, w, hd, Copy.head_lt(U32.to_nat(i), n, L.pow2(d), room), Model.triple(d, t, sh))
  +a = Nat.add(word_bytes(i), 4n)
  +b = Nat.mul(n, 4n)
  +same : {BytesAfter(end, u) == BytesAfter(end, Packed.set(t, i, w)) : String} =
    (%eq : {BytesAfter(_, u) == BytesAfter(_, Packed.set(t, i, w)) : String}; r)
  Equal.trans(String, BytesAfter(end, u), BytesAfter(end, Packed.set(t, i, w)), BytesAfter(end, t), same,
    (%Equal.sym(Nat, end, Nat.add(a, b), word_end_more(n, i)) : {BytesAfter(_, Packed.set(t, i, w)) == BytesAfter(_, t) : String};
      suffix(a, b, t, Packed.set(t, i, w), step)))

def next_room(+n: Nat, +d: Nat, +i: U32, +hd: N.lt(d, 31n), +room: N.le(Nat.add(U32.to_nat(i), 1n+n), L.pow2(d))) ->
    N.le(Nat.add(U32.to_nat(U32.add(i, 1)), n), L.pow2(d)):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), next_word(n, i, d, hd, room)) : N.le(Nat.add(_, n), L.pow2(d))
  Copy.succ_le(U32.to_nat(i), n, L.pow2(d), room)

def continue_word(+n: Nat, +d: Nat, +t: Tree.Tree<U32>, +u: Tree.Tree<U32>, +i: U32, +w: U32, +hd: N.lt(d, 31n),
    +room: N.le(Nat.add(U32.to_nat(i), 1n+n), L.pow2(d)), pair: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
    tail: Bound.shape(d, Packed.as_bits(Packed.set(t, i, w))) ->
      {BytesAfter(word_end(n, U32.add(i, 1)), u) == BytesAfter(word_end(n, U32.add(i, 1)), Packed.set(t, i, w)) : String}) ->
    {BytesAfter(word_end(1n+n, i), u) == BytesAfter(word_end(1n+n, i), t) : String}:
  (a, b) = pair
  after_word(n, d, t, u, i, w, hd, room, a, tail(Packed.set_shape(d, t, i, w, b)))

def words(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +i: U32, +w: U32, +hd: N.lt(d, 31n),
    +room: N.le(Nat.add(U32.to_nat(i), n), L.pow2(d)), sh: Bound.shape(d, Packed.as_bits(dst))) ->
    {BytesAfter(word_end(n, i), Packed.copy.words(n, src, dst, s, i, w)) == BytesAfter(word_end(n, i), dst) : String}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +set = Packed.set(dst, i, w)
      +rest = Packed.copy.words(p, src, set, U32.add(s, 1), U32.add(i, 1), Tree.read(U32, src, U32.add(s, 1)))
      continue_word(p, d, dst, rest, i, w, hd, room, Bound.shape_copy(d, Packed.as_bits(dst), sh),
        h => words(p, d, src, set, U32.add(s, 1), U32.add(i, 1), Tree.read(U32, src, U32.add(s, 1)), hd, next_room(p, d, i, hd, room), h))

def shifted(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lo: Nat, +hi: Nat, +prev: U32, +s: U32, +i: U32, +w: U32,
    +hd: N.lt(d, 31n), +room: N.le(Nat.add(U32.to_nat(i), n), L.pow2(d)), sh: Bound.shape(d, Packed.as_bits(dst))) ->
    {BytesAfter(word_end(n, i), Packed.copy.shift(n, src, dst, lo, hi, prev, s, i, w)) == BytesAfter(word_end(n, i), dst) : String}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +v = U32.or(U32.shrn(prev, lo), U32.shln(w, hi))
      +set = Packed.set(dst, i, v)
      +rest = Packed.copy.shift(p, src, set, lo, hi, w, U32.add(s, 1), U32.add(i, 1), Tree.read(U32, src, U32.add(s, 1)))
      continue_word(p, d, dst, rest, i, v, hd, room, Bound.shape_copy(d, Packed.as_bits(dst), sh),
        h => shifted(p, d, src, set, lo, hi, w, U32.add(s, 1), U32.add(i, 1), Tree.read(U32, src, U32.add(s, 1)), hd, next_room(p, d, i, hd, room), h))

def drop_update(k: Nat, s: String, +c: Char) -> {Lane.drop_s(1n+k, Ops.upd_s(s, k, c)) == Lane.drop_s(1n+k, s) : String}:
  match k s:
    case _ SNil{}: {==}
    case 0n SCon{first, tail}: {==}
    case 1n+p SCon{first, tail}: drop_update(p, tail, c)

def byte_step(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, sh: Bound.shape(d, Packed.as_bits(t)), +hd: N.lt(d, 31n),
    hi: N.lt(U32.to_nat(i), Nat.mul(L.pow2(d), 4n))) ->
    {BytesAfter(1n+U32.to_nat(i), Packed.poke(t, i, v)) == BytesAfter(1n+U32.to_nat(i), t) : String}:
  +k = U32.to_nat(i)
  +s = Model.bytes_of(t)
  +c : Char = Chr{B.b8(v)}
  %Equal.sym(String, Model.bytes_of(Packed.poke(t, i, v)), Ops.upd_s(s, k, c),
    Ops.poke_bytes(d, t, i, v, Model.triple(d, t, sh), hd, hi)) : {Lane.drop_s(1n+k, _) == Lane.drop_s(1n+k, s) : String}
  drop_update(k, s, c)

def byte_next(+n: Nat, +i: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)), h: N.lt(Nat.add(U32.to_nat(i), 1n+n), limit)) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+U32.to_nat(i), limit, L.pow2(32n), Copy.one_lt(U32.to_nat(i), n, limit, h), hu))

def byte_written(+n: Nat, +d: Nat, +t: Tree.Tree<U32>, +u: Tree.Tree<U32>, +i: U32, +v: U32, +hd: N.lt(d, 31n),
    hi: N.lt(U32.to_nat(i), Nat.mul(L.pow2(d), 4n)), pair: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
    next: Bound.shape(d, Packed.as_bits(Packed.poke(t, i, v))) ->
      {BytesAfter(Nat.add(1n+U32.to_nat(i), n), u) == BytesAfter(Nat.add(1n+U32.to_nat(i), n), Packed.poke(t, i, v)) : String}) ->
    {BytesAfter(Nat.add(U32.to_nat(i), 1n+n), u) == BytesAfter(Nat.add(U32.to_nat(i), 1n+n), t) : String}:
  (a, b) = pair
  +end = Nat.add(1n+U32.to_nat(i), n)
  +t1 = Packed.poke(t, i, v)
  %Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+n), end, N.add_succ(U32.to_nat(i), n)) : {BytesAfter(_, u) == BytesAfter(_, t) : String}
  Equal.trans(String, BytesAfter(end, u), BytesAfter(end, t1), BytesAfter(end, t),
    next(Packed.set_shape(d, t, U32.shrn(i, 2n),
      U32.or(U32.and(Tree.read(U32, t, U32.shrn(i, 2n)), U32.xor(U32.shln(255, B.shift(i)), 4294967295)), U32.shln(B.b8(v), B.shift(i))), a)),
    suffix(1n+U32.to_nat(i), n, t, t1, byte_step(d, t, i, v, b, hd, hi)))

def bytes(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +i: U32, +v: U32, +hd: N.lt(d, 31n),
    +room: N.le(Nat.add(U32.to_nat(i), n), Nat.mul(L.pow2(d), 4n)), +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +nowrap: N.lt(Nat.add(U32.to_nat(i), n), limit), sh: Bound.shape(d, Packed.as_bits(dst))) ->
    {BytesAfter(Nat.add(U32.to_nat(i), n), Packed.copy.go(n, src, dst, s, i, v)) == BytesAfter(Nat.add(U32.to_nat(i), n), dst) : String}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +st = U32.add(s, 1)
      +it = U32.add(i, 1)
      +a = U32.to_nat(i)
      +b = U32.to_nat(it)
      +t = Packed.poke(dst, i, v)
      +rest = Packed.copy.go(p, src, t, st, it, Packed.peek(src, st))
      +cap = Nat.mul(L.pow2(d), 4n)
      +e = byte_next(p, i, limit, hu, nowrap)
      +cd : N.le(Nat.add(b, p), cap) = (%Equal.sym(Nat, b, 1n+a, e) : N.le(Nat.add(_, p), cap); Copy.succ_le(a, p, cap, room))
      +ud : N.lt(Nat.add(b, p), limit) = (%Equal.sym(Nat, b, 1n+a, e) : N.lt(Nat.add(_, p), limit); Copy.succ_lt(a, p, limit, nowrap))
      byte_written(p, d, dst, rest, i, v, hd, Copy.head_lt(a, p, cap, room), Bound.shape_copy(d, Packed.as_bits(dst), sh),
        h => (%e : {BytesAfter(Nat.add(_, p), rest) == BytesAfter(Nat.add(_, p), t) : String};
          bytes(p, d, src, t, st, it, Packed.peek(src, st), hd, cd, limit, hu, ud, h)))

def tail_counts(+m: U32, +k: U32, ek: {U32.to_nat(k) == word_bytes(U32.shrn(m, 2n)) : Nat}) ->
    {Nat.add(U32.to_nat(k), U32.to_nat(U32.sub(m, k))) == U32.to_nat(m) : Nat}:
  +a = U32.to_nat(k)
  +b = U32.to_nat(m)
  +room : N.le(a, b) = (%Equal.sym(Nat, a, word_bytes(U32.shrn(m, 2n)), ek) : N.le(_, b); Packed.copied_words_cover(m))
  %Equal.sym(Nat, U32.to_nat(U32.sub(m, k)), Nat.sub(b, a), L.u32_sub_nat(m, k, room)) :
    {Nat.add(a, _) == b : Nat}
  N.add_sub_of_le(a, b, room)

def tail_copy(+d: Nat, +m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +mid: Tree.Tree<U32>, +s: U32, +limit: Nat,
    +hd: N.lt(d, 31n), +hu: N.le(limit, L.pow2(32n)), +room: N.le(U32.to_nat(m), Nat.mul(L.pow2(d), 4n)),
    +nowrap: N.lt(U32.to_nat(m), limit), sh: Bound.shape(d, Packed.as_bits(mid)),
    padded: {BytesAfter(word_bytes(U32.shrn(m, 2n)), mid) == BytesAfter(word_bytes(U32.shrn(m, 2n)), dst) : String}) ->
    {BytesAfter(U32.to_nat(m), Packed.copy.bytes(U32.sub(m, U32.mul(U32.shrn(m, 2n), 4)), src, mid,
      U32.add(s, U32.mul(U32.shrn(m, 2n), 4)), U32.add(0, U32.mul(U32.shrn(m, 2n), 4)))) == BytesAfter(U32.to_nat(m), dst) : String}:
  +k = U32.mul(U32.shrn(m, 2n), 4)
  +c = U32.sub(m, k)
  +a = U32.to_nat(k)
  +r = U32.to_nat(c)
  +mn = U32.to_nat(m)
  +from = U32.add(s, k)
  +ek = Packed.copied_block_nat(m, limit, nowrap, hu)
  +cap = Nat.mul(L.pow2(d), 4n)
  +sum = tail_counts(m, k, ek)
  +hk : N.le(a, mn) = (%Equal.sym(Nat, a, word_bytes(U32.shrn(m, 2n)), ek) : N.le(_, mn); Packed.copied_words_cover(m))
  +hka = N.lt_of_le_of_lt(a, mn, limit, hk, nowrap)
  %Equal.sym(U32, U32.add(0, k), k, Packed.zero_add(k, limit, hka, hu)) :
    {BytesAfter(mn, Packed.copy.bytes(c, src, mid, from, _)) == BytesAfter(mn, dst) : String}
  %sum : {BytesAfter(_, Packed.copy.bytes(c, src, mid, from, k)) == BytesAfter(_, dst) : String}
  Equal.trans(String, BytesAfter(Nat.add(a, r), Packed.copy.bytes(c, src, mid, from, k)), BytesAfter(Nat.add(a, r), mid), BytesAfter(Nat.add(a, r), dst),
    bytes(r, d, src, mid, from, k, Packed.peek(src, from), hd,
      (%Equal.sym(Nat, Nat.add(a, r), mn, sum) : N.le(_, cap); room), limit, hu,
      (%Equal.sym(Nat, Nat.add(a, r), mn, sum) : N.lt(_, limit); nowrap), sh),
    suffix(a, r, dst, mid, (%Equal.sym(Nat, a, word_bytes(U32.shrn(m, 2n)), ek) : {BytesAfter(_, mid) == BytesAfter(_, dst) : String}; padded)))

def word_room(+m: U32, +d: Nat, room: N.le(U32.to_nat(m), Nat.mul(L.pow2(d), 4n))) -> N.le(U32.to_nat(U32.shrn(m, 2n)), L.pow2(d)):
  +w = U32.shrn(m, 2n)
  Copy.le_div4(U32.to_nat(w), L.pow2(d), N.le_trans(word_bytes(w), U32.to_nat(m), Nat.mul(L.pow2(d), 4n), Packed.copied_words_cover(m), room))

def aligned_suffix(sa: Bool, +m: U32, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +limit: Nat,
    +hd: N.lt(d, 31n), +hu: N.le(limit, L.pow2(32n)), +room: N.le(U32.to_nat(m), Nat.mul(L.pow2(d), 4n)),
    +nowrap: N.lt(U32.to_nat(m), limit), sh: Bound.shape(d, Packed.as_bits(dst)) & Bound.shape(d, Packed.as_bits(dst))) ->
    {BytesAfter(U32.to_nat(m), Packed.copy.pick(sa, m, src, dst, s, 0)) == BytesAfter(U32.to_nat(m), dst) : String}:
  match sa:
    case True{}:
      (a, b) = sh
      +q = U32.to_nat(U32.shrn(m, 2n))
      +sk = U32.shrn(s, 2n)
      +v = Tree.read(U32, src, sk)
      +t = Packed.copy.words(q, src, dst, sk, 0, v)
      tail_copy(d, m, src, dst, t, s, limit, hd, hu, room, nowrap,
        Packed.copy.words_shape(q, d, src, dst, sk, 0, v, a), words(q, d, src, dst, sk, 0, v, hd, word_room(m, d, room), b))
    case False{}:
      (a, b) = sh
      +w = U32.shrn(m, 2n)
      +q = U32.to_nat(w)
      +sk = U32.shrn(s, 2n)
      +lo = U32.mul(U32.and(s, 3), 8)
      +l = U32.to_nat(lo)
      +h = U32.to_nat(U32.sub(32, lo))
      +prev = Tree.read(U32, src, sk)
      +next = U32.add(sk, 1)
      +v = Tree.read(U32, src, next)
      +t = Packed.copy.shift.at(w, lo, sk, 0, src, dst)
      tail_copy(d, m, src, dst, t, s, limit, hd, hu, room, nowrap,
        Packed.copy.shift_shape(q, d, src, dst, l, h, prev, next, 0, v, a),
        shifted(q, d, src, dst, l, h, prev, next, 0, v, hd, word_room(m, d, room), b))

# Slice copies into fresh storage. Only the destination must have a valid
# tree shape: padding is independent of the representation of the source.
def slice_canonical(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +headroom: N.lt(Nat.add(U32.to_nat(Slice.slice_count(start, n, len)), 3n), limit)) ->
    {B.canonical(B.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}) == True{} : Bool}:
  +s = Slice.slice_start(start, len)
  +m = Slice.slice_count(start, n, len)
  +mn = U32.to_nat(m)
  +d = B.depth(B.words(m))
  +dst = Packed.fresh(d)
  +out = Slice.slice_tree(start, n, len, t)
  +hd = Reverse.depth_of(m, limit, headroom, hu)
  +room = Reverse.cap_of(m, limit, headroom, hu)
  +h = N.lt_of_le_of_lt(mn, Nat.add(mn, 3n), limit, N.le_add_right(mn, 3n), headroom)
  +eq = aligned_suffix(U32.is_eq(U32.and(s, 3), 0), m, d, t, dst, s, limit, hd, hu, room, h,
    Bound.shape_copy(d, Packed.as_bits(dst), Packed.fresh_shape(d)))
  Reverse.canonical_tree(m, out, limit, headroom, hu, Packed.copy_shape(d, m, t, dst, s, 0, Packed.fresh_shape(d)),
    (%Equal.sym(String, BytesAfter(mn, out), BytesAfter(mn, dst), eq) : Lane.Zero(_); Pad.zero_drop(mn, Model.bytes_of(dst), Pad.zero_fresh(d))))
