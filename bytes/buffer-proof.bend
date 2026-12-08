# slice, append and concat on canonical buffers, through the copy model.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ./copy-model.bend as Copy
import ./LAWS.bend as Laws
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def drop_nil(n: Nat) -> {Lane.drop_s(n, SNil{}) == SNil{} : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def take_bridge(s: String, +n: Nat) -> {String.take(s, n) == Model.take_s(n, s) : String}:
  match s n:
    case SNil{} _:
      Equal.sym(String, Model.take_s(n, SNil{}), SNil{}, Copy.take_nil(n))
    case SCon{c, t} 0n:
      {==}
    case SCon{+c, +t} 1n+p:
      Equal.cong(String, String, r => SCon{c, r}, String.take(t, p), Model.take_s(p, t), take_bridge(t, p))

def drop_bridge(s: String, +n: Nat) -> {String.drop(s, n) == Lane.drop_s(n, s) : String}:
  match s n:
    case SNil{} _:
      Equal.sym(String, Lane.drop_s(n, SNil{}), SNil{}, drop_nil(n))
    case SCon{c, t} 0n:
      {==}
    case SCon{c, +t} 1n+p:
      drop_bridge(t, p)

def take_take(b: Nat, +l: Nat, +s: String, h: MNat.le(b, l)) -> {Model.take_s(b, Model.take_s(l, s)) == Model.take_s(b, s) : String}:
  match b l s:
    case 0n _ _:
      {==}
    case 1n+p 0n _:
      Empty.absurd({Model.take_s(1n+p, Model.take_s(0n, s)) == Model.take_s(1n+p, s) : String}, MBool.false_ne_true()(h))
    case 1n+p 1n+q SNil{}:
      {==}
    case 1n+p 1n+q SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, Model.take_s(p, Model.take_s(q, t)), Model.take_s(p, t), take_take(p, q, t, h))

# Reading a window inside the first l bytes reads the same bytes as reading the whole string.
def window_prefix(a: Nat, +b: Nat, +l: Nat, +s: String, h: MNat.le(Nat.add(a, b), l)) -> {Model.take_s(b, Lane.drop_s(a, Model.take_s(l, s))) == Model.take_s(b, Lane.drop_s(a, s)) : String}:
  match a l s:
    case 0n _ _:
      take_take(b, l, s, h)
    case 1n+p 0n _:
      Empty.absurd({Model.take_s(b, Lane.drop_s(1n+p, Model.take_s(0n, s))) == Model.take_s(b, Lane.drop_s(1n+p, s)) : String}, MBool.false_ne_true()(h))
    case 1n+p 1n+q SNil{}:
      {==}
    case 1n+p 1n+q SCon{c, +t}:
      window_prefix(p, b, q, t, h)

def lt_zero_false.pick(c: Bool, +n: U32, e: {U32.is_lt(n, 0) == c : Bool}) -> {U32.to_nat(Bool.pick(U32, c, n, 0)) == 0n : Nat}:
  match c:
    case True{}:
      Empty.absurd({U32.to_nat(n) == 0n : Nat}, MNat.lt_zero(U32.to_nat(n))(Bound.u32_lt_bound(n, 0, e)))
    case False{}:
      {==}

def min_zero(+n: U32) -> {U32.to_nat(U32.min(n, 0)) == 0n : Nat}:
  %Equal.sym(U32, U32.min(n, 0), Bool.pick(U32, U32.is_lt(n, 0), n, 0), Lane.min_pick(n, 0)) : {U32.to_nat(_) == 0n : Nat}
  lt_zero_false.pick(U32.is_lt(n, 0), n, {==})

def window_bridge(+p: String, +a: Nat, +b: Nat) -> {String.take(String.drop(p, a), b) == Model.take_s(b, Lane.drop_s(a, p)) : String}:
  Equal.trans(String, String.take(String.drop(p, a), b), String.take(Lane.drop_s(a, p), b), Model.take_s(b, Lane.drop_s(a, p)), Equal.cong(String, String, z => String.take(z, b), String.drop(p, a), Lane.drop_s(a, p), drop_bridge(p, a)), take_bridge(Lane.drop_s(a, p), b))

# The clamped window slice copies is String.take(String.drop(s, start), n) of a string of length len.
def clamp_in(c: Bool, +p: String, +len: U32, +start: U32, +n: U32, +el: {String.length(p) == U32.to_nat(len) : Nat}, +hs: MNat.le(U32.to_nat(start), U32.to_nat(len)), +e: {U32.is_lt(n, U32.sub(len, start)) == c : Bool}) -> {Model.take_s(U32.to_nat(U32.min(n, U32.sub(len, start))), Lane.drop_s(U32.to_nat(start), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}:
  match c:
    case True{}:
      +d = Lane.drop_s(U32.to_nat(start), p)
      +eb = window_bridge(p, U32.to_nat(start), U32.to_nat(n))
      %Equal.sym(U32, U32.min(n, U32.sub(len, start)), n, Model.min_true(n, U32.sub(len, start), e)) : {Model.take_s(U32.to_nat(_), d) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      Equal.sym(String, String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)), Model.take_s(U32.to_nat(n), d), eb)
    case False{}:
      +d = Lane.drop_s(U32.to_nat(start), p)
      +eb = window_bridge(p, U32.to_nat(start), U32.to_nat(n))
      +ed : {String.length(d) == U32.to_nat(U32.sub(len, start)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat(U32.sub(len, start)), Nat.sub(U32.to_nat(len), U32.to_nat(start)), Lemmas.u32_sub_nat(len, start, hs)) : {String.length(d) == _ : Nat}
        %el : {String.length(d) == Nat.sub(_, U32.to_nat(start)) : Nat}
        Model.length_drop(U32.to_nat(start), p))
      +ge : MNat.le(String.length(d), U32.to_nat(n)) = (%Equal.sym(Nat, String.length(d), U32.to_nat(U32.sub(len, start)), ed) : MNat.le(_, U32.to_nat(n)); Bound.u32_ge_bound(n, U32.sub(len, start), e))
      %Equal.sym(U32, U32.min(n, U32.sub(len, start)), U32.sub(len, start), Model.min_false(n, U32.sub(len, start), e)) : {Model.take_s(U32.to_nat(_), d) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      %ed : {Model.take_s(_, d) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      %Equal.sym(String, Model.take_s(String.length(d), d), d, Model.take_past(String.length(d), d, MNat.le_refl(String.length(d)))) : {_ == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      Equal.sym(String, String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)), d, Equal.trans(String, String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)), Model.take_s(U32.to_nat(n), d), d, eb, Model.take_past(U32.to_nat(n), d, ge)))

def clamp(c: Bool, +p: String, +len: U32, +start: U32, +n: U32, +el: {String.length(p) == U32.to_nat(len) : Nat}, +e: {U32.is_lt(start, len) == c : Bool}) -> {Model.take_s(U32.to_nat(U32.min(n, U32.sub(len, U32.min(start, len)))), Lane.drop_s(U32.to_nat(U32.min(start, len)), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.min(start, len), start, Model.min_true(start, len, e)) : {Model.take_s(U32.to_nat(U32.min(n, U32.sub(len, _))), Lane.drop_s(U32.to_nat(_), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      clamp_in(U32.is_lt(n, U32.sub(len, start)), p, len, start, n, el, MNat.le_of_lt(U32.to_nat(start), U32.to_nat(len), Bound.u32_lt_bound(start, len, e)), {==})
    case False{}:
      +ge : MNat.le(String.length(p), U32.to_nat(start)) = (%Equal.sym(Nat, String.length(p), U32.to_nat(len), el) : MNat.le(_, U32.to_nat(start)); Bound.u32_ge_bound(start, len, e))
      %Equal.sym(U32, U32.min(start, len), len, Model.min_false(start, len, e)) : {Model.take_s(U32.to_nat(U32.min(n, U32.sub(len, _))), Lane.drop_s(U32.to_nat(_), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      %Equal.sym(U32, U32.sub(len, len), 0, Model.sub_self(len)) : {Model.take_s(U32.to_nat(U32.min(n, _)), Lane.drop_s(U32.to_nat(len), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      %Equal.sym(Nat, U32.to_nat(U32.min(n, 0)), 0n, min_zero(n)) : {Model.take_s(_, Lane.drop_s(U32.to_nat(len), p)) == String.take(String.drop(p, U32.to_nat(start)), U32.to_nat(n)) : String}
      %Equal.sym(String, String.drop(p, U32.to_nat(start)), Lane.drop_s(U32.to_nat(start), p), drop_bridge(p, U32.to_nat(start))) : {SNil{} == String.take(_, U32.to_nat(n)) : String}
      %Equal.sym(String, Lane.drop_s(U32.to_nat(start), p), SNil{}, Lane.drop_past(U32.to_nat(start), p, ge)) : {SNil{} == String.take(_, U32.to_nat(n)) : String}
      {==}

def min_le.pick(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}) -> MNat.le(U32.to_nat(Bool.pick(U32, c, a, b)), U32.to_nat(b)):
  match c:
    case True{}:
      MNat.le_of_lt(U32.to_nat(a), U32.to_nat(b), Bound.u32_lt_bound(a, b, e))
    case False{}:
      MNat.le_refl(U32.to_nat(b))

def min_le(+a: U32, +b: U32) -> MNat.le(U32.to_nat(U32.min(a, b)), U32.to_nat(b)):
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), Lane.min_pick(a, b)) : MNat.le(U32.to_nat(_), U32.to_nat(b))
  min_le.pick(U32.is_lt(a, b), a, b, {==})

def slice_start(+start: U32, +len: U32) -> U32:
  U32.min(start, len)

def slice_count(+start: U32, +n: U32, +len: U32) -> U32:
  U32.min(n, U32.sub(len, U32.min(start, len)))

def slice_tree(+start: U32, +n: U32, +len: U32, +t: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +m = slice_count(start, n, len)
  Packed.copy(m, t, Packed.fresh(Bytes.depth(Bytes.words(m))), slice_start(start, len), 0)

def slice_bridge(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32) -> {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{slice_count(start, n, len), Tree.reify(U32, slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}:
  +s1 = slice_start(start, len)
  +m = slice_count(start, n, len)
  +z = Packed.fresh(Bytes.depth(Bytes.words(m)))
  %Packed.fresh_bridge(Bytes.depth(Bytes.words(m))) : {Bytes.slice.fin(len, m, Bytes.copy(m, Tree.reify(U32, t), _, s1, 0)) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{m, Tree.reify(U32, slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(m, Tree.reify(U32, t), Tree.reify(U32, z), s1, 0), (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(m, t, z, s1, 0))), Packed.copy_bridge(m, t, z, s1, 0)) : {Bytes.slice.fin(len, m, _) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{m, Tree.reify(U32, slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}
  {==}

# The copied window and the zero padding after it, as one lane string.
def slice_lanes(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(slice_tree(start, n, len, t)) == Model.take_s(U32.to_nat(slice_count(start, n, len)), Lane.drop_s(U32.to_nat(slice_start(start, len)), Model.bytes_of(t))) ++ Lane.drop_s(U32.to_nat(slice_count(start, n, len)), Model.bytes_of(Packed.fresh(Bytes.depth(Bytes.words(slice_count(start, n, len)))))) : String}:
  +dl = Bytes.depth(Bytes.words(len))
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, t), len), h)
  +s1 = slice_start(start, len)
  +m = slice_count(start, n, len)
  +dm = Bytes.depth(Bytes.words(m))
  +z = Packed.fresh(dm)
  +tt = Model.bytes_of(t)
  +ln = U32.to_nat(len)
  +sn = U32.to_nat(s1)
  +mn = U32.to_nat(m)
  +cap = Nat.mul(Lemmas.pow2(dl), 4n)
  +hs1 = min_le(start, len)
  +hm : MNat.le(mn, Nat.sub(ln, sn)) = (%Lemmas.u32_sub_nat(len, s1, hs1) : MNat.le(mn, _); min_le(n, U32.sub(len, s1)))
  +sm : MNat.le(Nat.add(sn, mn), ln) = (%MNat.add_sub_of_le(sn, ln, hs1) : MNat.le(Nat.add(sn, mn), _); MNat.add_le_add_left(mn, Nat.sub(ln, sn), sn, hm))
  +hmn = MNat.le_trans(mn, Nat.add(sn, mn), ln, MNat.le_add_left(mn, sn), sm)
  +hnm : MNat.lt(Nat.add(mn, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(mn, 3n), Nat.add(ln, 3n), limit, MNat.add_le_add_right(mn, ln, 3n, hmn), hn)
  +cs = MNat.le_trans(Nat.add(sn, mn), ln, cap, sm, Reverse.cap_of(len, limit, hn, hu))
  +lnl = MNat.lt_of_le_of_lt(ln, Nat.add(ln, 3n), limit, MNat.le_add_right(ln, 3n), hn)
  +us = MNat.lt_of_le_of_lt(Nat.add(sn, mn), ln, limit, sm, lnl)
  +ud = MNat.lt_of_le_of_lt(mn, ln, limit, hmn, lnl)
  +cm = Copy.copy_model(m, dl, dm, t, z, s1, 0, Reverse.shape_of_canon(dl, t, len, hc), Packed.fresh_shape(dm), Reverse.depth_of(len, limit, hn, hu), Reverse.depth_of(m, limit, hnm, hu), cs, Reverse.cap_of(m, limit, hnm, hu), limit, hu, us, ud)
  +x = Model.take_s(mn, Lane.drop_s(sn, tt))
  +hx : MNat.le(mn, String.length(Lane.drop_s(sn, tt))) = (
    %Equal.sym(Nat, String.length(Lane.drop_s(sn, tt)), Nat.sub(String.length(tt), sn), Model.length_drop(sn, tt)) : MNat.le(mn, _)
    %Equal.sym(Nat, String.length(tt), cap, Model.len_bytes(dl, t, Reverse.shape_of_canon(dl, t, len, hc))) : MNat.le(mn, Nat.sub(_, sn))
    Copy.le_sub_of_add_le(sn, mn, cap, cs))
  +lx = Model.length_take(mn, Lane.drop_s(sn, tt), hx)
  Equal.trans(String, Model.bytes_of(slice_tree(start, n, len, t)), x ++ Lane.drop_s(String.length(x), Model.bytes_of(z)), x ++ Lane.drop_s(mn, Model.bytes_of(z)), cm,
    Equal.cong(Nat, String, k => x ++ Lane.drop_s(k, Model.bytes_of(z)), String.length(x), mn, lx))

def slice_str.tree(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.Bytes{slice_count(start, n, len), Tree.reify(U32, slice_tree(start, n, len, t))}) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  +dl = Bytes.depth(Bytes.words(len))
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, t), len), h)
  +s1 = slice_start(start, len)
  +m = slice_count(start, n, len)
  +dm = Bytes.depth(Bytes.words(m))
  +c = slice_tree(start, n, len, t)
  +tt = Model.bytes_of(t)
  +ln = U32.to_nat(len)
  +sn = U32.to_nat(s1)
  +mn = U32.to_nat(m)
  +cap = Nat.mul(Lemmas.pow2(dl), 4n)
  +hs1 = min_le(start, len)
  +hm : MNat.le(mn, Nat.sub(ln, sn)) = (%Lemmas.u32_sub_nat(len, s1, hs1) : MNat.le(mn, _); min_le(n, U32.sub(len, s1)))
  +sm : MNat.le(Nat.add(sn, mn), ln) = (%MNat.add_sub_of_le(sn, ln, hs1) : MNat.le(Nat.add(sn, mn), _); MNat.add_le_add_left(mn, Nat.sub(ln, sn), sn, hm))
  +hmn = MNat.le_trans(mn, Nat.add(sn, mn), ln, MNat.le_add_left(mn, sn), sm)
  +hnm : MNat.lt(Nat.add(mn, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(mn, 3n), Nat.add(ln, 3n), limit, MNat.add_le_add_right(mn, ln, 3n, hmn), hn)
  +cs = MNat.le_trans(Nat.add(sn, mn), ln, cap, sm, Reverse.cap_of(len, limit, hn, hu))
  +x = Model.take_s(mn, Lane.drop_s(sn, tt))
  +rest = Lane.drop_s(mn, Model.bytes_of(Packed.fresh(dm)))
  +hx : MNat.le(mn, String.length(Lane.drop_s(sn, tt))) = (
    %Equal.sym(Nat, String.length(Lane.drop_s(sn, tt)), Nat.sub(String.length(tt), sn), Model.length_drop(sn, tt)) : MNat.le(mn, _)
    %Equal.sym(Nat, String.length(tt), cap, Model.len_bytes(dl, t, Reverse.shape_of_canon(dl, t, len, hc))) : MNat.le(mn, Nat.sub(_, sn))
    Copy.le_sub_of_add_le(sn, mn, cap, cs))
  +lx = Model.length_take(mn, Lane.drop_s(sn, tt), hx)
  +hlt : MNat.le(ln, String.length(tt)) = (%Equal.sym(Nat, String.length(tt), cap, Model.len_bytes(dl, t, Reverse.shape_of_canon(dl, t, len, hc))) : MNat.le(ln, _); Reverse.cap_of(len, limit, hn, hu))
  +pre = Model.take_s(ln, tt)
  +e1 = Ops.str_tree(m, c, Packed.copy_shape(dm, m, t, Packed.fresh(dm), s1, 0, Packed.fresh_shape(dm)), limit, hnm, hu)
  +e2 = slice_lanes(len, t, start, n, h, limit, hn, hu)
  +e3 : {Model.take_s(mn, x ++ rest) == x : String} = Equal.trans(String, Model.take_s(mn, x ++ rest), Model.take_s(String.length(x), x ++ rest), x, Equal.cong(Nat, String, k => Model.take_s(k, x ++ rest), mn, String.length(x), Equal.sym(Nat, String.length(x), mn, lx)), Model.take_append_len(x, rest))
  +e4 : {x == Model.take_s(mn, Lane.drop_s(sn, pre)) : String} = Equal.sym(String, Model.take_s(mn, Lane.drop_s(sn, pre)), x, window_prefix(sn, mn, ln, tt, sm))
  +e5 = clamp(U32.is_lt(start, len), pre, len, start, n, Model.length_take(ln, tt, hlt), {==})
  +e6 = Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), pre, Ops.str_tree(len, t, Reverse.shape_of_canon(dl, t, len, hc), limit, hn, hu))
  Equal.trans(String, Bytes.to_string(Bytes.Bytes{m, Tree.reify(U32, c)}), Model.take_s(mn, Model.bytes_of(c)), String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)), e1,
    Equal.trans(String, Model.take_s(mn, Model.bytes_of(c)), Model.take_s(mn, x ++ rest), String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)), Equal.cong(String, String, k => Model.take_s(mn, k), Model.bytes_of(c), x ++ rest, e2),
      Equal.trans(String, Model.take_s(mn, x ++ rest), x, String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)), e3,
        Equal.trans(String, x, Model.take_s(mn, Lane.drop_s(sn, pre)), String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)), e4,
          Equal.trans(String, Model.take_s(mn, Lane.drop_s(sn, pre)), String.take(String.drop(pre, U32.to_nat(start)), U32.to_nat(n)), String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)), e5,
            Equal.cong(String, String, k => String.take(String.drop(k, U32.to_nat(start)), U32.to_nat(n)), pre, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), e6))))))

def slice_canonical.tree(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.Bytes{slice_count(start, n, len), Tree.reify(U32, slice_tree(start, n, len, t))}) == True{} : Bool}:
  +s1 = slice_start(start, len)
  +m = slice_count(start, n, len)
  +dm = Bytes.depth(Bytes.words(m))
  +c = slice_tree(start, n, len, t)
  +tt = Model.bytes_of(t)
  +ln = U32.to_nat(len)
  +sn = U32.to_nat(s1)
  +mn = U32.to_nat(m)
  +hs1 = min_le(start, len)
  +hm : MNat.le(mn, Nat.sub(ln, sn)) = (%Lemmas.u32_sub_nat(len, s1, hs1) : MNat.le(mn, _); min_le(n, U32.sub(len, s1)))
  +sm : MNat.le(Nat.add(sn, mn), ln) = (%MNat.add_sub_of_le(sn, ln, hs1) : MNat.le(Nat.add(sn, mn), _); MNat.add_le_add_left(mn, Nat.sub(ln, sn), sn, hm))
  +hmn = MNat.le_trans(mn, Nat.add(sn, mn), ln, MNat.le_add_left(mn, sn), sm)
  +hnm : MNat.lt(Nat.add(mn, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(mn, 3n), Nat.add(ln, 3n), limit, MNat.add_le_add_right(mn, ln, 3n, hmn), hn)
  +x = Model.take_s(mn, Lane.drop_s(sn, tt))
  +rest = Lane.drop_s(mn, Model.bytes_of(Packed.fresh(dm)))
  +e2 = slice_lanes(len, t, start, n, h, limit, hn, hu)
  +dl = Bytes.depth(Bytes.words(len))
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, t), len), h)
  +cap = Nat.mul(Lemmas.pow2(dl), 4n)
  +cs = MNat.le_trans(Nat.add(sn, mn), ln, cap, sm, Reverse.cap_of(len, limit, hn, hu))
  +hx : MNat.le(mn, String.length(Lane.drop_s(sn, tt))) = (
    %Equal.sym(Nat, String.length(Lane.drop_s(sn, tt)), Nat.sub(String.length(tt), sn), Model.length_drop(sn, tt)) : MNat.le(mn, _)
    %Equal.sym(Nat, String.length(tt), cap, Model.len_bytes(dl, t, Reverse.shape_of_canon(dl, t, len, hc))) : MNat.le(mn, Nat.sub(_, sn))
    Copy.le_sub_of_add_le(sn, mn, cap, cs))
  +lx = Model.length_take(mn, Lane.drop_s(sn, tt), hx)
  +eq : {Lane.drop_s(mn, Model.bytes_of(c)) == rest : String} = Equal.trans(String, Lane.drop_s(mn, Model.bytes_of(c)), Lane.drop_s(mn, x ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(mn, k), Model.bytes_of(c), x ++ rest, e2),
    Equal.trans(String, Lane.drop_s(mn, x ++ rest), Lane.drop_s(String.length(x), x ++ rest), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, x ++ rest), mn, String.length(x), Equal.sym(Nat, String.length(x), mn, lx)), Model.drop_append_len(x, rest)))
  z : Lane.Zero(Lane.drop_s(mn, Model.bytes_of(c))) = Ops.zero_rw(Lane.drop_s(mn, Model.bytes_of(c)), rest, eq, Pad.zero_drop(mn, Model.bytes_of(Packed.fresh(dm)), Pad.zero_fresh(dm)))
  Reverse.canonical_tree(m, c, limit, hnm, hu, Packed.copy_shape(dm, m, t, Packed.fresh(dm), s1, 0, Packed.fresh_shape(dm)), z)

def slice_model.tree(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{slice_count(start, n, len), Tree.reify(U32, slice_tree(start, n, len, t))}), slice_bridge(len, t, start, n)) : {Laws.right(_) == String.take(String.drop(Laws.str(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}
  slice_str.tree(len, t, start, n, h, limit, hn, hu)

def slice_canonical.tree2(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n))) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{slice_count(start, n, len), Tree.reify(U32, slice_tree(start, n, len, t))}), slice_bridge(len, t, start, n)) : {Bytes.canonical(Laws.rightb(_)) == True{} : Bool}
  slice_canonical.tree(len, t, start, n, h, limit, hn, hu)

def slice_model.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_model.tree(len, t, start, n, ht, limit, hn, hu)
      %et : {Laws.right(Bytes.slice(Bytes.Bytes{len, _}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, _}), U32.to_nat(start)), U32.to_nat(n)) : String}
      proof

# slice copies the window String.take(String.drop(s, start), n) of a canonical buffer's bytes.
def slice_model(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  slice_model.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

def slice_canonical.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_canonical.tree2(len, t, start, n, ht, limit, hn, hu)
      %et : {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, _}, start, n))) == True{} : Bool}
      proof

# slice of a canonical buffer is canonical.
def slice_canonical(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  slice_canonical.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

# Depth is the fewest levels that hold w words.
def pow2_lt_inv.pick(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(a, b) == c : Bool}, h: MNat.lt(Lemmas.pow2(a), Lemmas.pow2(b))) -> MNat.lt(a, b):
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd(MNat.lt(a, b), MNat.lt_irrefl(Lemmas.pow2(a))(MNat.lt_of_lt_of_le(Lemmas.pow2(a), Lemmas.pow2(b), Lemmas.pow2(a), h, Packed.pow2_le(b, a, MNat.le_of_not_lt(a, b, e)))))

def depth_min(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32, +e: Nat, +power: Nat, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n)), +hcap: {U32.to_nat(cap) == Lemmas.pow2(d) : Nat}, +emore: {U32.is_lt(cap, w) == more : Bool}, +hw: MNat.le(U32.to_nat(w), Lemmas.pow2(e)), +hde: MNat.le(d, e), +he: MNat.le(e, 30n)) -> MNat.le(Bytes.depth.go(f, more, w, d, cap), e):
  match f more:
    case 0n _:
      hde
    case 1n+p False{}:
      hde
    case 1n+ +p True{}:
      +lt1 : MNat.lt(Lemmas.pow2(d), Lemmas.pow2(e)) = MNat.lt_of_lt_of_le(Lemmas.pow2(d), U32.to_nat(w), Lemmas.pow2(e), (%hcap : MNat.lt(_, U32.to_nat(w)); Bound.u32_lt_bound(cap, w, emore)), hw)
      +hlt = pow2_lt_inv.pick(Nat.is_lt(d, e), d, e, {==}, lt1)
      +hd1 : MNat.le(1n+d, e) = MNat.succ_le_of_lt(d, e, hlt)
      +p32 : MNat.lt(Lemmas.pow2(1n+d), power) = MNat.lt_of_le_of_lt(Lemmas.pow2(1n+d), Lemmas.pow2(30n), power, Packed.pow2_le(1n+d, 30n, MNat.le_trans(1n+d, e, 30n, hd1, he)), h30)
      +hc = Packed.cap_double(cap, 2, Lemmas.pow2(d), power, hcap, {==}, p32, hpow)
      depth_min(p, U32.is_lt(U32.mul(cap, 2), w), w, 1n+d, U32.mul(cap, 2), e, power, h30, hpow, hc, {==}, hw, hd1, he)

# Keep 2^32 opaque: https://github.com/bendlang/bend/issues/1071.
def words_cap.at(+n: U32, +limit: Nat, +power: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hl: MNat.le(limit, power), +ep: {Nat.mul(Lemmas.pow2(30n), 4n) == power : Nat}, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))):
  +ew = Packed.words_nat(n, limit, hn, MNat.le_trans(limit, power, Lemmas.pow2(32n), hl, hpow))
  +h4 : MNat.le(Nat.add(U32.to_nat(n), 3n), Nat.mul(Lemmas.pow2(30n), 4n)) = (%Equal.sym(Nat, Nat.mul(Lemmas.pow2(30n), 4n), power, ep) : MNat.le(Nat.add(U32.to_nat(n), 3n), _); MNat.le_of_lt(Nat.add(U32.to_nat(n), 3n), power, MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(n), 3n), limit, power, hn, hl)))
  +hw : MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(30n)) = (%Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), ew) : MNat.le(_, Lemmas.pow2(30n)); Packed.rounded_ceiling(U32.to_nat(n), Lemmas.pow2(30n), h4))
  Ops.fst(MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))), MNat.le(Bytes.depth(Bytes.words(n)), 30n), Packed.depth_actual(Bytes.words(n), 30n, 2n, power, {==}, hw, h30, hpow))

def words_cap(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))):
  words_cap.at(n, limit, Lemmas.pow2(32n), hn, hu, Packed.pow2_four(30n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)))

def depth30(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(Bytes.depth(Bytes.words(n)), 30n):
  Ops.snd(MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)), MNat.le(Bytes.depth(Bytes.words(n)), 30n), Packed.alloc_capacity(n, limit, hn, hu))

# When a buffer has room for n bytes, n bytes need the same depth.
def depth_room(+la: U32, +n: U32, +limit: Nat, +hla: MNat.lt(Nat.add(U32.to_nat(la), 3n), limit), +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(la), U32.to_nat(n)), +room: {Bytes.room(la, n) == True{} : Bool}) -> {Bytes.depth(Bytes.words(n)) == Bytes.depth(Bytes.words(la)) : Nat}:
  +dla = Bytes.depth(Bytes.words(la))
  +dn = Bytes.depth(Bytes.words(n))
  +hela = depth30(la, limit, hla, hu)
  +hen = depth30(n, limit, hn, hu)
  +hr : MNat.le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))) = Equal.trans(Bool, Nat.is_le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))), U32.is_le(Bytes.words(n), U32.shln(1, dla)), True{}, Equal.sym(Bool, U32.is_le(Bytes.words(n), U32.shln(1, dla)), Nat.is_le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))), Lemmas.u32_is_le_nat(Bytes.words(n), U32.shln(1, dla))), room)
  +hwn : MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(dla)) = (%Field.shln_one_nat(dla, MNat.lt_of_le_of_lt(dla, 30n, 32n, hela, {==})) : MNat.le(U32.to_nat(Bytes.words(n)), _); hr)
  +a = depth_min(32n, U32.is_lt(1, Bytes.words(n)), Bytes.words(n), 0n, 1, dla, Lemmas.pow2(32n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)), {==}, {==}, hwn, MNat.zero_le(dla), hela)
  +ewa = Packed.words_nat(la, limit, hla, hu)
  +ewn = Packed.words_nat(n, limit, hn, hu)
  +hww : MNat.le(U32.to_nat(Bytes.words(la)), U32.to_nat(Bytes.words(n))) = (
    %Equal.sym(Nat, U32.to_nat(Bytes.words(la)), Nat.div(Nat.add(U32.to_nat(la), 3n), 4n), ewa) : MNat.le(_, U32.to_nat(Bytes.words(n)))
    %Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), ewn) : MNat.le(Nat.div(Nat.add(U32.to_nat(la), 3n), 4n), _)
    MNat.div_le_div(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), 3n, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle)))
  +b = depth_min(32n, U32.is_lt(1, Bytes.words(la)), Bytes.words(la), 0n, 1, dn, Lemmas.pow2(32n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)), {==}, {==}, MNat.le_trans(U32.to_nat(Bytes.words(la)), U32.to_nat(Bytes.words(n)), Lemmas.pow2(dn), hww, words_cap(n, limit, hn, hu)), MNat.zero_le(dn), hen)
  MNat.le_antisymm(dn, dla, a, b)

# What grow hands append: the left bytes, then zeros, in a tree as deep as n bytes need.
def GrowFacts(+la: U32, +n: U32, +a: Tree.Tree<U32>, +g: Tree.Tree<U32>) -> Type:
  Model.Shape3(Bytes.depth(Bytes.words(n)), g) & ({Model.take_s(U32.to_nat(la), Model.bytes_of(g)) == Model.take_s(U32.to_nat(la), Model.bytes_of(a)) : String} & Lane.Zero(Lane.drop_s(U32.to_nat(la), Model.bytes_of(g))))

def grow_facts(fits: Bool, +la: U32, +a: Tree.Tree<U32>, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(la), U32.to_nat(n)), +e: {Bytes.room(la, n) == fits : Bool}) -> GrowFacts(la, n, a, Packed.grow.if(fits, la, a, n)):
  match fits:
    case True{}:
      +dla = Bytes.depth(Bytes.words(la))
      +hc = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), h)
      +hla : MNat.lt(Nat.add(U32.to_nat(la), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), limit, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle), hn)
      +ed = depth_room(la, n, limit, hla, hn, hu, hle, e)
      ((%Equal.sym(Nat, Bytes.depth(Bytes.words(n)), dla, ed) : Model.Shape3(_, a); Model.triple(dla, a, Reverse.shape_of_canon(dla, a, la, hc))),
       ({==}, Model.canon_zero(dla, a, la, U32.is_lt(la, Model.half_u(dla)), {==}, Model.triple(dla, a, Reverse.shape_of_canon(dla, a, la, hc)), Reverse.depth_of(la, limit, hla, hu), hc)))
    case False{}:
      +dla = Bytes.depth(Bytes.words(la))
      +dn = Bytes.depth(Bytes.words(n))
      +hc = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), h)
      +hla : MNat.lt(Nat.add(U32.to_nat(la), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), limit, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle), hn)
      +lan = U32.to_nat(la)
      +z = Packed.fresh(dn)
      +g = Packed.copy(la, a, z, 0, 0)
      +lal : MNat.lt(lan, limit) = MNat.lt_of_le_of_lt(lan, Nat.add(lan, 3n), limit, MNat.le_add_right(lan, 3n), hla)
      +capa = Reverse.cap_of(la, limit, hla, hu)
      +cm = Copy.copy_model(la, dla, dn, a, z, 0, 0, Reverse.shape_of_canon(dla, a, la, hc), Packed.fresh_shape(dn), Reverse.depth_of(la, limit, hla, hu), Reverse.depth_of(n, limit, hn, hu), capa, MNat.le_trans(lan, U32.to_nat(n), Nat.mul(Lemmas.pow2(dn), 4n), hle, Reverse.cap_of(n, limit, hn, hu)), limit, hu, lal, lal)
      +x = Model.take_s(lan, Model.bytes_of(a))
      +rest = Lane.drop_s(lan, Model.bytes_of(z))
      +hx : MNat.le(lan, String.length(Model.bytes_of(a))) = (%Equal.sym(Nat, String.length(Model.bytes_of(a)), Nat.mul(Lemmas.pow2(dla), 4n), Model.len_bytes(dla, a, Reverse.shape_of_canon(dla, a, la, hc))) : MNat.le(lan, _); capa)
      +lx = Model.length_take(lan, Model.bytes_of(a), hx)
      +eg : {Model.bytes_of(g) == x ++ rest : String} = Equal.trans(String, Model.bytes_of(g), x ++ Lane.drop_s(String.length(x), Model.bytes_of(z)), x ++ rest, cm, Equal.cong(Nat, String, k => x ++ Lane.drop_s(k, Model.bytes_of(z)), String.length(x), lan, lx))
      +et : {Model.take_s(lan, Model.bytes_of(g)) == x : String} = Equal.trans(String, Model.take_s(lan, Model.bytes_of(g)), Model.take_s(lan, x ++ rest), x, Equal.cong(String, String, k => Model.take_s(lan, k), Model.bytes_of(g), x ++ rest, eg),
        Equal.trans(String, Model.take_s(lan, x ++ rest), Model.take_s(String.length(x), x ++ rest), x, Equal.cong(Nat, String, k => Model.take_s(k, x ++ rest), lan, String.length(x), Equal.sym(Nat, String.length(x), lan, lx)), Model.take_append_len(x, rest)))
      +ed : {Lane.drop_s(lan, Model.bytes_of(g)) == rest : String} = Equal.trans(String, Lane.drop_s(lan, Model.bytes_of(g)), Lane.drop_s(lan, x ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(lan, k), Model.bytes_of(g), x ++ rest, eg),
        Equal.trans(String, Lane.drop_s(lan, x ++ rest), Lane.drop_s(String.length(x), x ++ rest), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, x ++ rest), lan, String.length(x), Equal.sym(Nat, String.length(x), lan, lx)), Model.drop_append_len(x, rest)))
      (Model.triple(dn, g, Packed.copy_shape(dn, la, a, z, 0, 0, Packed.fresh_shape(dn))), (et, Ops.zero_rw(Lane.drop_s(lan, Model.bytes_of(g)), rest, ed, Pad.zero_drop(lan, Model.bytes_of(z), Pad.zero_fresh(dn)))))

def append_from_grow(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), gf: GrowFacts(la, U32.add(la, lb), a, Packed.grow(la, a, U32.add(la, lb)))) -> {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} & {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}:
  (gs, gr) = gf
  (gs1, gsr) = gs
  (gs2, gs3) = gsr
  (et, zg) = gr
  +n = U32.add(la, lb)
  +lan = U32.to_nat(la)
  +lbn = U32.to_nat(lb)
  +nn = Nat.add(lan, lbn)
  +nl : MNat.lt(nn, limit) = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn)
  +en : {U32.to_nat(n) == nn : Nat} = Lemmas.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), nl, hu))
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +hla : MNat.lt(Nat.add(lan, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(lan, 3n), Nat.add(nn, 3n), limit, MNat.add_le_add_right(lan, nn, 3n, MNat.le_add_right(lan, lbn)), hn)
  +hlb : MNat.lt(Nat.add(lbn, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(lbn, 3n), Nat.add(nn, 3n), limit, MNat.add_le_add_right(lbn, nn, 3n, MNat.le_add_left(lbn, lan)), hn)
  +lbl : MNat.lt(lbn, limit) = MNat.lt_of_le_of_lt(lbn, Nat.add(lbn, 3n), limit, MNat.le_add_right(lbn, 3n), hlb)
  +dla = Bytes.depth(Bytes.words(la))
  +dlb = Bytes.depth(Bytes.words(lb))
  +dn = Bytes.depth(Bytes.words(n))
  +hca = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), ha)
  +hcb = Model.and_right(U32.is_le(lb, 4294967292), Bytes.canonical.go(dlb, Tree.reify(U32, b), lb), hb)
  +g = Packed.grow(la, a, n)
  +r = Packed.append(la, a, lb, b)
  +bg = Model.bytes_of(g)
  +pa = Model.take_s(lan, Model.bytes_of(a))
  +pb = Model.take_s(lbn, Model.bytes_of(b))
  +rest = Lane.drop_s(nn, bg)
  +capb = Reverse.cap_of(lb, limit, hlb, hu)
  +capa = Reverse.cap_of(la, limit, hla, hu)
  +capn : MNat.le(nn, Nat.mul(Lemmas.pow2(dn), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(dn), 4n)); Reverse.cap_of(n, limit, hnn, hu))
  +cm = Copy.copy_model(lb, dlb, dn, b, g, 0, la, Reverse.shape_of_canon(dlb, b, lb, hcb), gs1, Reverse.depth_of(lb, limit, hlb, hu), Reverse.depth_of(n, limit, hnn, hu), capb, capn, limit, hu, lbl, nl)
  +lpb : {String.length(pb) == lbn : Nat} = Model.length_take(lbn, Model.bytes_of(b), (%Equal.sym(Nat, String.length(Model.bytes_of(b)), Nat.mul(Lemmas.pow2(dlb), 4n), Model.len_bytes(dlb, b, Reverse.shape_of_canon(dlb, b, lb, hcb))) : MNat.le(lbn, _); capb))
  +lpa : {String.length(pa) == lan : Nat} = Model.length_take(lan, Model.bytes_of(a), (%Equal.sym(Nat, String.length(Model.bytes_of(a)), Nat.mul(Lemmas.pow2(dla), 4n), Model.len_bytes(dla, a, Reverse.shape_of_canon(dla, a, la, hca))) : MNat.le(lan, _); capa))
  +q = pa ++ pb
  +e1 : {Model.bytes_of(r) == q ++ rest : String} = Equal.trans(String, Model.bytes_of(r), Model.take_s(lan, bg) ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), q ++ rest, cm,
    Equal.trans(String, Model.take_s(lan, bg) ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), pa ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), q ++ rest, Equal.cong(String, String, k => k ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), Model.take_s(lan, bg), pa, et),
      Equal.trans(String, pa ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), pa ++ (pb ++ rest), q ++ rest, Equal.cong(Nat, String, k => pa ++ (pb ++ Lane.drop_s(Nat.add(lan, k), bg)), String.length(pb), lbn, lpb),
        Equal.sym(String, q ++ rest, pa ++ (pb ++ rest), Packed.append_assoc(pa, pb, rest)))))
  +lq : {String.length(q) == nn : Nat} = Equal.trans(Nat, String.length(q), Nat.add(String.length(pa), String.length(pb)), nn, Packed.length_append(pa, pb),
    Equal.trans(Nat, Nat.add(String.length(pa), String.length(pb)), Nat.add(lan, String.length(pb)), nn, Equal.cong(Nat, Nat, k => Nat.add(k, String.length(pb)), String.length(pa), lan, lpa), Equal.cong(Nat, Nat, k => Nat.add(lan, k), String.length(pb), lbn, lpb)))
  +br = Model.bytes_of(r)
  +er : {Model.take_s(U32.to_nat(n), br) == q : String} = Equal.trans(String, Model.take_s(U32.to_nat(n), br), Model.take_s(nn, br), q, Equal.cong(Nat, String, k => Model.take_s(k, br), U32.to_nat(n), nn, en),
    Equal.trans(String, Model.take_s(nn, br), Model.take_s(nn, q ++ rest), q, Equal.cong(String, String, k => Model.take_s(nn, k), br, q ++ rest, e1),
      Equal.trans(String, Model.take_s(nn, q ++ rest), Model.take_s(String.length(q), q ++ rest), q, Equal.cong(Nat, String, k => Model.take_s(k, q ++ rest), nn, String.length(q), Equal.sym(Nat, String.length(q), nn, lq)), Model.take_append_len(q, rest))))
  +ed : {Lane.drop_s(U32.to_nat(n), br) == rest : String} = Equal.trans(String, Lane.drop_s(U32.to_nat(n), br), Lane.drop_s(nn, br), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, br), U32.to_nat(n), nn, en),
    Equal.trans(String, Lane.drop_s(nn, br), Lane.drop_s(nn, q ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(nn, k), br, q ++ rest, e1),
      Equal.trans(String, Lane.drop_s(nn, q ++ rest), Lane.drop_s(String.length(q), q ++ rest), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, q ++ rest), nn, String.length(q), Equal.sym(Nat, String.length(q), nn, lq)), Model.drop_append_len(q, rest))))
  +sa = Equal.sym(String, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}), pa, Ops.str_tree(la, a, Reverse.shape_of_canon(dla, a, la, hca), limit, hla, hu))
  +sb = Equal.sym(String, Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), pb, Ops.str_tree(lb, b, Reverse.shape_of_canon(dlb, b, lb, hcb), limit, hlb, hu))
  +sq : {q == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} = Equal.trans(String, q, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ pb, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), Equal.cong(String, String, k => k ++ pb, pa, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}), sa), Equal.cong(String, String, k => Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ k, pb, Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), sb))
  +es = Ops.str_tree(n, r, Packed.copy_shape(dn, lb, b, g, 0, la, gs2), limit, hnn, hu)
  +zr : Lane.Zero(rest) = Ops.zero_rw(rest, Lane.drop_s(lbn, Lane.drop_s(lan, bg)), Pad.drop_add(lan, lbn, bg), Pad.zero_drop(lbn, Lane.drop_s(lan, bg), zg))
  (Equal.trans(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, r)}), Model.take_s(U32.to_nat(n), Model.bytes_of(r)), Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), es, Equal.trans(String, Model.take_s(U32.to_nat(n), Model.bytes_of(r)), q, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), er, sq)),
   Reverse.canonical_tree(n, r, limit, hnn, hu, Packed.copy_shape(dn, lb, b, g, 0, la, gs3), Ops.zero_rw(Lane.drop_s(U32.to_nat(n), Model.bytes_of(r)), rest, ed, zr)))

def append_tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} & {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}:
  +n = U32.add(la, lb)
  +lan = U32.to_nat(la)
  +lbn = U32.to_nat(lb)
  +nn = Nat.add(lan, lbn)
  +nl : MNat.lt(nn, limit) = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn)
  +en : {U32.to_nat(n) == nn : Nat} = Lemmas.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), nl, hu))
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +hle : MNat.le(lan, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.le(lan, _); MNat.le_add_right(lan, lbn))
  append_from_grow(la, a, lb, b, ha, hb, limit, hn, hu, grow_facts(Bytes.room(la, n), la, a, n, ha, limit, hnn, hu, hle, {==}))

def append_str.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Laws.str(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Laws.str(_) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Laws.str(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}
  Ops.fst({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_canonical.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Bytes.canonical(_) == True{} : Bool}
  Ops.snd({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_model.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Laws.str(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, xa}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_str.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Laws.str(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, _}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}
      %eb : {Laws.str(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, ta)}) ++ Laws.str(Bytes.Bytes{lb, _}) : String}
      proof

# On canonical buffers, append's bytes are the left bytes then the right bytes.
def append_model(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, xa}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}:
  append_model.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

def append_canonical.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_canonical.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == True{} : Bool}
      %eb : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == True{} : Bool}
      proof

# append of canonical buffers is canonical.
def append_canonical(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  append_canonical.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

# A list of buffers as (len, tree) pairs, so the proof can read it more than once.
def rl(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>) -> List<&1, Bytes.Bytes>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{Tuple{l, t}, r}:
      Con{Bytes.Bytes{l, Tree.reify(U32, t)}, rl(r)}

def ListSnap(-xs: List<&1, Bytes.Bytes>) -> Type:
  &ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>> -> {rl(ys) == xs : List<&1, Bytes.Bytes>} & Unit

def list_snap.con(+l: U32, -buf: Array<U32>, -t: List<&1, Bytes.Bytes>, sb: Tree.Snapshot(U32, buf), st: ListSnap(t)) -> ListSnap(Con{Bytes.Bytes{l, buf}, t}):
  match sb st:
    case Tuple{+tb, Tuple{+eb, ub}} Tuple{+ys, Tuple{+ey, uy}}:
      (Con{(l, tb), ys}, (
        %Equal.sym(Array<U32>, Tree.reify(U32, tb), buf, eb) : {Con{Bytes.Bytes{l, _}, rl(ys)} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        %Equal.sym(List<&1, Bytes.Bytes>, rl(ys), t, ey) : {Con{Bytes.Bytes{l, buf}, _} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        {==}), Unit{})

def list_snap(xs: List<&1, Bytes.Bytes>) -> ListSnap(xs):
  match xs:
    case Nil{}:
      (Nil{}, {==}, Unit{})
    case Con{x, t}:
      Bytes.Bytes{+l, buf} = x
      list_snap.con(l, buf, t, Tree.snapshot(U32, buf), list_snap(t))

def tsum(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> U32:
  match ys:
    case Nil{}:
      n
    case Con{Tuple{+l, t}, r}:
      tsum(r, U32.add(n, l))

def concat_total(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> {Bytes.concat.total(rl(ys), n) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +t}, +r}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(r), U32.add(n, l)), (rl(r), tsum(r, U32.add(n, l))), concat_total(r, U32.add(n, l))) : {Bytes.concat.total.con(Bytes.Bytes{l, Tree.reify(U32, t)}, _) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}
      {==}

def tsum_nat(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +h: MNat.lt(Nat.add(U32.to_nat(n), Laws.total(rl(ys))), limit)) -> {U32.to_nat(tsum(ys, n)) == Nat.add(U32.to_nat(n), Laws.total(rl(ys))) : Nat}:
  match ys:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), MNat.add_zero(U32.to_nat(n)))
    case Con{Tuple{+l, +t}, +r}:
      +nn = U32.to_nat(n)
      +ln = U32.to_nat(l)
      +rt = Laws.total(rl(r))
      +ea : {Nat.add(nn, Nat.add(ln, rt)) == Nat.add(Nat.add(nn, ln), rt) : Nat} = MNat.add_assoc_sym(nn, ln, rt)
      +h1 : MNat.lt(Nat.add(nn, ln), Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(Nat.add(nn, ln), limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(Nat.add(nn, ln), Nat.add(nn, Nat.add(ln, rt)), limit, (%Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea) : MNat.le(Nat.add(nn, ln), _); MNat.le_add_right(Nat.add(nn, ln), rt)), h), hu)
      +es = Lemmas.u32_add_nat(n, l, h1)
      +hr : MNat.lt(Nat.add(U32.to_nat(U32.add(n, l)), rt), limit) = (%Equal.sym(Nat, U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es) : MNat.lt(Nat.add(_, rt), limit); %ea : MNat.lt(_, limit); h)
      +ih = tsum_nat(r, U32.add(n, l), limit, hu, hr)
      Equal.trans(Nat, U32.to_nat(tsum(r, U32.add(n, l))), Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(nn, Nat.add(ln, rt)), ih,
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(Nat.add(nn, ln), rt), Nat.add(nn, Nat.add(ln, rt)), Equal.cong(Nat, Nat, k => Nat.add(k, rt), U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es), Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea)))

# What concat.go leaves behind after writing ys from prefix p on.
def GoOut(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String) -> Type:
  &t2: Tree.Tree<U32> -> {Bytes.concat.go(rl(ys), Tree.reify(U32, ot), at) == Tree.reify(U32, t2) : Array<U32>} & (Model.Shape3(d, t2) & ({Model.take_s(Nat.add(String.length(p), Laws.total(rl(ys))), Model.bytes_of(t2)) == p ++ Laws.cat(rl(ys)) : String} & Lane.Zero(Lane.drop_s(Nat.add(String.length(p), Laws.total(rl(ys))), Model.bytes_of(t2)))))

def go_close(+l: U32, +tb: Tree.Tree<U32>, +r: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, +px: String, +elx: {String.length(px) == U32.to_nat(l) : Nat}, +ex: {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String}, ih: GoOut(r, Packed.copy(l, tb, ot, 0, at), U32.add(at, l), d, p ++ px)) -> GoOut(Con{(l, tb), r}, ot, at, d, p):
  match ih:
    case Tuple{+t2, Tuple{+e1, Tuple{s2, Tuple{+e2, z2}}}}:
      +ln = U32.to_nat(l)
      +rt = Laws.total(rl(r))
      +rc = Laws.cat(rl(r))
      +pl = String.length(p)
      +ei : {Nat.add(String.length(p ++ px), rt) == Nat.add(pl, Nat.add(ln, rt)) : Nat} = Equal.trans(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(Nat.add(pl, ln), rt), Nat.add(pl, Nat.add(ln, rt)),
        Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(p ++ px), Nat.add(pl, ln), Equal.trans(Nat, String.length(p ++ px), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, elx))),
        MNat.add_assoc(pl, ln, rt))
      +ec : {(p ++ px) ++ rc == p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc) : String} = Equal.trans(String, (p ++ px) ++ rc, p ++ (px ++ rc), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), Packed.append_assoc(p, px, rc), Equal.cong(String, String, k => p ++ (k ++ rc), px, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), ex))
      (t2,
        ((%Equal.sym(Array<U32> & Array<U32>, Bytes.copy(l, Tree.reify(U32, tb), Tree.reify(U32, ot), 0, at), (Tree.reify(U32, tb), Tree.reify(U32, Packed.copy(l, tb, ot, 0, at))), Packed.copy_bridge(l, tb, ot, 0, at)) : {Bytes.concat.go(rl(r), Bytes.dst(_), U32.add(at, l)) == Tree.reify(U32, t2) : Array<U32>}
          e1),
         (s2,
          (Equal.trans(String, Model.take_s(Nat.add(pl, Nat.add(ln, rt)), Model.bytes_of(t2)), Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc),
             Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), Nat.add(pl, Nat.add(ln, rt)), Nat.add(String.length(p ++ px), rt), Equal.sym(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(pl, Nat.add(ln, rt)), ei)),
             Equal.trans(String, Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), (p ++ px) ++ rc, p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), e2, ec)),
           (%ei : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2)))))

def concat_go(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, hall: Laws.all_canonical(rl(ys)), hs: Model.Shape3(d, ot), +et: {Model.take_s(String.length(p), Model.bytes_of(ot)) == p : String}, z: Lane.Zero(Lane.drop_s(String.length(p), Model.bytes_of(ot))), +eat: {U32.to_nat(at) == String.length(p) : Nat}, +hd: MNat.lt(d, 31n), +cap: MNat.le(Nat.add(String.length(p), Laws.total(rl(ys))), Nat.mul(Lemmas.pow2(d), 4n)), +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(p), Laws.total(rl(ys))), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> GoOut(ys, ot, at, d, p):
  match ys:
    case Nil{}:
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      (ot, ({==}, (hs, (Equal.trans(String, Model.take_s(Nat.add(pl, 0n), bo), Model.take_s(pl, bo), p ++ SNil{}, Equal.cong(Nat, String, k => Model.take_s(k, bo), Nat.add(pl, 0n), pl, MNat.add_zero(pl)), Equal.trans(String, Model.take_s(pl, bo), p, p ++ SNil{}, et, Equal.sym(String, p ++ SNil{}, p, Packed.append_nil(p)))),
        (%MNat.add_zero_sym(pl) : Lane.Zero(Lane.drop_s(_, bo)); z)))))
    case Con{Tuple{+l, +tb}, +r}:
      (hx, hr) = hall
      (h1, hsr) = hs
      (h2, h3) = hsr
      +ln = U32.to_nat(l)
      +atn = U32.to_nat(at)
      +rt = Laws.total(rl(r))
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      +dl = Bytes.depth(Bytes.words(l))
      +hcl = Model.and_right(U32.is_le(l, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, tb), l), hx)
      +whole = Nat.add(pl, Nat.add(ln, rt))
      +hlw : MNat.le(ln, whole) = MNat.le_trans(ln, Nat.add(ln, rt), whole, MNat.le_add_right(ln, rt), MNat.le_add_left(Nat.add(ln, rt), pl))
      +hl : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(whole, 3n), limit, MNat.add_le_add_right(ln, whole, 3n, hlw), hn)
      +lnl : MNat.lt(ln, limit) = MNat.lt_of_le_of_lt(ln, Nat.add(ln, 3n), limit, MNat.le_add_right(ln, 3n), hl)
      +hpl : MNat.le(Nat.add(pl, ln), whole) = MNat.add_le_add_left(ln, Nat.add(ln, rt), pl, MNat.le_add_right(ln, rt))
      +pll : MNat.lt(Nat.add(pl, ln), limit) = MNat.lt_of_le_of_lt(Nat.add(pl, ln), Nat.add(whole, 3n), limit, MNat.le_trans(Nat.add(pl, ln), whole, Nat.add(whole, 3n), hpl, MNat.le_add_right(whole, 3n)), hn)
      +capl = Reverse.cap_of(l, limit, hl, hu)
      +cd : MNat.le(Nat.add(atn, ln), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, atn, pl, eat) : MNat.le(Nat.add(_, ln), Nat.mul(Lemmas.pow2(d), 4n)); MNat.le_trans(Nat.add(pl, ln), whole, Nat.mul(Lemmas.pow2(d), 4n), hpl, cap))
      +ud : MNat.lt(Nat.add(atn, ln), limit) = (%Equal.sym(Nat, atn, pl, eat) : MNat.lt(Nat.add(_, ln), limit); pll)
      +rr = Packed.copy(l, tb, ot, 0, at)
      +cm = Copy.copy_model(l, dl, d, tb, ot, 0, at, Reverse.shape_of_canon(dl, tb, l, hcl), h1, Reverse.depth_of(l, limit, hl, hu), hd, capl, cd, limit, hu, lnl, ud)
      +px = Model.take_s(ln, Model.bytes_of(tb))
      +lpx : {String.length(px) == ln : Nat} = Model.length_take(ln, Model.bytes_of(tb), (%Equal.sym(Nat, String.length(Model.bytes_of(tb)), Nat.mul(Lemmas.pow2(dl), 4n), Model.len_bytes(dl, tb, Reverse.shape_of_canon(dl, tb, l, hcl))) : MNat.le(ln, _); capl))
      +ex : {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String} = Equal.sym(String, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), px, Ops.str_tree(l, tb, Reverse.shape_of_canon(dl, tb, l, hcl), limit, hl, hu))
      +rest = Lane.drop_s(Nat.add(pl, ln), bo)
      +q = p ++ px
      +er : {Model.bytes_of(rr) == q ++ rest : String} = Equal.trans(String, Model.bytes_of(rr), Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), q ++ rest, cm,
        Equal.trans(String, Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(Nat, String, k => Model.take_s(k, bo) ++ (px ++ Lane.drop_s(Nat.add(k, String.length(px)), bo)), atn, pl, eat),
          Equal.trans(String, Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(String, String, k => k ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), Model.take_s(pl, bo), p, et),
            Equal.trans(String, p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ rest), q ++ rest, Equal.cong(Nat, String, k => p ++ (px ++ Lane.drop_s(Nat.add(pl, k), bo)), String.length(px), ln, lpx),
              Equal.sym(String, q ++ rest, p ++ (px ++ rest), Packed.append_assoc(p, px, rest))))))
      +lq : {String.length(q) == Nat.add(pl, ln) : Nat} = Equal.trans(Nat, String.length(q), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, lpx))
      +et2 : {Model.take_s(String.length(q), Model.bytes_of(rr)) == q : String} = Equal.trans(String, Model.take_s(String.length(q), Model.bytes_of(rr)), Model.take_s(String.length(q), q ++ rest), q, Equal.cong(String, String, k => Model.take_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.take_append_len(q, rest))
      +zrest : Lane.Zero(rest) = Ops.zero_rw(rest, Lane.drop_s(ln, Lane.drop_s(pl, bo)), Pad.drop_add(pl, ln, bo), Pad.zero_drop(ln, Lane.drop_s(pl, bo), z))
      z2 : Lane.Zero(Lane.drop_s(String.length(q), Model.bytes_of(rr))) = Ops.zero_rw(Lane.drop_s(String.length(q), Model.bytes_of(rr)), rest, Equal.trans(String, Lane.drop_s(String.length(q), Model.bytes_of(rr)), Lane.drop_s(String.length(q), q ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.drop_append_len(q, rest)), zrest)
      +eat2 : {U32.to_nat(U32.add(at, l)) == String.length(q) : Nat} = Equal.trans(Nat, U32.to_nat(U32.add(at, l)), Nat.add(atn, ln), String.length(q), Lemmas.u32_add_nat(at, l, MNat.lt_of_lt_of_le(Nat.add(atn, ln), limit, Lemmas.pow2(32n), ud, hu)),
        Equal.trans(Nat, Nat.add(atn, ln), Nat.add(pl, ln), String.length(q), Equal.cong(Nat, Nat, k => Nat.add(k, ln), atn, pl, eat), Equal.sym(Nat, String.length(q), Nat.add(pl, ln), lq)))
      +ew : {Nat.add(String.length(q), rt) == whole : Nat} = Equal.trans(Nat, Nat.add(String.length(q), rt), Nat.add(Nat.add(pl, ln), rt), whole, Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(q), Nat.add(pl, ln), lq), MNat.add_assoc(pl, ln, rt))
      +cap2 : MNat.le(Nat.add(String.length(q), rt), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); cap)
      +hn2 : MNat.lt(Nat.add(Nat.add(String.length(q), rt), 3n), limit) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.lt(Nat.add(_, 3n), limit); hn)
      ih = concat_go(r, rr, U32.add(at, l), d, q, hr, Model.triple(d, rr, Packed.copy_shape(d, l, tb, ot, 0, at, h2)), et2, z2, eat2, hd, cap2, limit, hn2, hu)
      go_close(l, tb, r, ot, at, d, p, px, lpx, ex, ih)

def concat_close(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +en: {U32.to_nat(n) == Laws.total(rl(ys)) : Nat}, +hnn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), go: GoOut(ys, Packed.fresh(Bytes.depth(Bytes.words(n))), 0, Bytes.depth(Bytes.words(n)), SNil{})) -> {Bytes.to_string(Bytes.concat.of((rl(ys), n))) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of((rl(ys), n))) == True{} : Bool}:
  match go:
    case Tuple{+t2, Tuple{+e1, Tuple{Tuple{s2a, Tuple{s2b, s2c}}, Tuple{+e2, z2}}}}:
      +d = Bytes.depth(Bytes.words(n))
      +tn = Laws.total(rl(ys))
      ((%Packed.fresh_bridge(d) : {Bytes.to_string(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == Laws.cat(rl(ys)) : String}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.to_string(Bytes.Bytes{n, _}) == Laws.cat(rl(ys)) : String}
        Equal.trans(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t2)}), Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Laws.cat(rl(ys)), Ops.str_tree(n, t2, s2a, limit, hnn, hu),
          Equal.trans(String, Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Model.take_s(tn, Model.bytes_of(t2)), Laws.cat(rl(ys)), Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), U32.to_nat(n), tn, en), e2))),
       (%Packed.fresh_bridge(d) : {Bytes.canonical(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == True{} : Bool}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.canonical(Bytes.Bytes{n, _}) == True{} : Bool}
        Reverse.canonical_tree(n, t2, limit, hnn, hu, s2b, (%Equal.sym(Nat, U32.to_nat(n), tn, en) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2))))

def concat_tree(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +limit: Nat, hall: Laws.all_canonical(rl(ys)), +hn: MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}:
  +tn = Laws.total(rl(ys))
  +n = tsum(ys, 0)
  +tl : MNat.lt(tn, limit) = MNat.lt_of_le_of_lt(tn, Nat.add(tn, 3n), limit, MNat.le_add_right(tn, 3n), hn)
  +en = tsum_nat(ys, 0, limit, hu, tl)
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), tn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +d = Bytes.depth(Bytes.words(n))
  +cap : MNat.le(Nat.add(0n, tn), Nat.mul(Lemmas.pow2(d), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); Reverse.cap_of(n, limit, hnn, hu))
  go = concat_go(ys, Packed.fresh(d), 0, d, SNil{}, hall, Model.triple(d, Packed.fresh(d), Packed.fresh_shape(d)), {==}, Pad.zero_fresh(d), {==}, Reverse.depth_of(n, limit, hnn, hu), cap, limit, hn, hu)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(ys), 0), (rl(ys), n), concat_total(ys, 0)) : {Bytes.to_string(Bytes.concat.of(_)) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of(_)) == True{} : Bool}
  concat_close(ys, n, limit, hu, en, hnn, go)

def concat_model.snap(-xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Laws.str(Bytes.concat(xs)) == Laws.cat(xs) : String}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Laws.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Laws.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Laws.total(_), 3n), limit); hn)
      +pr = Ops.fst({Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Laws.str(Bytes.concat(_)) == Laws.cat(_) : String}
      pr

# concat's bytes are the pieces' bytes in order.
def concat_model(xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.concat(xs)) == Laws.cat(xs) : String}:
  concat_model.snap(xs, valid, limit, hn, hu, list_snap(xs))

def concat_canonical.snap(-xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Laws.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Laws.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Laws.total(_), 3n), limit); hn)
      +pr = Ops.snd({Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Bytes.canonical(Bytes.concat(_)) == True{} : Bool}
      pr

# concat of canonical buffers is canonical.
def concat_canonical(xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  concat_canonical.snap(xs, valid, limit, hn, hu, list_snap(xs))
