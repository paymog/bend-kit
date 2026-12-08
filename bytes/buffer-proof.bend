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
