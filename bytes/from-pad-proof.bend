# from_string leaves every byte past the string's length zero.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def zero_fresh(d: Nat) -> Lane.Zero(Model.bytes_of(Packed.fresh(d))):
  match d:
    case 0n:
      Lane.zero_lanes(4n)
    case 1n++p:
      Model.zero_join(Model.bytes_of(Packed.fresh(p)), Model.bytes_of(Packed.fresh(p)), zero_fresh(p), zero_fresh(p))

def zero_drop(k: Nat, +s: String, z: Lane.Zero(s)) -> Lane.Zero(Lane.drop_s(k, s)):
  match k:
    case 0n:
      z
    case 1n+q:
      match s:
        case SNil{}:
          Unit{}
        case SCon{Chr{c}, +t}:
          (h, r) = z
          zero_drop(q, t, r)

def drop_add(m: Nat, +n: Nat, +s: String) -> {Lane.drop_s(Nat.add(m, n), s) == Lane.drop_s(n, Lane.drop_s(m, s)) : String}:
  match m:
    case 0n:
      {==}
    case 1n+q:
      match s:
        case SNil{}:
          Equal.sym(String, Lane.drop_s(n, SNil{}), SNil{}, Lane.drop_past(n, SNil{}, MNat.zero_le(n)))
        case SCon{c, +t}:
          drop_add(q, n, t)

def zero_more(+m: Nat, +n: Nat, +s: String, z: Lane.Zero(Lane.drop_s(m, s))) -> Lane.Zero(Lane.drop_s(Nat.add(m, n), s)):
  %Equal.sym(String, Lane.drop_s(Nat.add(m, n), s), Lane.drop_s(n, Lane.drop_s(m, s)), drop_add(m, n, s)) : Lane.Zero(_)
  zero_drop(n, Lane.drop_s(m, s), z)

def drop_splice(+b: String, +a: Nat, +k: Nat, +l: String, h: MNat.le(a, String.length(b))) -> {Lane.drop_s(Nat.add(a, k), Model.splice(b, a, l)) == Lane.drop_s(k, l ++ Lane.drop_s(Nat.add(a, 4n), b)) : String}:
  +x = l ++ Lane.drop_s(Nat.add(a, 4n), b)
  +et = Model.length_take(a, b, h)
  %Equal.sym(String, Lane.drop_s(Nat.add(a, k), Model.take_s(a, b) ++ x), Lane.drop_s(Nat.add(a, k), Model.take_s(a, b)) ++ Lane.drop_s(Nat.sub(Nat.add(a, k), String.length(Model.take_s(a, b))), x), Model.drop_append(Nat.add(a, k), Model.take_s(a, b), x)) : {_ == Lane.drop_s(k, x) : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(a, k), Model.take_s(a, b)), SNil{}, Lane.drop_past(Nat.add(a, k), Model.take_s(a, b), (%Equal.sym(Nat, String.length(Model.take_s(a, b)), a, et) : MNat.le(_, Nat.add(a, k)); MNat.le_add_right(a, k)))) : {_ ++ Lane.drop_s(Nat.sub(Nat.add(a, k), String.length(Model.take_s(a, b))), x) == Lane.drop_s(k, x) : String}
  %Equal.sym(Nat, String.length(Model.take_s(a, b)), a, et) : {Lane.drop_s(Nat.sub(Nat.add(a, k), _), x) == Lane.drop_s(k, x) : String}
  %Equal.sym(Nat, Nat.sub(Nat.add(a, k), a), k, MNat.add_sub_cancel_left(a, k)) : {Lane.drop_s(_, x) == Lane.drop_s(k, x) : String}
  {==}

def word_fits(+d: Nat, +t: Tree.Tree<U32>, +k: U32, sh: Bound.shape(d, Packed.as_bits(t)), hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> MNat.le(Nat.mul(U32.to_nat(k), 4n), String.length(Model.bytes_of(t))):
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, sh)) : MNat.le(Nat.mul(U32.to_nat(k), 4n), _)
  MNat.mul_le_mul_right(U32.to_nat(k), Lemmas.pow2(d), 4n, MNat.le_of_lt(U32.to_nat(k), Lemmas.pow2(d), hk))

def end_part(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +v: U32, +rr: Nat, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), z: Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(k), 4n), Model.bytes_of(t))), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d)), zl: Lane.Zero(Lane.drop_s(rr, Lane.lanes(4n, v))), hr: MNat.le(rr, 4n)) -> Lane.Zero(Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(k), 4n), rr), Model.bytes_of(Packed.set(t, k, v)))):
  (h1, r) = hs
  (h2, h3) = r
  +a = Nat.mul(U32.to_nat(k), 4n)
  +bb = Model.bytes_of(t)
  +l = Lane.lanes(4n, v)
  +dd = Lane.drop_s(Nat.add(a, 4n), bb)
  +sb = Model.set_bytes(d, t, k, v, Nat.is_lt(U32.to_nat(k), Model.half_w(d)), {==}, Model.triple(d, t, h1), hd, hk)
  %Equal.sym(String, Model.bytes_of(Packed.set(t, k, v)), Model.splice(bb, a, l), sb) : Lane.Zero(Lane.drop_s(Nat.add(a, rr), _))
  %Equal.sym(String, Lane.drop_s(Nat.add(a, rr), Model.splice(bb, a, l)), Lane.drop_s(rr, l ++ dd), drop_splice(bb, a, rr, l, word_fits(d, t, k, h2, hk))) : Lane.Zero(_)
  %Equal.sym(String, Lane.drop_s(rr, l ++ dd), Lane.drop_s(rr, l) ++ Lane.drop_s(Nat.sub(rr, 4n), dd), Model.drop_append(rr, l, dd)) : Lane.Zero(_)
  %Equal.sym(Nat, Nat.sub(rr, 4n), 0n, MNat.sub_eq_zero_of_le(rr, 4n, hr)) : Lane.Zero(Lane.drop_s(rr, l) ++ Lane.drop_s(_, dd))
  Model.zero_join(Lane.drop_s(rr, l), dd, zl, zero_more(a, 4n, bb, z))

def from_end.bits(+a: Bool, +b: Bool, +tail: Word(30n), +d: Nat, +t: Tree.Tree<U32>, +w: U32, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), z: Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(U32.shrn(U32{WCon{a, WCon{b, tail}}}, 2n)), 4n), Model.bytes_of(t))), +hi: MNat.le(U32.to_nat(U32{WCon{a, WCon{b, tail}}}), Nat.mul(Lemmas.pow2(d), 4n))) -> Lane.Zero(Lane.drop_s(U32.to_nat(U32{WCon{a, WCon{b, tail}}}), Model.bytes_of(Packed.from.go(SNil{}, t, U32{WCon{a, WCon{b, tail}}}, w)))):
  match a b:
    case False{} False{}:
      +i : U32 = U32{WCon{False{}, WCon{False{}, tail}}}
      +k = U32.shrn(i, 2n)
      +e0 = Packed.low2(False{}, False{}, tail)
      +ex : {Nat.add(Nat.mul(U32.to_nat(k), 4n), 0n) == U32.to_nat(i) : Nat} = (%e0 : {Nat.add(Nat.mul(U32.to_nat(k), 4n), U32.to_nat(_)) == U32.to_nat(i) : Nat}; Packed.index_nat(i))
      %Equal.sym(U32, U32.and(i, 3), 0, e0) : Lane.Zero(Lane.drop_s(U32.to_nat(i), Model.bytes_of(Packed.flush(U32.is_ne(_, 0), t, k, U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, _), 3), 8)))))))
      %Equal.trans(Nat, Nat.mul(U32.to_nat(k), 4n), Nat.add(Nat.mul(U32.to_nat(k), 4n), 0n), U32.to_nat(i), Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(k), 4n), 0n), Nat.mul(U32.to_nat(k), 4n), MNat.add_zero(Nat.mul(U32.to_nat(k), 4n))), ex) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t)))
      z
    case True{} False{}:
      +i : U32 = U32{WCon{True{}, WCon{False{}, tail}}}
      +k = U32.shrn(i, 2n)
      +e1 = Packed.low2(True{}, False{}, tail)
      +ex : {Nat.add(Nat.mul(U32.to_nat(k), 4n), 1n) == U32.to_nat(i) : Nat} = (%e1 : {Nat.add(Nat.mul(U32.to_nat(k), 4n), U32.to_nat(_)) == U32.to_nat(i) : Nat}; Packed.index_nat(i))
      +hk = Packed.partial_word_bound(i, Lemmas.pow2(d), 0n, Equal.cong(U32, Nat, U32.to_nat, U32.and(i, 3), 1, e1), hi)
      +zl : Lane.Zero(Lane.drop_s(1n, Lane.lanes(4n, U32.shrn(w, 24n)))) = (%Equal.sym(U32, U32.shrn(w, 32n), 0, Lane.full(w)) : Lane.Zero(Lane.lanes(3n, _)); Lane.zero_lanes(3n))
      %Equal.sym(U32, U32.and(i, 3), 1, e1) : Lane.Zero(Lane.drop_s(U32.to_nat(i), Model.bytes_of(Packed.flush(U32.is_ne(_, 0), t, k, U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, _), 3), 8)))))))
      %ex : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.set(t, k, U32.shrn(w, 24n)))))
      end_part(d, t, k, U32.shrn(w, 24n), 1n, hs, hd, z, hk, zl, {==})
    case False{} True{}:
      +i : U32 = U32{WCon{False{}, WCon{True{}, tail}}}
      +k = U32.shrn(i, 2n)
      +e2 = Packed.low2(False{}, True{}, tail)
      +ex : {Nat.add(Nat.mul(U32.to_nat(k), 4n), 2n) == U32.to_nat(i) : Nat} = (%e2 : {Nat.add(Nat.mul(U32.to_nat(k), 4n), U32.to_nat(_)) == U32.to_nat(i) : Nat}; Packed.index_nat(i))
      +hk = Packed.partial_word_bound(i, Lemmas.pow2(d), 1n, Equal.cong(U32, Nat, U32.to_nat, U32.and(i, 3), 2, e2), hi)
      +zl : Lane.Zero(Lane.drop_s(2n, Lane.lanes(4n, U32.shrn(w, 16n)))) = (%Equal.sym(U32, U32.shrn(w, 32n), 0, Lane.full(w)) : Lane.Zero(Lane.lanes(2n, _)); Lane.zero_lanes(2n))
      %Equal.sym(U32, U32.and(i, 3), 2, e2) : Lane.Zero(Lane.drop_s(U32.to_nat(i), Model.bytes_of(Packed.flush(U32.is_ne(_, 0), t, k, U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, _), 3), 8)))))))
      %ex : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.set(t, k, U32.shrn(w, 16n)))))
      end_part(d, t, k, U32.shrn(w, 16n), 2n, hs, hd, z, hk, zl, {==})
    case True{} True{}:
      +i : U32 = U32{WCon{True{}, WCon{True{}, tail}}}
      +k = U32.shrn(i, 2n)
      +e3 = Packed.low2(True{}, True{}, tail)
      +ex : {Nat.add(Nat.mul(U32.to_nat(k), 4n), 3n) == U32.to_nat(i) : Nat} = (%e3 : {Nat.add(Nat.mul(U32.to_nat(k), 4n), U32.to_nat(_)) == U32.to_nat(i) : Nat}; Packed.index_nat(i))
      +hk = Packed.partial_word_bound(i, Lemmas.pow2(d), 2n, Equal.cong(U32, Nat, U32.to_nat, U32.and(i, 3), 3, e3), hi)
      +zl : Lane.Zero(Lane.drop_s(3n, Lane.lanes(4n, U32.shrn(w, 8n)))) = (%Equal.sym(U32, U32.shrn(w, 32n), 0, Lane.full(w)) : Lane.Zero(Lane.lanes(1n, _)); Lane.zero_lanes(1n))
      %Equal.sym(U32, U32.and(i, 3), 3, e3) : Lane.Zero(Lane.drop_s(U32.to_nat(i), Model.bytes_of(Packed.flush(U32.is_ne(_, 0), t, k, U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, _), 3), 8)))))))
      %ex : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.set(t, k, U32.shrn(w, 8n)))))
      end_part(d, t, k, U32.shrn(w, 8n), 3n, hs, hd, z, hk, zl, {==})

def from_end(+i: U32, +d: Nat, +t: Tree.Tree<U32>, +w: U32, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), z: Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(U32.shrn(i, 2n)), 4n), Model.bytes_of(t))), +hi: MNat.le(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n))) -> Lane.Zero(Lane.drop_s(U32.to_nat(i), Model.bytes_of(Packed.from.go(SNil{}, t, i, w)))):
  match i:
    case U32{WCon{+a, WCon{+b, +tail}}}:
      from_end.bits(a, b, tail, d, t, w, hs, hd, z, hi)

def small3(m: Nat, h4: MNat.lt(m, 4n), ne: {Nat.is_eq(m, 3n) == False{} : Bool}) -> MNat.lt(1n+m, 4n):
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Empty.absurd(MNat.lt(4n, 4n), MBool.true_ne_false()(ne))
    case 4n+q:
      Empty.absurd(MNat.lt(5n+q, 4n), MNat.lt_zero(q)(h4))

def full_index(+i: U32, +kk: Nat, he: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}, e3: {U32.and(i, 3) == 3 : U32}, ek: {U32.to_nat(U32.shrn(i, 2n)) == kk : Nat}) -> {Nat.mul(U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), 4n) == Nat.add(Nat.mul(kk, 4n), 4n) : Nat}:
  +idx : {Nat.add(Nat.mul(kk, 4n), 4n) == U32.to_nat(U32.add(i, 1)) : Nat} = (
    %ek : {Nat.add(Nat.mul(_, 4n), 4n) == U32.to_nat(U32.add(i, 1)) : Nat}
    Packed.index_inc_decomp(i, 3n, he, Equal.cong(U32, Nat, U32.to_nat, U32.and(i, 3), 3, e3)))
  +e1 : {U32.to_nat(U32.shrn(U32.add(i, 1), 2n)) == 1n+kk : Nat} = (
    %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), Nat.div(U32.to_nat(U32.add(i, 1)), 4n), Field.shrn_nat(U32.add(i, 1), 2n)) : {_ == 1n+kk : Nat}
    %idx : {Nat.div(_, 4n) == 1n+kk : Nat}
    %MNat.add_comm(4n, Nat.mul(kk, 4n)) : {Nat.div(_, 4n) == 1n+kk : Nat}
    MNat.add_mul_div_right(4n, kk, 3n))
  %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), 1n+kk, e1) : {Nat.mul(_, 4n) == Nat.add(Nat.mul(kk, 4n), 4n) : Nat}
  MNat.add_comm(4n, Nat.mul(kk, 4n))

def from_pad(s: String, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +w: U32, c: Bool, +ec: {U32.is_eq(U32.and(i, 3), 3) == c : Bool}, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), z: Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(U32.shrn(i, 2n)), 4n), Model.bytes_of(t))), +limit: Nat, +hl: MNat.le(limit, 1n+Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)), +end: MNat.lt(Nat.add(String.length(s), U32.to_nat(i)), limit)) -> Lane.Zero(Lane.drop_s(Nat.add(String.length(s), U32.to_nat(i)), Model.bytes_of(Packed.from.go(s, t, i, w)))):
  match s c:
    case SNil{} _:
      from_end(i, d, t, w, hs, hd, z, MNat.le_of_lt_succ(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n), MNat.lt_of_lt_of_le(U32.to_nat(i), limit, 1n+Nat.mul(Lemmas.pow2(d), 4n), end, hl)))
    case SCon{Chr{+ch}, +tail} True{}:
      (h1, r) = hs
      (h2, h3) = r
      +ii = U32.to_nat(i)
      +k = U32.shrn(i, 2n)
      +kk = U32.to_nat(k)
      +a = Nat.mul(kk, 4n)
      +bb = Model.bytes_of(t)
      +w2 = U32.or(U32.shrn(w, 8n), U32.shln(Bytes.b8(ch), 24n))
      +step : MNat.lt(1n+ii, limit) = MNat.lt_of_le_of_lt(1n+ii, 1n+Nat.add(String.length(tail), ii), limit, Packed.le_add_left(ii, String.length(tail)), end)
      +he = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+ii, limit, Lemmas.pow2(32n), step, hu))
      +hi : MNat.lt(ii, Nat.mul(Lemmas.pow2(d), 4n)) = MNat.lt_of_lt_of_le(1n+ii, limit, 1n+Nat.mul(Lemmas.pow2(d), 4n), step, hl)
      +hk = Packed.div4_lt(i, Lemmas.pow2(d), hi)
      +eidx : {Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))) == 1n+Nat.add(String.length(tail), ii) : Nat} = Equal.trans(Nat, Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), Nat.add(String.length(tail), 1n+ii), 1n+Nat.add(String.length(tail), ii), Equal.cong(Nat, Nat, x => Nat.add(String.length(tail), x), U32.to_nat(U32.add(i, 1)), 1n+ii, he), MNat.add_succ(String.length(tail), ii))
      +ex = full_index(i, kk, he, Lane.is_eq_true(U32.and(i, 3), 3, ec), {==})
      +sb = Model.set_bytes(d, t, k, w2, Nat.is_lt(kk, Model.half_w(d)), {==}, Model.triple(d, t, h2), hd, hk)
      z2 : Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), 4n), Model.bytes_of(Packed.set(t, k, w2)))) = (
        %Equal.sym(Nat, Nat.mul(U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), 4n), Nat.add(a, 4n), ex) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.set(t, k, w2))))
        %Equal.sym(String, Model.bytes_of(Packed.set(t, k, w2)), Model.splice(bb, a, Lane.lanes(4n, w2)), sb) : Lane.Zero(Lane.drop_s(Nat.add(a, 4n), _))
        %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), Model.splice(bb, a, Lane.lanes(4n, w2))), Lane.drop_s(4n, Lane.lanes(4n, w2) ++ Lane.drop_s(Nat.add(a, 4n), bb)), drop_splice(bb, a, 4n, Lane.lanes(4n, w2), word_fits(d, t, k, h3, hk))) : Lane.Zero(_)
        zero_more(a, 4n, bb, z))
      +end2 : MNat.lt(Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), limit) = (%Equal.sym(Nat, Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), 1n+Nat.add(String.length(tail), ii), eidx) : MNat.lt(_, limit); end)
      %Equal.sym(Bool, U32.is_eq(U32.and(i, 3), 3), True{}, ec) : Lane.Zero(Lane.drop_s(Nat.add(String.length(SCon{Chr{ch}, tail}), ii), Model.bytes_of(Packed.from.go(tail, Packed.flush(_, t, k, w2), U32.add(i, 1), Bool.pick(U32, _, 0, w2)))))
      %eidx : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.from.go(tail, Packed.set(t, k, w2), U32.add(i, 1), 0))))
      from_pad(tail, d, Packed.set(t, k, w2), U32.add(i, 1), 0, U32.is_eq(U32.and(U32.add(i, 1), 3), 3), {==}, Model.triple(d, Packed.set(t, k, w2), Packed.set_shape(d, t, k, w2, h1)), hd, z2, limit, hl, hu, end2)
    case SCon{Chr{+ch}, +tail} False{}:
      +ii = U32.to_nat(i)
      +k = U32.shrn(i, 2n)
      +bb = Model.bytes_of(t)
      +w2 = U32.or(U32.shrn(w, 8n), U32.shln(Bytes.b8(ch), 24n))
      +rr = U32.to_nat(U32.and(i, 3))
      +step : MNat.lt(1n+ii, limit) = MNat.lt_of_le_of_lt(1n+ii, 1n+Nat.add(String.length(tail), ii), limit, Packed.le_add_left(ii, String.length(tail)), end)
      +he = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+ii, limit, Lemmas.pow2(32n), step, hu))
      +eidx : {Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))) == 1n+Nat.add(String.length(tail), ii) : Nat} = Equal.trans(Nat, Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), Nat.add(String.length(tail), 1n+ii), 1n+Nat.add(String.length(tail), ii), Equal.cong(Nat, Nat, x => Nat.add(String.length(tail), x), U32.to_nat(U32.add(i, 1)), 1n+ii, he), MNat.add_succ(String.length(tail), ii))
      +h4 : MNat.lt(rr, 4n) = (%Equal.sym(Nat, rr, Nat.mod(ii, 4n), Field.mask_mod(i, 2, {==})) : MNat.lt(_, 4n); MNat.mod_lt(ii, 3n))
      +ne3 = Equal.trans(Bool, Nat.is_eq(rr, 3n), U32.is_eq(U32.and(i, 3), 3), False{}, Equal.sym(Bool, U32.is_eq(U32.and(i, 3), 3), Nat.is_eq(rr, 3n), Lemmas.u32_is_eq_nat(U32.and(i, 3), 3)), ec)
      +same = Packed.shr2_same_inc(i, rr, he, {==}, small3(rr, h4, ne3))
      z2 : Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(U32.shrn(U32.add(i, 1), 2n)), 4n), bb)) = (%Equal.sym(U32, U32.shrn(U32.add(i, 1), 2n), k, same) : Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(_), 4n), bb)); z)
      +end2 : MNat.lt(Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), limit) = (%Equal.sym(Nat, Nat.add(String.length(tail), U32.to_nat(U32.add(i, 1))), 1n+Nat.add(String.length(tail), ii), eidx) : MNat.lt(_, limit); end)
      %Equal.sym(Bool, U32.is_eq(U32.and(i, 3), 3), False{}, ec) : Lane.Zero(Lane.drop_s(Nat.add(String.length(SCon{Chr{ch}, tail}), ii), Model.bytes_of(Packed.from.go(tail, Packed.flush(_, t, k, w2), U32.add(i, 1), Bool.pick(U32, _, 0, w2)))))
      %eidx : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.from.go(tail, t, U32.add(i, 1), w2))))
      from_pad(tail, d, t, U32.add(i, 1), w2, U32.is_eq(U32.and(U32.add(i, 1), 3), 3), {==}, hs, hd, z2, limit, hl, hu, end2)

def from_string_pad.of(+s: String, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), en: {U32.to_nat(n) == String.length(s) : Nat}, en2: {Bytes.count(s, 0) == n : U32}, cap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)) & MNat.le(Bytes.depth(Bytes.words(n)), 30n)) -> Lane.Zero(Lane.drop_s(String.length(s), Model.bytes_of(Packed.from.go(s, Packed.alloc(n), 0, 0)))):
  (hc, hdd) = cap
  +d = Bytes.depth(Bytes.words(n))
  +len = String.length(s)
  +hd : MNat.lt(d, 31n) = MNat.lt_succ_of_le(d, 30n, hdd)
  +hc2 : MNat.le(len, Nat.mul(Lemmas.pow2(d), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); hc)
  +small : MNat.lt(len, Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(len, limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(len, Nat.add(len, 3n), limit, MNat.le_add_right(len, 3n), hn), hu)
  +end : MNat.lt(Nat.add(len, 0n), 1n+len) = (%Equal.sym(Nat, Nat.add(len, 0n), len, MNat.add_zero(len)) : MNat.lt(_, 1n+len); MNat.lt_succ_self(len))
  %MNat.add_zero(len) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.from.go(s, Packed.fresh(d), 0, 0))))
  from_pad(s, d, Packed.fresh(d), 0, 0, False{}, {==}, Model.triple(d, Packed.fresh(d), Packed.fresh_shape(d)), hd, zero_fresh(d), 1n+len, hc2, MNat.succ_le_of_lt(len, Lemmas.pow2(32n), small), end)

# The bytes of from_string(s) past the string's length are zero.
def from_string_pad(+s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Lane.Zero(Lane.drop_s(String.length(s), Model.bytes_of(Packed.from_string(s)))):
  +n = Bytes.count(s, 0)
  +en = Packed.canonical_length(s, limit, hn, hu)
  +hn2 : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), String.length(s), en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  from_string_pad.of(s, n, limit, hu, hn, en, {==}, Packed.alloc_capacity(n, limit, hn2, hu))
