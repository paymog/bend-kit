# copy against the lane-string model: the copied bytes land over the destination's bytes.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./shift-proof.bend as Shift
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# l replaces the |l| bytes of b from a; the rest of b stays.
def over(+b: String, +a: Nat, +l: String) -> String:
  Model.take_s(a, b) ++ (l ++ Lane.drop_s(Nat.add(a, String.length(l)), b))

def over_nil(+b: String, +a: Nat) -> {over(b, a, SNil{}) == b : String}:
  %MNat.add_zero_sym(a) : {Model.take_s(a, b) ++ Lane.drop_s(_, b) == b : String}
  Model.take_drop(a, b)

def drop_len_add(+x: String, +n: Nat, +r: String) -> {Lane.drop_s(Nat.add(String.length(x), n), x ++ r) == Lane.drop_s(n, r) : String}:
  match x:
    case SNil{}:
      {==}
    case SCon{c, +t}:
      drop_len_add(t, n, r)

# Writing x then y right after it is writing x ++ y.
def over_join(a: Nat, +b: String, +x: String, +y: String, h: MNat.le(a, String.length(b))) -> {over(over(b, a, x), Nat.add(a, String.length(x)), y) == over(b, a, x ++ y) : String}:
  match a b:
    case 0n _:
      +d = Lane.drop_s(String.length(x), b)
      %Equal.sym(String, Model.take_s(String.length(x), x ++ d), x, Model.take_append_len(x, d)) : {_ ++ (y ++ Lane.drop_s(Nat.add(String.length(x), String.length(y)), x ++ d)) == (x ++ y) ++ Lane.drop_s(String.length(x ++ y), b) : String}
      %Equal.sym(String, Lane.drop_s(Nat.add(String.length(x), String.length(y)), x ++ d), Lane.drop_s(String.length(y), d), drop_len_add(x, String.length(y), d)) : {x ++ (y ++ _) == (x ++ y) ++ Lane.drop_s(String.length(x ++ y), b) : String}
      %Pad.drop_add(String.length(x), String.length(y), b) : {x ++ (y ++ _) == (x ++ y) ++ Lane.drop_s(String.length(x ++ y), b) : String}
      %Equal.sym(Nat, String.length(x ++ y), Nat.add(String.length(x), String.length(y)), Packed.length_append(x, y)) : {x ++ (y ++ Lane.drop_s(Nat.add(String.length(x), String.length(y)), b)) == (x ++ y) ++ Lane.drop_s(_, b) : String}
      %Equal.sym(String, (x ++ y) ++ Lane.drop_s(Nat.add(String.length(x), String.length(y)), b), x ++ (y ++ Lane.drop_s(Nat.add(String.length(x), String.length(y)), b)), Packed.append_assoc(x, y, Lane.drop_s(Nat.add(String.length(x), String.length(y)), b))) : {x ++ (y ++ Lane.drop_s(Nat.add(String.length(x), String.length(y)), b)) == _ : String}
      {==}
    case 1n+p SNil{}:
      Empty.absurd({over(over(SNil{}, 1n+p, x), Nat.add(1n+p, String.length(x)), y) == over(SNil{}, 1n+p, x ++ y) : String}, MBool.false_ne_true()(h))
    case 1n+p SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, over(over(t, p, x), Nat.add(p, String.length(x)), y), over(t, p, x ++ y), over_join(p, t, x, y, h))

# Rewriting byte n is writing one byte at n.
def upd_over(n: Nat, +s: String, +c: Char, h: MNat.lt(n, String.length(s))) -> {Ops.upd_s(s, n, c) == over(s, n, SCon{c, SNil{}}) : String}:
  match n s:
    case 0n SNil{}:
      Empty.absurd({Ops.upd_s(SNil{}, 0n, c) == over(SNil{}, 0n, SCon{c, SNil{}}) : String}, MBool.false_ne_true()(h))
    case 0n SCon{x, t}:
      {==}
    case 1n+p SNil{}:
      Empty.absurd({Ops.upd_s(SNil{}, 1n+p, c) == over(SNil{}, 1n+p, SCon{c, SNil{}}) : String}, MBool.false_ne_true()(h))
    case 1n+p SCon{+x, +t}:
      Equal.cong(String, String, r => SCon{x, r}, Ops.upd_s(t, p, c), over(t, p, SCon{c, SNil{}}), upd_over(p, t, c, h))

def take_nil(n: Nat) -> {Model.take_s(n, SNil{}) == SNil{} : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def take_add(x: Nat, +y: Nat, +s: String) -> {Model.take_s(Nat.add(x, y), s) == Model.take_s(x, s) ++ Model.take_s(y, Lane.drop_s(x, s)) : String}:
  match x s:
    case 0n _:
      {==}
    case 1n+p SNil{}:
      Equal.sym(String, Model.take_s(y, SNil{}), SNil{}, take_nil(y))
    case 1n+p SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, Model.take_s(Nat.add(p, y), t), Model.take_s(p, t) ++ Model.take_s(y, Lane.drop_s(p, t)), take_add(p, y, t))

# The byte at n heads the bytes from n.
def drop_byte(n: Nat, +s: String, h: MNat.lt(n, String.length(s))) -> {Lane.drop_s(n, s) == SCon{Chr{Model.byte_at(s, n)}, Lane.drop_s(1n+n, s)} : String}:
  match n s:
    case 0n SNil{}:
      Empty.absurd({Lane.drop_s(0n, SNil{}) == SCon{Chr{Model.byte_at(SNil{}, 0n)}, Lane.drop_s(1n, SNil{})} : String}, MBool.false_ne_true()(h))
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      Empty.absurd({Lane.drop_s(1n+p, SNil{}) == SCon{Chr{Model.byte_at(SNil{}, 1n+p)}, Lane.drop_s(2n+p, SNil{})} : String}, MBool.false_ne_true()(h))
    case 1n+p SCon{Chr{c}, +t}:
      drop_byte(p, t, h)

def add_one(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  %MNat.add_succ_sym(n, 0n) : {_ == 1n+n : Nat}
  %MNat.add_zero_sym(n) : {1n+_ == 1n+n : Nat}
  {==}

def head_lt(+a: Nat, +p: Nat, +c: Nat, h: MNat.le(Nat.add(a, 1n+p), c)) -> MNat.lt(a, c):
  MNat.lt_of_lt_of_le(a, Nat.add(a, 1n+p), c, MNat.lt_add_of_pos_right(a, p), h)

def succ_le(+a: Nat, +p: Nat, +c: Nat, h: MNat.le(Nat.add(a, 1n+p), c)) -> MNat.le(1n+Nat.add(a, p), c):
  %MNat.add_succ(a, p) : MNat.le(_, c)
  h

def succ_lt(+a: Nat, +p: Nat, +c: Nat, h: MNat.lt(Nat.add(a, 1n+p), c)) -> MNat.lt(1n+Nat.add(a, p), c):
  %MNat.add_succ(a, p) : MNat.lt(_, c)
  h

def one_lt(+a: Nat, +p: Nat, +c: Nat, h: MNat.lt(Nat.add(a, 1n+p), c)) -> MNat.lt(1n+a, c):
  MNat.lt_of_le_of_lt(1n+a, 1n+Nat.add(a, p), c, MNat.succ_le_succ(a, Nat.add(a, p), MNat.le_add_right(a, p)), succ_lt(a, p, c, h))

def len_cap(+d: Nat, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t)), +i: Nat, h: MNat.lt(i, Nat.mul(Lemmas.pow2(d), 4n))) -> MNat.lt(i, String.length(Model.bytes_of(t))):
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, sh)) : MNat.lt(i, _)
  h

# n bytes, one at a time, from src at s over dst at d.
def go_model(n: Nat, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Model.Shape3(ds, src), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +cs: MNat.le(Nat.add(U32.to_nat(s), n), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), n), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), n), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), n), limit)) -> {Model.bytes_of(Packed.copy.go(n, src, dst, s, d, Packed.peek(src, s))) == over(Model.bytes_of(dst), U32.to_nat(d), Model.take_s(n, Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  match n:
    case 0n:
      Equal.sym(String, over(Model.bytes_of(dst), U32.to_nat(d), SNil{}), Model.bytes_of(dst), over_nil(Model.bytes_of(dst), U32.to_nat(d)))
    case 1n+ +p:
      (sa, sr) = hsrc
      (sb, sc) = sr
      (da, dr) = hdst
      (db, dc) = dr
      +ss = Model.bytes_of(src)
      +bb = Model.bytes_of(dst)
      +sn = U32.to_nat(s)
      +dn = U32.to_nat(d)
      +v = Packed.peek(src, s)
      +c : Char = Chr{Bytes.b8(v)}
      +nd = Packed.poke(dst, d, v)
      +hs = head_lt(sn, p, Nat.mul(Lemmas.pow2(ds), 4n), cs)
      +hd = head_lt(dn, p, Nat.mul(Lemmas.pow2(dd), 4n), cd)
      +es1 = Packed.add_one_nat(s, MNat.lt_of_lt_of_le(1n+sn, limit, Lemmas.pow2(32n), one_lt(sn, p, limit, us), hu))
      +ed1 = Packed.add_one_nat(d, MNat.lt_of_lt_of_le(1n+dn, limit, Lemmas.pow2(32n), one_lt(dn, p, limit, ud), hu))
      +cs1 : MNat.le(Nat.add(U32.to_nat(U32.add(s, 1)), p), Nat.mul(Lemmas.pow2(ds), 4n)) = (%Equal.sym(Nat, U32.to_nat(U32.add(s, 1)), 1n+sn, es1) : MNat.le(Nat.add(_, p), Nat.mul(Lemmas.pow2(ds), 4n)); succ_le(sn, p, Nat.mul(Lemmas.pow2(ds), 4n), cs))
      +cd1 : MNat.le(Nat.add(U32.to_nat(U32.add(d, 1)), p), Nat.mul(Lemmas.pow2(dd), 4n)) = (%Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+dn, ed1) : MNat.le(Nat.add(_, p), Nat.mul(Lemmas.pow2(dd), 4n)); succ_le(dn, p, Nat.mul(Lemmas.pow2(dd), 4n), cd))
      +us1 : MNat.lt(Nat.add(U32.to_nat(U32.add(s, 1)), p), limit) = (%Equal.sym(Nat, U32.to_nat(U32.add(s, 1)), 1n+sn, es1) : MNat.lt(Nat.add(_, p), limit); succ_lt(sn, p, limit, us))
      +ud1 : MNat.lt(Nat.add(U32.to_nat(U32.add(d, 1)), p), limit) = (%Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+dn, ed1) : MNat.lt(Nat.add(_, p), limit); succ_lt(dn, p, limit, ud))
      +ih = go_model(p, ds, dd, src, nd, U32.add(s, 1), U32.add(d, 1), Model.triple(ds, src, sa), Model.triple(dd, nd, Packed.set_shape(dd, dst, U32.shrn(d, 2n), U32.or(U32.and(Tree.read(U32, dst, U32.shrn(d, 2n)), U32.xor(U32.shln(255, Bytes.shift(d)), 4294967295)), U32.shln(Bytes.b8(v), Bytes.shift(d))), da)), hds, hdd, cs1, cd1, limit, hu, us1, ud1)
      +pk = Ops.poke_bytes(dd, dst, d, v, Model.triple(dd, dst, db), hdd, hd)
      +pv = Model.peek_bytes(ds, src, s, Nat.is_lt(sn, Model.half_bytes(ds)), {==}, Model.triple(ds, src, sb), hds, hs)
      +db1 = drop_byte(sn, ss, len_cap(ds, src, sc, sn, hs))
      +rest = Model.take_s(p, Lane.drop_s(1n+sn, ss))
      +hdl = len_cap(dd, dst, dc, dn, hd)
      +uo = upd_over(dn, bb, c, hdl)
      +oj = over_join(dn, bb, SCon{c, SNil{}}, rest, MNat.le_of_lt(dn, String.length(bb), hdl))
      Equal.trans(String, Model.bytes_of(Packed.copy.go(1n+p, src, dst, s, d, v)), over(Model.bytes_of(nd), U32.to_nat(U32.add(d, 1)), Model.take_s(p, Lane.drop_s(U32.to_nat(U32.add(s, 1)), ss))), over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))), ih,
        (%Equal.sym(Nat, U32.to_nat(U32.add(s, 1)), 1n+sn, es1) : {over(Model.bytes_of(nd), U32.to_nat(U32.add(d, 1)), Model.take_s(p, Lane.drop_s(_, ss))) == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+dn, ed1) : {over(Model.bytes_of(nd), _, rest) == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %Equal.sym(String, Model.bytes_of(nd), Ops.upd_s(bb, dn, c), pk) : {over(_, 1n+dn, rest) == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %Equal.sym(String, Ops.upd_s(bb, dn, c), over(bb, dn, SCon{c, SNil{}}), uo) : {over(_, 1n+dn, rest) == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %add_one(dn) : {over(over(bb, dn, SCon{c, SNil{}}), _, rest) == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %Equal.sym(String, over(over(bb, dn, SCon{c, SNil{}}), Nat.add(dn, 1n), rest), over(bb, dn, SCon{c, rest}), oj) : {_ == over(bb, dn, Model.take_s(1n+p, Lane.drop_s(sn, ss))) : String}
         %Equal.sym(String, Lane.drop_s(sn, ss), SCon{Chr{Model.byte_at(ss, sn)}, Lane.drop_s(1n+sn, ss)}, db1) : {over(bb, dn, SCon{c, rest}) == over(bb, dn, Model.take_s(1n+p, _)) : String}
         %Equal.sym(U32, Bytes.b8(v), v, Lane.b8_idem(U32.shrn(Tree.read(U32, src, U32.shrn(s, 2n)), Bytes.shift(s)))) : {over(bb, dn, SCon{Chr{_}, rest}) == over(bb, dn, SCon{Chr{Model.byte_at(ss, sn)}, rest}) : String}
         %Equal.sym(U32, v, Model.byte_at(ss, sn), pv) : {over(bb, dn, SCon{Chr{_}, rest}) == over(bb, dn, SCon{Chr{Model.byte_at(ss, sn)}, rest}) : String}
         {==}))

def drop_comm(+m: Nat, +n: Nat, +s: String) -> {Lane.drop_s(n, Lane.drop_s(m, s)) == Lane.drop_s(Nat.add(n, m), s) : String}:
  %MNat.add_comm(m, n) : {Lane.drop_s(n, Lane.drop_s(m, s)) == Lane.drop_s(_, s) : String}
  Equal.sym(String, Lane.drop_s(Nat.add(m, n), s), Lane.drop_s(n, Lane.drop_s(m, s)), Pad.drop_add(m, n, s))

def one_le(+a: Nat, +p: Nat, +c: Nat, h: MNat.le(Nat.add(a, 1n+p), c)) -> MNat.le(1n+a, c):
  MNat.le_trans(1n+a, 1n+Nat.add(a, p), c, MNat.succ_le_succ(a, Nat.add(a, p), MNat.le_add_right(a, p)), succ_le(a, p, c, h))

def head_le_lt(+a: Nat, +p: Nat, +c: Nat, h: MNat.le(Nat.add(a, 1n+p), c)) -> MNat.lt(a, c):
  MNat.lt_of_lt_of_le(a, 1n+a, c, MNat.lt_succ_self(a), one_le(a, p, c, h))

def pow2_u32(+d: Nat, +hd: MNat.lt(d, 31n)) -> MNat.lt(Lemmas.pow2(d), Lemmas.pow2(32n)):
  Field.pow2_lt(d, 32n, MNat.lt_trans(d, 31n, 32n, hd, {==}))

def word_at(+d: Nat, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t)), +k: Nat, h: MNat.lt(k, Lemmas.pow2(d))) -> MNat.le(Nat.mul(k, 4n), String.length(Model.bytes_of(t))):
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, sh)) : MNat.le(Nat.mul(k, 4n), _)
  MNat.mul_le_mul_right(k, Lemmas.pow2(d), 4n, MNat.le_of_lt(k, Lemmas.pow2(d), h))

# n whole words from word ks of src over word kd of dst.
def words_model(n: Nat, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +ks: U32, +kd: U32, hsrc: Model.Shape3(ds, src), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +cs: MNat.le(Nat.add(U32.to_nat(ks), n), Lemmas.pow2(ds)), +cd: MNat.le(Nat.add(U32.to_nat(kd), n), Lemmas.pow2(dd))) -> {Model.bytes_of(Packed.copy.words(n, src, dst, ks, kd, Tree.read(U32, src, ks))) == over(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n), Model.take_s(Nat.mul(n, 4n), Lane.drop_s(Nat.mul(U32.to_nat(ks), 4n), Model.bytes_of(src)))) : String}:
  match n:
    case 0n:
      Equal.sym(String, over(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n), SNil{}), Model.bytes_of(dst), over_nil(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n)))
    case 1n+ +p:
      (sa, sr) = hsrc
      (sb, sc) = sr
      (da, dr) = hdst
      (db, dc) = dr
      +ss = Model.bytes_of(src)
      +bb = Model.bytes_of(dst)
      +kn = U32.to_nat(ks)
      +dn = U32.to_nat(kd)
      +w = Tree.read(U32, src, ks)
      +nd = Packed.set(dst, kd, w)
      +a = Nat.mul(dn, 4n)
      +hk = head_le_lt(kn, p, Lemmas.pow2(ds), cs)
      +hj = head_le_lt(dn, p, Lemmas.pow2(dd), cd)
      +ek1 = Packed.add_one_nat(ks, MNat.lt_of_le_of_lt(1n+kn, Lemmas.pow2(ds), Lemmas.pow2(32n), one_le(kn, p, Lemmas.pow2(ds), cs), pow2_u32(ds, hds)))
      +ej1 = Packed.add_one_nat(kd, MNat.lt_of_le_of_lt(1n+dn, Lemmas.pow2(dd), Lemmas.pow2(32n), one_le(dn, p, Lemmas.pow2(dd), cd), pow2_u32(dd, hdd)))
      +cs1 : MNat.le(Nat.add(U32.to_nat(U32.add(ks, 1)), p), Lemmas.pow2(ds)) = (%Equal.sym(Nat, U32.to_nat(U32.add(ks, 1)), 1n+kn, ek1) : MNat.le(Nat.add(_, p), Lemmas.pow2(ds)); succ_le(kn, p, Lemmas.pow2(ds), cs))
      +cd1 : MNat.le(Nat.add(U32.to_nat(U32.add(kd, 1)), p), Lemmas.pow2(dd)) = (%Equal.sym(Nat, U32.to_nat(U32.add(kd, 1)), 1n+dn, ej1) : MNat.le(Nat.add(_, p), Lemmas.pow2(dd)); succ_le(dn, p, Lemmas.pow2(dd), cd))
      +ih = words_model(p, ds, dd, src, nd, U32.add(ks, 1), U32.add(kd, 1), Model.triple(ds, src, sa), Model.triple(dd, nd, Packed.set_shape(dd, dst, kd, w, da)), hds, hdd, cs1, cd1)
      +sbt = Model.set_bytes(dd, dst, kd, w, Nat.is_lt(dn, Model.half_w(dd)), {==}, Model.triple(dd, dst, db), hdd, hj)
      +wl = Ops.word_lanes(ds, src, ks, Model.triple(ds, src, sb), hds, hk)
      +l = Lane.lanes(4n, w)
      +dsrc = Lane.drop_s(Nat.mul(kn, 4n), ss)
      +x = Model.take_s(4n, dsrc)
      +rest = Model.take_s(Nat.mul(p, 4n), Lane.drop_s(4n+Nat.mul(kn, 4n), ss))
      +oj = over_join(a, bb, l, rest, word_at(dd, dst, dc, dn, hj))
      Equal.trans(String, Model.bytes_of(Packed.copy.words(1n+p, src, dst, ks, kd, w)), over(Model.bytes_of(nd), Nat.mul(U32.to_nat(U32.add(kd, 1)), 4n), Model.take_s(Nat.mul(p, 4n), Lane.drop_s(Nat.mul(U32.to_nat(U32.add(ks, 1)), 4n), ss))), over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)), ih,
        (%Equal.sym(Nat, U32.to_nat(U32.add(ks, 1)), 1n+kn, ek1) : {over(Model.bytes_of(nd), Nat.mul(U32.to_nat(U32.add(kd, 1)), 4n), Model.take_s(Nat.mul(p, 4n), Lane.drop_s(Nat.mul(_, 4n), ss))) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(Nat, U32.to_nat(U32.add(kd, 1)), 1n+dn, ej1) : {over(Model.bytes_of(nd), Nat.mul(_, 4n), rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, Model.bytes_of(nd), Model.splice(bb, a, l), sbt) : {over(_, 4n+a, rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %MNat.add_comm(a, 4n) : {over(over(bb, a, l), _, rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, over(over(bb, a, l), Nat.add(a, 4n), rest), over(bb, a, l ++ rest), oj) : {_ == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, l, x, wl) : {over(bb, a, _ ++ rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, Model.take_s(Nat.add(4n, Nat.mul(p, 4n)), dsrc), x ++ Model.take_s(Nat.mul(p, 4n), Lane.drop_s(4n, dsrc)), take_add(4n, Nat.mul(p, 4n), dsrc)) : {over(bb, a, x ++ rest) == over(bb, a, _) : String}
         Equal.cong(String, String, z => over(bb, a, x ++ Model.take_s(Nat.mul(p, 4n), z)), Lane.drop_s(Nat.add(4n, Nat.mul(kn, 4n)), ss), Lane.drop_s(4n, dsrc), Equal.sym(String, Lane.drop_s(4n, dsrc), Lane.drop_s(Nat.add(4n, Nat.mul(kn, 4n)), ss), drop_comm(Nat.mul(kn, 4n), 4n, ss)))))

def shift_word(r: Nat, +x: U32, +y: U32, h0: MNat.lt(0n, r), h4: MNat.lt(r, 4n)) -> {Lane.lanes(4n, U32.or(U32.shrn(x, Nat.mul(r, 8n)), U32.shln(y, Nat.sub(32n, Nat.mul(r, 8n))))) == Lane.drop_s(r, Lane.lanes(4n, x)) ++ Model.take_s(r, Lane.lanes(4n, y)) : String}:
  match r:
    case 0n:
      Empty.absurd({Lane.lanes(4n, U32.or(U32.shrn(x, 0n), U32.shln(y, 32n))) == Lane.drop_s(0n, Lane.lanes(4n, x)) ++ Model.take_s(0n, Lane.lanes(4n, y)) : String}, MNat.lt_irrefl(0n)(h0))
    case 1n:
      Shift.shift_lanes_1(x, y)
    case 2n:
      Shift.shift_lanes_2(x, y)
    case 3n:
      Shift.shift_lanes_3(x, y)
    case 4n+q:
      Empty.absurd({Lane.lanes(4n, U32.or(U32.shrn(x, Nat.mul(4n+q, 8n)), U32.shln(y, Nat.sub(32n, Nat.mul(4n+q, 8n))))) == Lane.drop_s(4n+q, Lane.lanes(4n, x)) ++ Model.take_s(4n+q, Lane.lanes(4n, y)) : String}, MNat.lt_zero(q)(h4))

def shift_take(r: Nat, +x: String, h0: MNat.lt(0n, r), h4: MNat.lt(r, 4n)) -> {Lane.drop_s(r, Model.take_s(4n, x)) ++ Model.take_s(r, Model.take_s(4n, Lane.drop_s(4n, x))) == Model.take_s(4n, Lane.drop_s(r, x)) : String}:
  match r:
    case 0n:
      Empty.absurd({Lane.drop_s(0n, Model.take_s(4n, x)) ++ Model.take_s(0n, Model.take_s(4n, Lane.drop_s(4n, x))) == Model.take_s(4n, Lane.drop_s(0n, x)) : String}, MNat.lt_irrefl(0n)(h0))
    case 1n:
      Shift.shift_take_1(x)
    case 2n:
      Shift.shift_take_2(x)
    case 3n:
      Shift.shift_take_3(x)
    case 4n+q:
      Empty.absurd({Lane.drop_s(4n+q, Model.take_s(4n, x)) ++ Model.take_s(4n+q, Model.take_s(4n, Lane.drop_s(4n, x))) == Model.take_s(4n, Lane.drop_s(4n+q, x)) : String}, MNat.lt_zero(q)(h4))

# A shifted source still has the word after the last one read.
def next_word(+r: Nat, +kn: Nat, +p: Nat, +c: Nat, h0: MNat.lt(0n, r), h: MNat.le(Nat.add(r, Nat.mul(Nat.add(kn, 1n+p), 4n)), Nat.mul(c, 4n))) -> MNat.lt(1n+kn, c):
  +kk = Nat.add(kn, 1n+p)
  +e1 : MNat.le(1n+kn, kk) = (%MNat.add_succ_sym(kn, p) : MNat.le(1n+kn, _); MNat.succ_le_succ(kn, Nat.add(kn, p), MNat.le_add_right(kn, p)))
  +e2 = MNat.mul_le_mul_right(1n+kn, kk, 4n, e1)
  +e3 : MNat.lt(Nat.mul(kk, 4n), Nat.add(r, Nat.mul(kk, 4n))) = MNat.add_lt_add_right(0n, r, Nat.mul(kk, 4n), h0)
  MNat.lt_of_mul_lt_mul_right(1n+kn, c, 4n, MNat.lt_of_le_of_lt(Nat.mul(1n+kn, 4n), Nat.mul(kk, 4n), Nat.mul(c, 4n), e2, MNat.lt_of_lt_of_le(Nat.mul(kk, 4n), Nat.add(r, Nat.mul(kk, 4n)), Nat.mul(c, 4n), e3, h)))

def shift_lanes(+r: Nat, +ds: Nat, +src: Tree.Tree<U32>, +k: U32, hsrc: Model.Shape3(ds, src), +hds: MNat.lt(ds, 31n), +h0: MNat.lt(0n, r), +h4: MNat.lt(r, 4n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(ds)), +hk1: MNat.lt(1n+U32.to_nat(k), Lemmas.pow2(ds)), +ek1: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}) -> {Lane.lanes(4n, U32.or(U32.shrn(Tree.read(U32, src, k), Nat.mul(r, 8n)), U32.shln(Tree.read(U32, src, U32.add(k, 1)), Nat.sub(32n, Nat.mul(r, 8n))))) == Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(k), 4n), r), Model.bytes_of(src))) : String}:
  (sa, sr) = hsrc
  (sb, sc) = sr
  +ss = Model.bytes_of(src)
  +kn = U32.to_nat(k)
  +dsrc = Lane.drop_s(Nat.mul(kn, 4n), ss)
  +x = Tree.read(U32, src, k)
  +y = Tree.read(U32, src, U32.add(k, 1))
  +hy : MNat.lt(U32.to_nat(U32.add(k, 1)), Lemmas.pow2(ds)) = (%Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, ek1) : MNat.lt(_, Lemmas.pow2(ds)); hk1)
  +w0 = Ops.word_lanes(ds, src, k, Model.triple(ds, src, sa), hds, hk)
  +w1 = Ops.word_lanes(ds, src, U32.add(k, 1), Model.triple(ds, src, sb), hds, hy)
  Equal.trans(String, Lane.lanes(4n, U32.or(U32.shrn(x, Nat.mul(r, 8n)), U32.shln(y, Nat.sub(32n, Nat.mul(r, 8n))))), Lane.drop_s(r, Lane.lanes(4n, x)) ++ Model.take_s(r, Lane.lanes(4n, y)), Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss)), shift_word(r, x, y, h0, h4),
    (%Equal.sym(String, Lane.lanes(4n, x), Model.take_s(4n, dsrc), w0) : {Lane.drop_s(r, _) ++ Model.take_s(r, Lane.lanes(4n, y)) == Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss)) : String}
     %Equal.sym(String, Lane.lanes(4n, y), Model.take_s(4n, Lane.drop_s(Nat.mul(U32.to_nat(U32.add(k, 1)), 4n), ss)), w1) : {Lane.drop_s(r, Model.take_s(4n, dsrc)) ++ Model.take_s(r, _) == Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss)) : String}
     %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, ek1) : {Lane.drop_s(r, Model.take_s(4n, dsrc)) ++ Model.take_s(r, Model.take_s(4n, Lane.drop_s(Nat.mul(_, 4n), ss))) == Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss)) : String}
     %drop_comm(Nat.mul(kn, 4n), 4n, ss) : {Lane.drop_s(r, Model.take_s(4n, dsrc)) ++ Model.take_s(r, Model.take_s(4n, _)) == Model.take_s(4n, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss)) : String}
     %Equal.sym(String, Lane.drop_s(Nat.add(Nat.mul(kn, 4n), r), ss), Lane.drop_s(r, dsrc), Pad.drop_add(Nat.mul(kn, 4n), r, ss)) : {Lane.drop_s(r, Model.take_s(4n, dsrc)) ++ Model.take_s(r, Model.take_s(4n, Lane.drop_s(4n, dsrc))) == Model.take_s(4n, _) : String}
     shift_take(r, dsrc, h0, h4)))

# n words, each joined from source words k, k+1 shifted down r bytes, over word kd of dst.
def shift_model(n: Nat, +r: Nat, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +k: U32, +kd: U32, hsrc: Model.Shape3(ds, src), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +h0: MNat.lt(0n, r), +h4: MNat.lt(r, 4n), +cs: MNat.le(Nat.add(r, Nat.mul(Nat.add(U32.to_nat(k), n), 4n)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(kd), n), Lemmas.pow2(dd))) -> {Model.bytes_of(Packed.copy.shift(n, src, dst, Nat.mul(r, 8n), Nat.sub(32n, Nat.mul(r, 8n)), Tree.read(U32, src, k), U32.add(k, 1), kd, Tree.read(U32, src, U32.add(k, 1)))) == over(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n), Model.take_s(Nat.mul(n, 4n), Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(k), 4n), r), Model.bytes_of(src)))) : String}:
  match n:
    case 0n:
      Equal.sym(String, over(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n), SNil{}), Model.bytes_of(dst), over_nil(Model.bytes_of(dst), Nat.mul(U32.to_nat(kd), 4n)))
    case 1n+ +p:
      (sa, sr) = hsrc
      (sb, sc) = sr
      (da, dr) = hdst
      (db, dc) = dr
      +ss = Model.bytes_of(src)
      +bb = Model.bytes_of(dst)
      +kn = U32.to_nat(k)
      +dn = U32.to_nat(kd)
      +lo = Nat.mul(r, 8n)
      +hi = Nat.sub(32n, Nat.mul(r, 8n))
      +w = U32.or(U32.shrn(Tree.read(U32, src, k), lo), U32.shln(Tree.read(U32, src, U32.add(k, 1)), hi))
      +nd = Packed.set(dst, kd, w)
      +a = Nat.mul(dn, 4n)
      +off = Nat.add(Nat.mul(kn, 4n), r)
      +dsrc = Lane.drop_s(off, ss)
      +hk1 = next_word(r, kn, p, Lemmas.pow2(ds), h0, cs)
      +hk = MNat.lt_trans(kn, 1n+kn, Lemmas.pow2(ds), MNat.lt_succ_self(kn), hk1)
      +hj = head_le_lt(dn, p, Lemmas.pow2(dd), cd)
      +ek1 = Packed.add_one_nat(k, MNat.lt_trans(1n+kn, Lemmas.pow2(ds), Lemmas.pow2(32n), hk1, pow2_u32(ds, hds)))
      +ej1 = Packed.add_one_nat(kd, MNat.lt_of_le_of_lt(1n+dn, Lemmas.pow2(dd), Lemmas.pow2(32n), one_le(dn, p, Lemmas.pow2(dd), cd), pow2_u32(dd, hdd)))
      +cs1 : MNat.le(Nat.add(r, Nat.mul(Nat.add(U32.to_nat(U32.add(k, 1)), p), 4n)), Nat.mul(Lemmas.pow2(ds), 4n)) = (
        %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, ek1) : MNat.le(Nat.add(r, Nat.mul(Nat.add(_, p), 4n)), Nat.mul(Lemmas.pow2(ds), 4n))
        %MNat.add_succ(kn, p) : MNat.le(Nat.add(r, Nat.mul(_, 4n)), Nat.mul(Lemmas.pow2(ds), 4n))
        cs)
      +cd1 : MNat.le(Nat.add(U32.to_nat(U32.add(kd, 1)), p), Lemmas.pow2(dd)) = (%Equal.sym(Nat, U32.to_nat(U32.add(kd, 1)), 1n+dn, ej1) : MNat.le(Nat.add(_, p), Lemmas.pow2(dd)); succ_le(dn, p, Lemmas.pow2(dd), cd))
      +ih = shift_model(p, r, ds, dd, src, nd, U32.add(k, 1), U32.add(kd, 1), Model.triple(ds, src, sa), Model.triple(dd, nd, Packed.set_shape(dd, dst, kd, w, da)), hds, hdd, h0, h4, cs1, cd1)
      +sbt = Model.set_bytes(dd, dst, kd, w, Nat.is_lt(dn, Model.half_w(dd)), {==}, Model.triple(dd, dst, db), hdd, hj)
      +wl = shift_lanes(r, ds, src, k, Model.triple(ds, src, sb), hds, h0, h4, hk, hk1, ek1)
      +l = Lane.lanes(4n, w)
      +x = Model.take_s(4n, dsrc)
      +rest = Model.take_s(Nat.mul(p, 4n), Lane.drop_s(4n+off, ss))
      +oj = over_join(a, bb, l, rest, word_at(dd, dst, dc, dn, hj))
      Equal.trans(String, Model.bytes_of(Packed.copy.shift(1n+p, src, dst, lo, hi, Tree.read(U32, src, k), U32.add(k, 1), kd, Tree.read(U32, src, U32.add(k, 1)))), over(Model.bytes_of(nd), Nat.mul(U32.to_nat(U32.add(kd, 1)), 4n), Model.take_s(Nat.mul(p, 4n), Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(U32.add(k, 1)), 4n), r), ss))), over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)), ih,
        (%Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, ek1) : {over(Model.bytes_of(nd), Nat.mul(U32.to_nat(U32.add(kd, 1)), 4n), Model.take_s(Nat.mul(p, 4n), Lane.drop_s(Nat.add(Nat.mul(_, 4n), r), ss))) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(Nat, U32.to_nat(U32.add(kd, 1)), 1n+dn, ej1) : {over(Model.bytes_of(nd), Nat.mul(_, 4n), rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, Model.bytes_of(nd), Model.splice(bb, a, l), sbt) : {over(_, 4n+a, rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %MNat.add_comm(a, 4n) : {over(over(bb, a, l), _, rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, over(over(bb, a, l), Nat.add(a, 4n), rest), over(bb, a, l ++ rest), oj) : {_ == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, l, x, wl) : {over(bb, a, _ ++ rest) == over(bb, a, Model.take_s(Nat.mul(1n+p, 4n), dsrc)) : String}
         %Equal.sym(String, Model.take_s(Nat.add(4n, Nat.mul(p, 4n)), dsrc), x ++ Model.take_s(Nat.mul(p, 4n), Lane.drop_s(4n, dsrc)), take_add(4n, Nat.mul(p, 4n), dsrc)) : {over(bb, a, x ++ rest) == over(bb, a, _) : String}
         Equal.cong(String, String, z => over(bb, a, x ++ Model.take_s(Nat.mul(p, 4n), z)), Lane.drop_s(Nat.add(4n, off), ss), Lane.drop_s(4n, dsrc), Equal.sym(String, Lane.drop_s(4n, dsrc), Lane.drop_s(Nat.add(4n, off), ss), drop_comm(off, 4n, ss)))))

def le_div4(+a: Nat, +b: Nat, h: MNat.le(Nat.mul(a, 4n), Nat.mul(b, 4n))) -> MNat.le(a, b):
  MNat.le_of_lt_succ(a, b, MNat.lt_of_mul_lt_mul_right(a, 1n+b, 4n, MNat.lt_of_le_of_lt(Nat.mul(a, 4n), Nat.mul(b, 4n), Nat.mul(1n+b, 4n), h, MNat.lt_add_of_pos_left(Nat.mul(b, 4n), 3n))))

def le_sub_of_add_le(+a: Nat, +b: Nat, +c: Nat, +h: MNat.le(Nat.add(a, b), c)) -> MNat.le(b, Nat.sub(c, a)):
  +ac : MNat.le(a, c) = MNat.le_trans(a, Nat.add(a, b), c, MNat.le_add_right(a, b), h)
  %MNat.add_le_add_iff_left_sym(a, b, Nat.sub(c, a)) : {_ == True{} : Bool}
  %Equal.sym(Nat, Nat.add(a, Nat.sub(c, a)), c, MNat.add_sub_of_le(a, c, ac)) : MNat.le(Nat.add(a, b), _)
  h

def words_bound(+skn: Nat, +wn: Nat, +sn: Nat, +kn: Nat, +mn: Nat, +c: Nat, +ess: {sn == Nat.mul(skn, 4n) : Nat}, +ekn: {kn == Nat.mul(wn, 4n) : Nat}, +hkm: MNat.le(kn, mn), +cs: MNat.le(Nat.add(sn, mn), Nat.mul(c, 4n))) -> MNat.le(Nat.add(skn, wn), c):
  +h2 = MNat.le_trans(Nat.add(sn, kn), Nat.add(sn, mn), Nat.mul(c, 4n), MNat.add_le_add_left(kn, mn, sn, hkm), cs)
  le_div4(Nat.add(skn, wn), c,
    (%MNat.add_mul_sym(skn, wn, 4n) : MNat.le(_, Nat.mul(c, 4n))
     %ess : MNat.le(Nat.add(_, Nat.mul(wn, 4n)), Nat.mul(c, 4n))
     %ekn : MNat.le(Nat.add(sn, _), Nat.mul(c, 4n))
     h2))

def shift_bound(+r: Nat, +skn: Nat, +wn: Nat, +sn: Nat, +kn: Nat, +mn: Nat, +c: Nat, +ers: {sn == Nat.add(Nat.mul(skn, 4n), r) : Nat}, +ekn: {kn == Nat.mul(wn, 4n) : Nat}, +hkm: MNat.le(kn, mn), +cs: MNat.le(Nat.add(sn, mn), Nat.mul(c, 4n))) -> MNat.le(Nat.add(r, Nat.mul(Nat.add(skn, wn), 4n)), Nat.mul(c, 4n)):
  +h2 = MNat.le_trans(Nat.add(sn, kn), Nat.add(sn, mn), Nat.mul(c, 4n), MNat.add_le_add_left(kn, mn, sn, hkm), cs)
  %MNat.add_mul_sym(skn, wn, 4n) : MNat.le(Nat.add(r, _), Nat.mul(c, 4n))
  %MNat.add_left_comm_sym(r, Nat.mul(skn, 4n), Nat.mul(wn, 4n)) : MNat.le(_, Nat.mul(c, 4n))
  %MNat.add_assoc(Nat.mul(skn, 4n), r, Nat.mul(wn, 4n)) : MNat.le(_, Nat.mul(c, 4n))
  %ers : MNat.le(Nat.add(_, Nat.mul(wn, 4n)), Nat.mul(c, 4n))
  %ekn : MNat.le(Nat.add(sn, _), Nat.mul(c, 4n))
  h2

# Where a copy resumes after its first k bytes, and where it still ends.
def rest_end(+m: U32, +k: U32, +s: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +hkm: MNat.le(U32.to_nat(k), U32.to_nat(m)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit)) -> {Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))) == Nat.add(U32.to_nat(s), U32.to_nat(m)) : Nat}:
  +sn = U32.to_nat(s)
  +mn = U32.to_nat(m)
  +kn = U32.to_nat(k)
  +ksl = MNat.lt_of_le_of_lt(Nat.add(sn, kn), Nat.add(sn, mn), limit, MNat.add_le_add_left(kn, mn, sn, hkm), us)
  %Equal.sym(Nat, U32.to_nat(U32.add(s, k)), Nat.add(sn, kn), Lemmas.u32_add_nat(s, k, MNat.lt_of_lt_of_le(Nat.add(sn, kn), limit, Lemmas.pow2(32n), ksl, hu))) : {Nat.add(_, U32.to_nat(U32.sub(m, k))) == Nat.add(sn, mn) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.sub(m, k)), Nat.sub(mn, kn), Lemmas.u32_sub_nat(m, k, hkm)) : {Nat.add(Nat.add(sn, kn), _) == Nat.add(sn, mn) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(sn, kn), Nat.sub(mn, kn)), Nat.add(sn, Nat.add(kn, Nat.sub(mn, kn))), Nat.add(sn, mn), MNat.add_assoc(sn, kn, Nat.sub(mn, kn)), Equal.cong(Nat, Nat, z => Nat.add(sn, z), Nat.add(kn, Nat.sub(mn, kn)), mn, MNat.add_sub_of_le(kn, mn, hkm)))

def rest_fits(+m: U32, +k: U32, +s: U32, +cap: Nat, e: {Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))) == Nat.add(U32.to_nat(s), U32.to_nat(m)) : Nat}, cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), cap)) -> MNat.le(Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))), cap):
  %Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))), Nat.add(U32.to_nat(s), U32.to_nat(m)), e) : MNat.le(_, cap)
  cs

def rest_small(+m: U32, +k: U32, +s: U32, +cap: Nat, e: {Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))) == Nat.add(U32.to_nat(s), U32.to_nat(m)) : Nat}, cs: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), cap)) -> MNat.lt(Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))), cap):
  %Equal.sym(Nat, Nat.add(U32.to_nat(U32.add(s, k)), U32.to_nat(U32.sub(m, k))), Nat.add(U32.to_nat(s), U32.to_nat(m)), e) : MNat.lt(_, cap)
  cs

# A rest written right after the first k bytes completes the copy.
def join_model(+out: Tree.Tree<U32>, +m: U32, +k: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +t1: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Bound.shape(ds, Packed.as_bits(src)), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +hkm: MNat.le(U32.to_nat(k), U32.to_nat(m)), +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit), +bb: String, +hbb: MNat.le(U32.to_nat(d), String.length(bb)), +e1: {Model.bytes_of(t1) == over(bb, U32.to_nat(d), Model.take_s(U32.to_nat(k), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}, g: {Model.bytes_of(out) == over(Model.bytes_of(t1), U32.to_nat(U32.add(d, k)), Model.take_s(U32.to_nat(U32.sub(m, k)), Lane.drop_s(U32.to_nat(U32.add(s, k)), Model.bytes_of(src)))) : String}) -> {Model.bytes_of(out) == over(bb, U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  +ss = Model.bytes_of(src)
  +sn = U32.to_nat(s)
  +dn = U32.to_nat(d)
  +mn = U32.to_nat(m)
  +kn = U32.to_nat(k)
  +dsrc = Lane.drop_s(sn, ss)
  +cap = Nat.mul(Lemmas.pow2(ds), 4n)
  +ksl = MNat.lt_of_le_of_lt(Nat.add(sn, kn), Nat.add(sn, mn), limit, MNat.add_le_add_left(kn, mn, sn, hkm), us)
  +kdl = MNat.lt_of_le_of_lt(Nat.add(dn, kn), Nat.add(dn, mn), limit, MNat.add_le_add_left(kn, mn, dn, hkm), ud)
  +es : {U32.to_nat(U32.add(s, k)) == Nat.add(sn, kn) : Nat} = Lemmas.u32_add_nat(s, k, MNat.lt_of_lt_of_le(Nat.add(sn, kn), limit, Lemmas.pow2(32n), ksl, hu))
  +ed : {U32.to_nat(U32.add(d, k)) == Nat.add(dn, kn) : Nat} = Lemmas.u32_add_nat(d, k, MNat.lt_of_lt_of_le(Nat.add(dn, kn), limit, Lemmas.pow2(32n), kdl, hu))
  +em : {U32.to_nat(U32.sub(m, k)) == Nat.sub(mn, kn) : Nat} = Lemmas.u32_sub_nat(m, k, hkm)
  +ek : {Nat.add(kn, Nat.sub(mn, kn)) == mn : Nat} = MNat.add_sub_of_le(kn, mn, hkm)
  +x = Model.take_s(kn, dsrc)
  +y = Model.take_s(Nat.sub(mn, kn), Lane.drop_s(Nat.add(sn, kn), ss))
  +skc : MNat.le(Nat.add(sn, kn), cap) = MNat.le_trans(Nat.add(sn, kn), Nat.add(sn, mn), cap, MNat.add_le_add_left(kn, mn, sn, hkm), cs)
  +hx : MNat.le(kn, String.length(dsrc)) = (
    %Equal.sym(Nat, String.length(dsrc), Nat.sub(String.length(ss), sn), Model.length_drop(sn, ss)) : MNat.le(kn, _)
    %Equal.sym(Nat, String.length(ss), cap, Model.len_bytes(ds, src, hsrc)) : MNat.le(kn, Nat.sub(_, sn))
    le_sub_of_add_le(sn, kn, cap, skc))
  +lx : {String.length(x) == kn : Nat} = Model.length_take(kn, dsrc, hx)
  +x2 = x ++ Model.take_s(Nat.sub(mn, kn), Lane.drop_s(kn, dsrc))
  +j3 : {x ++ y == Model.take_s(mn, dsrc) : String} = Equal.trans(String, x ++ y, x2, Model.take_s(mn, dsrc),
    Equal.cong(String, String, z => x ++ Model.take_s(Nat.sub(mn, kn), z), Lane.drop_s(Nat.add(sn, kn), ss), Lane.drop_s(kn, dsrc), Pad.drop_add(sn, kn, ss)),
    Equal.trans(String, x2, Model.take_s(Nat.add(kn, Nat.sub(mn, kn)), dsrc), Model.take_s(mn, dsrc),
      Equal.sym(String, Model.take_s(Nat.add(kn, Nat.sub(mn, kn)), dsrc), x2, take_add(kn, Nat.sub(mn, kn), dsrc)),
      Equal.cong(Nat, String, z => Model.take_s(z, dsrc), Nat.add(kn, Nat.sub(mn, kn)), mn, ek)))
  Equal.trans(String, Model.bytes_of(out), over(Model.bytes_of(t1), U32.to_nat(U32.add(d, k)), Model.take_s(U32.to_nat(U32.sub(m, k)), Lane.drop_s(U32.to_nat(U32.add(s, k)), ss))), over(bb, dn, Model.take_s(mn, dsrc)), g,
    (%Equal.sym(Nat, U32.to_nat(U32.add(s, k)), Nat.add(sn, kn), es) : {over(Model.bytes_of(t1), U32.to_nat(U32.add(d, k)), Model.take_s(U32.to_nat(U32.sub(m, k)), Lane.drop_s(_, ss))) == over(bb, dn, Model.take_s(mn, dsrc)) : String}
     %Equal.sym(Nat, U32.to_nat(U32.sub(m, k)), Nat.sub(mn, kn), em) : {over(Model.bytes_of(t1), U32.to_nat(U32.add(d, k)), Model.take_s(_, Lane.drop_s(Nat.add(sn, kn), ss))) == over(bb, dn, Model.take_s(mn, dsrc)) : String}
     %Equal.sym(Nat, U32.to_nat(U32.add(d, k)), Nat.add(dn, kn), ed) : {over(Model.bytes_of(t1), _, y) == over(bb, dn, Model.take_s(mn, dsrc)) : String}
     %Equal.sym(String, Model.bytes_of(t1), over(bb, dn, x), e1) : {over(_, Nat.add(dn, kn), y) == over(bb, dn, Model.take_s(mn, dsrc)) : String}
     Equal.trans(String, over(over(bb, dn, x), Nat.add(dn, kn), y), over(over(bb, dn, x), Nat.add(dn, String.length(x)), y), over(bb, dn, Model.take_s(mn, dsrc)),
       Equal.cong(Nat, String, z => over(over(bb, dn, x), Nat.add(dn, z), y), kn, String.length(x), Equal.sym(Nat, String.length(x), kn, lx)),
       Equal.trans(String, over(over(bb, dn, x), Nat.add(dn, String.length(x)), y), over(bb, dn, x ++ y), over(bb, dn, Model.take_s(mn, dsrc)), over_join(dn, bb, x, y, hbb),
         Equal.cong(String, String, z => over(bb, dn, z), x ++ y, Model.take_s(mn, dsrc), j3)))))

# The bytes copied after the whole words land right after them.
def tail_model(+m: U32, +k: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +t1: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Model.Shape3(ds, src), ht1: Model.Shape3(dd, t1), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +hkm: MNat.le(U32.to_nat(k), U32.to_nat(m)), +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit), +bb: String, +hbb: MNat.le(U32.to_nat(d), String.length(bb)), +e1: {Model.bytes_of(t1) == over(bb, U32.to_nat(d), Model.take_s(U32.to_nat(k), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}) -> {Model.bytes_of(Packed.copy.bytes(U32.sub(m, k), src, t1, U32.add(s, k), U32.add(d, k))) == over(bb, U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  (sa, sr) = hsrc
  (sb, sc) = sr
  +es = rest_end(m, k, s, limit, hu, hkm, us)
  +ed = rest_end(m, k, d, limit, hu, hkm, ud)
  join_model(Packed.copy.bytes(U32.sub(m, k), src, t1, U32.add(s, k), U32.add(d, k)), m, k, ds, dd, src, t1, s, d, sb, hds, hdd, hkm, cs, cd, limit, hu, us, ud, bb, hbb, e1,
    go_model(U32.to_nat(U32.sub(m, k)), ds, dd, src, t1, U32.add(s, k), U32.add(d, k), Model.triple(ds, src, sa), ht1, hds, hdd, rest_fits(m, k, s, Nat.mul(Lemmas.pow2(ds), 4n), es, cs), rest_fits(m, k, d, Nat.mul(Lemmas.pow2(dd), 4n), ed, cd), limit, hu, rest_small(m, k, s, limit, es, us), rest_small(m, k, d, limit, ed, ud)))

def lane_lo.of(-s: U32, f: Packed.Lane(s)) -> {Nat.mul(U32.to_nat(U32.and(s, 3)), 8n) == Bytes.shift(s) : Nat}:
  (a, b) = f
  a

def lane_lt.of(-s: U32, f: Packed.Lane(s)) -> MNat.lt(U32.to_nat(U32.and(s, 3)), 4n):
  (a, b) = f
  b

def lane_lo(+s: U32) -> {Nat.mul(U32.to_nat(U32.and(s, 3)), 8n) == Bytes.shift(s) : Nat}:
  lane_lo.of(s, Packed.lane_facts(s))

def lane_lt(+s: U32) -> MNat.lt(U32.to_nat(U32.and(s, 3)), 4n):
  lane_lt.of(s, Packed.lane_facts(s))

def bytes_fit(+d: Nat, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t)), +a: Nat, +b: Nat, +h: MNat.le(Nat.add(a, b), Nat.mul(Lemmas.pow2(d), 4n))) -> MNat.le(a, String.length(Model.bytes_of(t))):
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, sh)) : MNat.le(a, _)
  MNat.le_trans(a, Nat.add(a, b), Nat.mul(Lemmas.pow2(d), 4n), MNat.le_add_right(a, b), h)

def words_e1(+bb: String, +ss: String, +t1: Tree.Tree<U32>, +dn: Nat, +dkn: Nat, +kn: Nat, +wn: Nat, +sn: Nat, +skn: Nat, +edd: {dn == Nat.mul(dkn, 4n) : Nat}, +ekn: {kn == Nat.mul(wn, 4n) : Nat}, +ess: {sn == Nat.mul(skn, 4n) : Nat}, e1raw: {Model.bytes_of(t1) == over(bb, Nat.mul(dkn, 4n), Model.take_s(Nat.mul(wn, 4n), Lane.drop_s(Nat.mul(skn, 4n), ss))) : String}) -> {Model.bytes_of(t1) == over(bb, dn, Model.take_s(kn, Lane.drop_s(sn, ss))) : String}:
  %Equal.sym(Nat, dn, Nat.mul(dkn, 4n), edd) : {Model.bytes_of(t1) == over(bb, _, Model.take_s(kn, Lane.drop_s(sn, ss))) : String}
  %Equal.sym(Nat, kn, Nat.mul(wn, 4n), ekn) : {Model.bytes_of(t1) == over(bb, Nat.mul(dkn, 4n), Model.take_s(_, Lane.drop_s(sn, ss))) : String}
  %Equal.sym(Nat, sn, Nat.mul(skn, 4n), ess) : {Model.bytes_of(t1) == over(bb, Nat.mul(dkn, 4n), Model.take_s(Nat.mul(wn, 4n), Lane.drop_s(_, ss))) : String}
  e1raw

def shift_e1(+bb: String, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +w: U32, +lo: U32, +k0: U32, +kd0: U32, +dn: Nat, +kn: Nat, +sn: Nat, +r: Nat, +ehi: {U32.to_nat(U32.sub(32, lo)) == Nat.sub(32n, U32.to_nat(lo)) : Nat}, +elo: {Nat.mul(r, 8n) == U32.to_nat(lo) : Nat}, +edd: {dn == Nat.mul(U32.to_nat(kd0), 4n) : Nat}, +ekn: {kn == Nat.mul(U32.to_nat(w), 4n) : Nat}, +ers: {Nat.add(Nat.mul(U32.to_nat(k0), 4n), r) == sn : Nat}, e1raw: {Model.bytes_of(Packed.copy.shift(U32.to_nat(w), src, dst, Nat.mul(r, 8n), Nat.sub(32n, Nat.mul(r, 8n)), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, Nat.mul(U32.to_nat(kd0), 4n), Model.take_s(Nat.mul(U32.to_nat(w), 4n), Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(k0), 4n), r), Model.bytes_of(src)))) : String}) -> {Model.bytes_of(Packed.copy.shift.at(w, lo, k0, kd0, src, dst)) == over(bb, dn, Model.take_s(kn, Lane.drop_s(sn, Model.bytes_of(src)))) : String}:
  +wn = U32.to_nat(w)
  +ss = Model.bytes_of(src)
  %Equal.sym(Nat, U32.to_nat(U32.sub(32, lo)), Nat.sub(32n, U32.to_nat(lo)), ehi) : {Model.bytes_of(Packed.copy.shift(wn, src, dst, U32.to_nat(lo), _, Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, dn, Model.take_s(kn, Lane.drop_s(sn, ss))) : String}
  %elo : {Model.bytes_of(Packed.copy.shift(wn, src, dst, _, Nat.sub(32n, _), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, dn, Model.take_s(kn, Lane.drop_s(sn, ss))) : String}
  %Equal.sym(Nat, dn, Nat.mul(U32.to_nat(kd0), 4n), edd) : {Model.bytes_of(Packed.copy.shift(wn, src, dst, Nat.mul(r, 8n), Nat.sub(32n, Nat.mul(r, 8n)), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, _, Model.take_s(kn, Lane.drop_s(sn, ss))) : String}
  %Equal.sym(Nat, kn, Nat.mul(wn, 4n), ekn) : {Model.bytes_of(Packed.copy.shift(wn, src, dst, Nat.mul(r, 8n), Nat.sub(32n, Nat.mul(r, 8n)), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, Nat.mul(U32.to_nat(kd0), 4n), Model.take_s(_, Lane.drop_s(sn, ss))) : String}
  %ers : {Model.bytes_of(Packed.copy.shift(wn, src, dst, Nat.mul(r, 8n), Nat.sub(32n, Nat.mul(r, 8n)), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)))) == over(bb, Nat.mul(U32.to_nat(kd0), 4n), Model.take_s(Nat.mul(wn, 4n), Lane.drop_s(_, ss))) : String}
  e1raw

# A word-aligned destination: whole words (shifted when the source is not aligned), then the tail bytes.
def pick_model(sa: Bool, +m: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Bound.shape(ds, Packed.as_bits(src)) & Bound.shape(ds, Packed.as_bits(src)), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +ea: {U32.is_eq(U32.and(s, 3), 0) == sa : Bool}, +ed: {U32.and(d, 3) == 0 : U32}, +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit)) -> {Model.bytes_of(Packed.copy.pick(sa, m, src, dst, s, d)) == over(Model.bytes_of(dst), U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  match sa:
    case True{}:
      (s1, s2) = hsrc
      (d1, dr) = hdst
      (d2, d3) = dr
      +ss = Model.bytes_of(src)
      +bb = Model.bytes_of(dst)
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      +wn = U32.to_nat(w)
      +kn = U32.to_nat(k)
      +mn = U32.to_nat(m)
      +sn = U32.to_nat(s)
      +dn = U32.to_nat(d)
      +k0 = U32.shrn(s, 2n)
      +kd0 = U32.shrn(d, 2n)
      +skn = U32.to_nat(k0)
      +dkn = U32.to_nat(kd0)
      +hm = MNat.lt_of_le_of_lt(mn, Nat.add(sn, mn), limit, MNat.le_add_left(mn, sn), us)
      +ekn : {kn == Nat.mul(wn, 4n) : Nat} = Packed.copied_block_nat(m, limit, hm, hu)
      +hkm : MNat.le(kn, mn) = (%Equal.sym(Nat, kn, Nat.mul(wn, 4n), ekn) : MNat.le(_, mn); Packed.copied_words_cover(m))
      +edd : {dn == Nat.mul(dkn, 4n) : Nat} = Packed.aligned_nat(d, ed)
      +ess : {sn == Nat.mul(skn, 4n) : Nat} = Packed.aligned_nat(s, Lane.is_eq_true(U32.and(s, 3), 0, ea))
      +cw = words_bound(skn, wn, sn, kn, mn, Lemmas.pow2(ds), ess, ekn, hkm, cs)
      +cdw = words_bound(dkn, wn, dn, kn, mn, Lemmas.pow2(dd), edd, ekn, hkm, cd)
      +t1 = Packed.copy.words(wn, src, dst, k0, kd0, Tree.read(U32, src, k0))
      +e1raw = words_model(wn, ds, dd, src, dst, k0, kd0, Model.triple(ds, src, s1), Model.triple(dd, dst, d1), hds, hdd, cw, cdw)
      +e1 = words_e1(bb, ss, t1, dn, dkn, kn, wn, sn, skn, edd, ekn, ess, e1raw)
      +hbb = bytes_fit(dd, dst, d2, dn, mn, cd)
      ht1 = Model.triple(dd, t1, Packed.copy.words_shape(wn, dd, src, dst, k0, kd0, Tree.read(U32, src, k0), d3))
      tail_model(m, k, ds, dd, src, t1, s, d, Model.triple(ds, src, s2), ht1, hds, hdd, hkm, cs, cd, limit, hu, us, ud, bb, hbb, e1)
    case False{}:
      (s1, s2) = hsrc
      (d1, dr) = hdst
      (d2, d3) = dr
      +ss = Model.bytes_of(src)
      +bb = Model.bytes_of(dst)
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      +wn = U32.to_nat(w)
      +kn = U32.to_nat(k)
      +mn = U32.to_nat(m)
      +sn = U32.to_nat(s)
      +dn = U32.to_nat(d)
      +k0 = U32.shrn(s, 2n)
      +kd0 = U32.shrn(d, 2n)
      +skn = U32.to_nat(k0)
      +dkn = U32.to_nat(kd0)
      +lo = U32.mul(U32.and(s, 3), 8)
      +r = U32.to_nat(U32.and(s, 3))
      +hm = MNat.lt_of_le_of_lt(mn, Nat.add(sn, mn), limit, MNat.le_add_left(mn, sn), us)
      +ekn : {kn == Nat.mul(wn, 4n) : Nat} = Packed.copied_block_nat(m, limit, hm, hu)
      +hkm : MNat.le(kn, mn) = (%Equal.sym(Nat, kn, Nat.mul(wn, 4n), ekn) : MNat.le(_, mn); Packed.copied_words_cover(m))
      +edd : {dn == Nat.mul(dkn, 4n) : Nat} = Packed.aligned_nat(d, ed)
      +h0 : MNat.lt(0n, r) = MNat.pos_of_ne_zero(r, Equal.trans(Bool, Nat.is_eq(r, 0n), U32.is_eq(U32.and(s, 3), 0), False{}, Equal.sym(Bool, U32.is_eq(U32.and(s, 3), 0), Nat.is_eq(r, 0n), Lemmas.u32_is_eq_nat(U32.and(s, 3), 0)), ea))
      +h4 = lane_lt(s)
      +elo = lane_lo(s)
      +hlo : MNat.le(U32.to_nat(lo), 32n) = (%elo : MNat.le(_, 32n); MNat.mul_le_mul_right(r, 4n, 8n, MNat.le_of_lt(r, 4n, h4)))
      +ehi : {U32.to_nat(U32.sub(32, lo)) == Nat.sub(32n, U32.to_nat(lo)) : Nat} = Lemmas.u32_sub_nat(32, lo, hlo)
      +ers : {sn == Nat.add(Nat.mul(skn, 4n), r) : Nat} = Equal.sym(Nat, Nat.add(Nat.mul(skn, 4n), r), sn, Packed.index_nat(s))
      +cw = shift_bound(r, skn, wn, sn, kn, mn, Lemmas.pow2(ds), ers, ekn, hkm, cs)
      +cdw = words_bound(dkn, wn, dn, kn, mn, Lemmas.pow2(dd), edd, ekn, hkm, cd)
      +t1 = Packed.copy.shift.at(w, lo, k0, kd0, src, dst)
      +e1raw = shift_model(wn, r, ds, dd, src, dst, k0, kd0, Model.triple(ds, src, s1), Model.triple(dd, dst, d1), hds, hdd, h0, h4, cw, cdw)
      +e1 = shift_e1(bb, src, dst, w, lo, k0, kd0, dn, kn, sn, r, ehi, elo, edd, ekn, Packed.index_nat(s), e1raw)
      +hbb = bytes_fit(dd, dst, d2, dn, mn, cd)
      ht1 = Model.triple(dd, t1, Packed.copy.shift_shape(wn, dd, src, dst, U32.to_nat(lo), U32.to_nat(U32.sub(32, lo)), Tree.read(U32, src, k0), U32.add(k0, 1), kd0, Tree.read(U32, src, U32.add(k0, 1)), d3))
      tail_model(m, k, ds, dd, src, t1, s, d, Model.triple(ds, src, s2), ht1, hds, hdd, hkm, cs, cd, limit, hu, us, ud, bb, hbb, e1)

# The first word boundary after d is 4 - d % 4 bytes on.
def lead_nat(+d: U32) -> {Nat.add(U32.to_nat(U32.and(d, 3)), U32.to_nat(U32.sub(4, U32.and(d, 3)))) == 4n : Nat}:
  +r = U32.to_nat(U32.and(d, 3))
  +h = MNat.le_of_lt(r, 4n, lane_lt(d))
  %Equal.sym(Nat, U32.to_nat(U32.sub(4, U32.and(d, 3))), Nat.sub(4n, r), Lemmas.u32_sub_nat(4, U32.and(d, 3), h)) : {Nat.add(r, _) == 4n : Nat}
  MNat.add_sub_of_le(r, 4n, h)

def lead_sum(+d: U32) -> {Nat.add(U32.to_nat(d), U32.to_nat(U32.sub(4, U32.and(d, 3)))) == Nat.add(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), 0n) : Nat}:
  +q4 = Nat.mul(U32.to_nat(U32.shrn(d, 2n)), 4n)
  +r = U32.to_nat(U32.and(d, 3))
  +h = U32.to_nat(U32.sub(4, U32.and(d, 3)))
  %Packed.index_nat(d) : {Nat.add(_, h) == Nat.add(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), 0n) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(q4, r), h), Nat.add(q4, Nat.add(r, h)), Nat.add(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), 0n), MNat.add_assoc(q4, r, h),
    (%Equal.sym(Nat, Nat.add(r, h), 4n, lead_nat(d)) : {Nat.add(q4, _) == Nat.add(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), 0n) : Nat}
     %Equal.sym(Nat, Nat.add(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), 0n), Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n), MNat.add_zero(Nat.mul(1n+U32.to_nat(U32.shrn(d, 2n)), 4n))) : {Nat.add(q4, 4n) == _ : Nat}
     MNat.add_comm(q4, 4n)))

def blocks_aligned(+n: U32, +q: Nat, +e: {U32.to_nat(n) == Nat.add(Nat.mul(q, 4n), 0n) : Nat}) -> {U32.and(n, 3) == 0 : U32}:
  Packed.index_lane_sum(n, 0, q,
    Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Nat.div(U32.to_nat(n), 4n), q, Field.shrn_nat(n, 2n),
      (%Equal.sym(Nat, U32.to_nat(n), Nat.add(Nat.mul(q, 4n), 0n), e) : {Nat.div(_, 4n) == q : Nat}
       Equal.trans(Nat, Nat.div(Nat.add(Nat.mul(q, 4n), 0n), 4n), Nat.add(q, 0n), q, Packed.div4_blocks(q, 0n), MNat.add_zero(q)))),
    e)

def lead_aligned.of(+d: U32, +k: U32, +q: Nat, e: {Nat.add(U32.to_nat(d), U32.to_nat(k)) == Nat.add(Nat.mul(q, 4n), 0n) : Nat}, h: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(k)), Lemmas.pow2(32n))) -> {U32.and(U32.add(d, k), 3) == 0 : U32}:
  blocks_aligned(U32.add(d, k), q, Equal.trans(Nat, U32.to_nat(U32.add(d, k)), Nat.add(U32.to_nat(d), U32.to_nat(k)), Nat.add(Nat.mul(q, 4n), 0n), Lemmas.u32_add_nat(d, k, h), e))

def lead_aligned(+d: U32, h: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(U32.sub(4, U32.and(d, 3)))), Lemmas.pow2(32n))) -> {U32.and(U32.add(d, U32.sub(4, U32.and(d, 3))), 3) == 0 : U32}:
  lead_aligned.of(d, U32.sub(4, U32.and(d, 3)), 1n+U32.to_nat(U32.shrn(d, 2n)), lead_sum(d), h)

def lead_le(+m: U32, +d: U32, h: {U32.is_lt(m, 8) == False{} : Bool}) -> MNat.le(U32.to_nat(U32.sub(4, U32.and(d, 3))), U32.to_nat(m)):
  +k = U32.to_nat(U32.sub(4, U32.and(d, 3)))
  +r = U32.to_nat(U32.and(d, 3))
  +h8 : MNat.le(8n, U32.to_nat(m)) = MNat.le_of_not_lt(U32.to_nat(m), 8n, (%Lemmas.u32_is_lt_nat(m, 8) : {_ == False{} : Bool}; h))
  +h4 : MNat.le(k, 4n) = (%lead_nat(d) : MNat.le(k, _); MNat.le_add_left(k, r))
  MNat.le_trans(k, 4n, U32.to_nat(m), h4, MNat.le_trans(4n, 8n, U32.to_nat(m), {==}, h8))

# An unaligned destination: the bytes up to its word boundary, then the rest from there.
def lead_model(short: Bool, +m: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Model.Shape3(ds, src), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +ea: {U32.is_lt(m, 8) == short : Bool}, +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit)) -> {Model.bytes_of(Packed.copy.lead(short, m, src, dst, s, d)) == over(Model.bytes_of(dst), U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  match short:
    case True{}:
      go_model(U32.to_nat(m), ds, dd, src, dst, s, d, hsrc, hdst, hds, hdd, cs, cd, limit, hu, us, ud)
    case False{}:
      (s1, sr) = hsrc
      (s2, s3) = sr
      (d1, dr) = hdst
      (d2, d3) = dr
      +k = U32.sub(4, U32.and(d, 3))
      +t1 = Packed.copy.bytes(k, src, dst, s, d)
      +sn = U32.to_nat(s)
      +dn = U32.to_nat(d)
      +mn = U32.to_nat(m)
      +kn = U32.to_nat(k)
      +cap = Nat.mul(Lemmas.pow2(ds), 4n)
      +capd = Nat.mul(Lemmas.pow2(dd), 4n)
      +hkm = lead_le(m, d, ea)
      +hsk = MNat.add_le_add_left(kn, mn, sn, hkm)
      +hdk = MNat.add_le_add_left(kn, mn, dn, hkm)
      +ukd = MNat.lt_of_le_of_lt(Nat.add(dn, kn), Nat.add(dn, mn), limit, hdk, ud)
      +e1 = go_model(kn, ds, dd, src, dst, s, d, Model.triple(ds, src, s1), Model.triple(dd, dst, d1), hds, hdd,
        MNat.le_trans(Nat.add(sn, kn), Nat.add(sn, mn), cap, hsk, cs), MNat.le_trans(Nat.add(dn, kn), Nat.add(dn, mn), capd, hdk, cd),
        limit, hu, MNat.lt_of_le_of_lt(Nat.add(sn, kn), Nat.add(sn, mn), limit, hsk, us), ukd)
      +es = rest_end(m, k, s, limit, hu, hkm, us)
      +ed = rest_end(m, k, d, limit, hu, hkm, ud)
      join_model(Packed.copy.pick(U32.is_eq(U32.and(U32.add(s, k), 3), 0), U32.sub(m, k), src, t1, U32.add(s, k), U32.add(d, k)), m, k, ds, dd, src, t1, s, d, s2,
        hds, hdd, hkm, cs, cd, limit, hu, us, ud, Model.bytes_of(dst), bytes_fit(dd, dst, d2, dn, mn, cd), e1,
        pick_model(U32.is_eq(U32.and(U32.add(s, k), 3), 0), U32.sub(m, k), ds, dd, src, t1, U32.add(s, k), U32.add(d, k), Bound.shape_copy(ds, Packed.as_bits(src), s3),
          Model.triple(dd, t1, Packed.copy.go_shape(kn, dd, src, dst, s, d, Packed.peek(src, s), d3)), hds, hdd, {==}, lead_aligned(d, MNat.lt_of_lt_of_le(Nat.add(dn, kn), limit, Lemmas.pow2(32n), ukd, hu)),
          rest_fits(m, k, s, cap, es, cs), rest_fits(m, k, d, capd, ed, cd), limit, hu, rest_small(m, k, s, limit, es, us), rest_small(m, k, d, limit, ed, ud)))

def dst_model(aligned: Bool, +m: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Bound.shape(ds, Packed.as_bits(src)) & Bound.shape(ds, Packed.as_bits(src)), hdst: Model.Shape3(dd, dst), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +ea: {U32.is_eq(U32.and(d, 3), 0) == aligned : Bool}, +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit)) -> {Model.bytes_of(Packed.copy.dst(aligned, m, src, dst, s, d)) == over(Model.bytes_of(dst), U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  match aligned:
    case False{}:
      (s1, s2) = hsrc
      lead_model(U32.is_lt(m, 8), m, ds, dd, src, dst, s, d, Model.triple(ds, src, s1), hdst, hds, hdd, {==}, cs, cd, limit, hu, us, ud)
    case True{}:
      pick_model(U32.is_eq(U32.and(s, 3), 0), m, ds, dd, src, dst, s, d, hsrc, hdst, hds, hdd, {==}, Lane.is_eq_true(U32.and(d, 3), 0, ea), cs, cd, limit, hu, us, ud)

# copy lays m bytes of src from s over dst at d, through whichever path it takes.
def copy_model(+m: U32, +ds: Nat, +dd: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, hsrc: Bound.shape(ds, Packed.as_bits(src)), hdst: Bound.shape(dd, Packed.as_bits(dst)), +hds: MNat.lt(ds, 31n), +hdd: MNat.lt(dd, 31n), +cs: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(ds), 4n)), +cd: MNat.le(Nat.add(U32.to_nat(d), U32.to_nat(m)), Nat.mul(Lemmas.pow2(dd), 4n)), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), limit), +ud: MNat.lt(Nat.add(U32.to_nat(d), U32.to_nat(m)), limit)) -> {Model.bytes_of(Packed.copy(m, src, dst, s, d)) == over(Model.bytes_of(dst), U32.to_nat(d), Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(s), Model.bytes_of(src)))) : String}:
  dst_model(U32.is_eq(U32.and(d, 3), 0), m, ds, dd, src, dst, s, d, Bound.shape_copy(ds, Packed.as_bits(src), hsrc), Model.triple(dd, dst, hdst), hds, hdd, {==}, cs, cd, limit, hu, us, ud)
