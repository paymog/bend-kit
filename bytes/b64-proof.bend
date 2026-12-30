# from_base64 makes canonical buffers, and from_base64(to_base64(b)) == Some{b} for canonical b.
import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./lane-proof.bend as Lane
import ./put-proof.bend as Put
import ./hex-proof.bend as Hex
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# b64.put on the tree model.
def b64put_t(full: Bool, +t: Tree.Tree<U32>, +o: U32, +w: U32, +v: U32) -> Tree.Tree<U32>:
  match full:
    case True{}:
      Put.put.go(U32.to_nat(w), t, (o + w - 1 : U32), False{}, U32.shrn(v, U32.to_nat(((3 - w) * 8 : U32))))
    case False{}:
      t

def b64put_bridge(full: Bool, +t: Tree.Tree<U32>, +o: U32, +w: U32, +v: U32) -> {Bytes.b64.put(full, Tree.reify(U32, t), o, w, v) == Tree.reify(U32, b64put_t(full, t, o, w, v)) : Array<U32>}:
  match full:
    case True{}:
      Put.put.go_bridge(U32.to_nat(w), t, (o + w - 1 : U32), False{}, U32.shrn(v, U32.to_nat(((3 - w) * 8 : U32))))
    case False{}:
      {==}

# unb64.go on the tree model, and its flag apart.
def unb64_t(s: String, +t: Tree.Tree<U32>, +i: U32, +v: U32, +len: U32) -> Tree.Tree<U32>:
  match s:
    case SNil{}:
      t
    case SCon{Chr{+c}, rest}:
      +v2 = ((v << 6n) .|. (Bytes.b64.val(c) .&. 63) : U32)
      +o = ((i >> 2n) * 3 : U32)
      unb64_t(rest, b64put_t(U32.is_eq((i .&. 3 : U32), 3), t, o, U32.min(3, (len - o : U32)), v2), (i + 1 : U32), v2, len)

def unb64_ok(s: String, +i: U32, +ok: Bool, +body: U32) -> Bool:
  match s:
    case SNil{}:
      ok
    case SCon{Chr{+c}, rest}:
      +d = Bytes.b64.val(c)
      unb64_ok(rest, (i + 1 : U32), Bool.and(ok, Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(d, 64), U32.is_eq(d, 64))), body)

def unb64_bridge(+s: String, +t: Tree.Tree<U32>, +i: U32, +v: U32, +ok: Bool, +len: U32, +body: U32) -> {Bytes.unb64.go(s, Tree.reify(U32, t), i, v, ok, len, body) == (Tree.reify(U32, unb64_t(s, t, i, v, len)), unb64_ok(s, i, ok, body)) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      +d = Bytes.b64.val(c)
      +v2 = ((v << 6n) .|. (d .&. 63) : U32)
      +o = ((i >> 2n) * 3 : U32)
      +full = U32.is_eq((i .&. 3 : U32), 3)
      +w = U32.min(3, (len - o : U32))
      +good = Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(d, 64), U32.is_eq(d, 64))
      %Equal.sym(Array<U32>, Bytes.b64.put(full, Tree.reify(U32, t), o, w, v2), Tree.reify(U32, b64put_t(full, t, o, w, v2)), b64put_bridge(full, t, o, w, v2)) : {Bytes.unb64.go(rest, _, (i + 1 : U32), v2, Bool.and(ok, good), len, body) == (Tree.reify(U32, unb64_t(s, t, i, v, len)), unb64_ok(s, i, ok, body)) : Array<U32> & Bool}
      unb64_bridge(rest, b64put_t(full, t, o, w, v2), (i + 1 : U32), v2, Bool.and(ok, good), len, body)

def min_le.pick(c: Bool, +a: U32, +b: U32, ec: {U32.is_lt(a, b) == c : Bool}) -> MNat.le(U32.to_nat(Bool.pick(U32, c, a, b)), U32.to_nat(b)):
  match c:
    case True{}:
      MNat.le_of_lt(U32.to_nat(a), U32.to_nat(b), Bound.u32_lt_bound(a, b, ec))
    case False{}:
      MNat.le_refl(U32.to_nat(b))

def min_le(+a: U32, +b: U32) -> MNat.le(U32.to_nat(U32.min(a, b)), U32.to_nat(b)):
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), Lane.min_pick(a, b)) : MNat.le(U32.to_nat(_), U32.to_nat(b))
  min_le.pick(U32.is_lt(a, b), a, b, {==})

# A group write at o = 3(i/4) stays below len while i < 4q and 3q <= len + 2.
def b64put_canon(full: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +q: Nat, +h: Put.Canon(len, t), +hlt: MNat.lt(U32.to_nat(i), Nat.mul(q, 4n)), +hq: MNat.le(Nat.mul(q, 3n), Nat.add(U32.to_nat(len), 2n)), +hw: MNat.lt(Nat.mul(q, 4n), Lemmas.pow2(32n)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, b64put_t(full, t, ((i >> 2n) * 3 : U32), U32.min(3, (len - ((i >> 2n) * 3 : U32) : U32)), v)):
  match full:
    case False{}:
      h
    case True{}:
      +o = ((i >> 2n) * 3 : U32)
      +m = U32.to_nat((i >> 2n : U32))
      +ln = U32.to_nat(len)
      +hm : MNat.lt(m, q) = Packed.div4_lt(i, q, hlt)
      +hm3 : MNat.le(Nat.mul(1n+m, 3n), Nat.mul(q, 3n)) = MNat.mul_le_mul_right(1n+m, q, 3n, MNat.succ_le_of_lt(m, q, hm))
      +h34 : MNat.le(Nat.mul(q, 3n), Nat.mul(q, 4n)) = MNat.mul_le_mul_left(3n, 4n, q, {==})
      +hmq : MNat.le(Nat.mul(m, 3n), Nat.mul(q, 4n)) = MNat.le_trans(Nat.mul(m, 3n), Nat.mul(1n+m, 3n), Nat.mul(q, 4n), MNat.le_add_left(Nat.mul(m, 3n), 3n), MNat.le_trans(Nat.mul(1n+m, 3n), Nat.mul(q, 3n), Nat.mul(q, 4n), hm3, h34))
      +hmw : MNat.lt(Nat.mul(m, U32.to_nat(3)), Lemmas.pow2(32n)) = Hex.lt_rw(Nat.mul(m, 3n), Nat.mul(m, U32.to_nat(3)), Lemmas.pow2(32n), {==}, MNat.lt_of_le_of_lt(Nat.mul(m, 3n), Nat.mul(q, 4n), Lemmas.pow2(32n), hmq, hw))
      +eo : {U32.to_nat(o) == Nat.mul(m, 3n) : Nat} = Lemmas.u32_mul_nat((i >> 2n : U32), 3, hmw)
      +h1 : MNat.le(Nat.add(3n, Nat.mul(m, 3n)), Nat.add(ln, 2n)) = MNat.le_trans(Nat.mul(1n+m, 3n), Nat.mul(q, 3n), Nat.add(ln, 2n), hm3, hq)
      +h2 : MNat.le(Nat.add(3n, Nat.mul(m, 3n)), Nat.add(2n, ln)) = (%MNat.add_comm(ln, 2n) : MNat.le(Nat.add(3n, Nat.mul(m, 3n)), _); h1)
      +h3 : MNat.le(1n+Nat.mul(m, 3n), ln) = MNat.le_of_succ_le_succ(1n+Nat.mul(m, 3n), ln, MNat.le_of_succ_le_succ(2n+Nat.mul(m, 3n), 1n+ln, h2))
      +ho : MNat.le(1n+U32.to_nat(o), ln) = (%Equal.sym(Nat, U32.to_nat(o), Nat.mul(m, 3n), eo) : MNat.le(1n+_, ln); h3)
      +hol : MNat.le(U32.to_nat(o), ln) = MNat.le_of_lt(U32.to_nat(o), ln, MNat.lt_of_succ_le(U32.to_nat(o), ln, ho))
      +d = (len - o : U32)
      +ed : {U32.to_nat(d) == Nat.sub(ln, U32.to_nat(o)) : Nat} = Lemmas.u32_sub_nat(len, o, hol)
      +w = U32.min(3, d)
      +tw = U32.to_nat(w)
      +to = U32.to_nat(o)
      +hwd : MNat.le(tw, Nat.sub(ln, to)) = (%ed : MNat.le(tw, _); min_le(3, d))
      +hsum : MNat.le(Nat.add(to, tw), ln) = MNat.le_trans(Nat.add(to, tw), Nat.add(to, Nat.sub(ln, to)), ln, MNat.add_le_add_left(tw, Nat.sub(ln, to), to, hwd),
        (%MNat.add_sub_of_le(to, ln, hol) : MNat.le(Nat.add(to, Nat.sub(ln, to)), _); MNat.le_refl(Nat.add(to, Nat.sub(ln, to)))))
      +es : {U32.to_nat(U32.add(o, w)) == Nat.add(to, tw) : Nat} = Lemmas.u32_add_nat(o, w, MNat.lt_of_le_of_lt(Nat.add(to, tw), ln, Lemmas.pow2(32n), hsum, Lemmas.u32_to_nat_lt(len)))
      +hs : MNat.le(U32.to_nat(U32.add(o, w)), ln) = (%Equal.sym(Nat, U32.to_nat(U32.add(o, w)), Nat.add(to, tw), es) : MNat.le(_, ln); hsum)
      Put.put.go_canon(tw, len, t, (o + w - 1 : U32), False{}, U32.shrn(v, U32.to_nat(((3 - w) * 8 : U32))), h, Put.fits_end(tw, len, U32.add(o, w), to, es, hs), limit, hn, hu)

# Every group write of unb64.go stays below len while i + |s| <= 4q.
def unb64_canon(s: String, +len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +q: Nat, +h: Put.Canon(len, t), +hk: MNat.le(Nat.add(U32.to_nat(i), String.length(s)), Nat.mul(q, 4n)), +hq: MNat.le(Nat.mul(q, 3n), Nat.add(U32.to_nat(len), 2n)), +hw: MNat.lt(Nat.mul(q, 4n), Lemmas.pow2(32n)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, unb64_t(s, t, i, v, len)):
  match s:
    case SNil{}:
      h
    case SCon{Chr{+c}, +rest}:
      +k = U32.to_nat(i)
      +lr = String.length(rest)
      +q4 = Nat.mul(q, 4n)
      +h1 : MNat.le(1n+Nat.add(k, lr), q4) = (%MNat.add_succ(k, lr) : MNat.le(_, q4); hk)
      +hk1 : MNat.le(1n+k, q4) = MNat.le_trans(1n+k, 1n+Nat.add(k, lr), q4, MNat.succ_le_succ(k, Nat.add(k, lr), MNat.le_add_right(k, lr)), h1)
      +e1 = Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+k, q4, Lemmas.pow2(32n), hk1, hw))
      +hk2 : MNat.le(Nat.add(U32.to_nat((i + 1 : U32)), lr), q4) = (%Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+k, e1) : MNat.le(Nat.add(_, lr), q4); h1)
      +v2 = ((v << 6n) .|. (Bytes.b64.val(c) .&. 63) : U32)
      +o = ((i >> 2n) * 3 : U32)
      +full = U32.is_eq((i .&. 3 : U32), 3)
      unb64_canon(rest, len, b64put_t(full, t, o, U32.min(3, (len - o : U32)), v2), (i + 1 : U32), v2, q, b64put_canon(full, len, t, i, v2, q, h, MNat.lt_of_succ_le(k, q4, hk1), hq, hw, limit, hn, hu), hk2, hq, hw, limit, hn, hu)

def pads_nil(+s: String, e: {String.length(s) == 0n : Nat}) -> {Bytes.b64.pads(s, 0) == 0 : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      Empty.absurd({Bytes.b64.pads(SCon{c, t}, 0) == 0 : U32}, MBool.false_ne_true()(Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), String.length(SCon{c, t}), 0n, e)))

# At most two pads fit in 3q bytes: q = 0 only for the empty string.
def pads_le(qq: Nat, +s: String, eqq: {Nat.mul(qq, 4n) == String.length(s) : Nat}, hp: MNat.le(U32.to_nat(Bytes.b64.pads(s, 0)), 2n)) -> MNat.le(U32.to_nat(Bytes.b64.pads(s, 0)), Nat.mul(qq, 3n)):
  match qq:
    case 0n:
      %Equal.sym(U32, Bytes.b64.pads(s, 0), 0, pads_nil(s, Equal.sym(Nat, 0n, String.length(s), eqq))) : MNat.le(U32.to_nat(_), 0n)
      {==}
    case 1n++r:
      MNat.le_trans(U32.to_nat(Bytes.b64.pads(s, 0)), 2n, Nat.mul(1n+r, 3n), hp, MNat.le_trans(2n, 3n, Nat.add(3n, Nat.mul(r, 3n)), {==}, MNat.le_add_right(3n, Nat.mul(r, 3n))))

def b64_canon(ok: Bool, +s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +eo: {Bool.and(U32.is_eq((Bytes.count(s, 0) .&. 3 : U32), 0), U32.is_le(Bytes.b64.pads(s, 0), 2)) == ok : Bool}) -> {Hex.dc(Bytes.unb64.if(ok, s, Bytes.count(s, 0), Bytes.b64.pads(s, 0))) == True{} : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = Bytes.count(s, 0)
      +pads = Bytes.b64.pads(s, 0)
      +x = U32.to_nat(n)
      +ls = String.length(s)
      +en : {x == ls : Nat} = Packed.canonical_length(s, limit, hn, hu)
      +e1 = Model.and_left(U32.is_eq((n .&. 3 : U32), 0), U32.is_le(pads, 2), eo)
      +e2 = Model.and_right(U32.is_eq((n .&. 3 : U32), 0), U32.is_le(pads, 2), eo)
      +e0 : {U32.to_nat((n .&. 3 : U32)) == 0n : Nat} = Equal.cong(U32, Nat, y => U32.to_nat(y), (n .&. 3 : U32), 0, Packed.u32_eq_true((n .&. 3 : U32), 0, e1))
      +em : {Nat.mod(x, 4n) == 0n : Nat} = Equal.trans(Nat, Nat.mod(x, 4n), U32.to_nat((n .&. 3 : U32)), 0n, Equal.sym(Nat, U32.to_nat((n .&. 3 : U32)), Nat.mod(x, 4n), Field.mask_mod(n, 2, {==})), e0)
      +q = U32.to_nat((n >> 2n : U32))
      +e4 : {Nat.mul(q, 4n) == x : Nat} = (
        %Equal.sym(Nat, q, Nat.div(x, 4n), Field.shrn_nat(n, 2n)) : {Nat.mul(_, 4n) == x : Nat}
        %MNat.add_zero(Nat.mul(Nat.div(x, 4n), 4n)) : {_ == x : Nat}
        %em : {Nat.add(Nat.mul(Nat.div(x, 4n), 4n), _) == x : Nat}
        MNat.div_mod_eq(x, 3n))
      +e4s : {Nat.mul(q, 4n) == ls : Nat} = Equal.trans(Nat, Nat.mul(q, 4n), x, ls, e4, en)
      +hw : MNat.lt(Nat.mul(q, 4n), Lemmas.pow2(32n)) = Hex.lt_rw(x, Nat.mul(q, 4n), Lemmas.pow2(32n), Equal.sym(Nat, Nat.mul(q, 4n), x, e4), Lemmas.u32_to_nat_lt(n))
      +p = U32.to_nat(pads)
      +hp : MNat.le(p, 2n) = (%Lemmas.u32_is_le_nat(pads, 2) : {_ == True{} : Bool}; e2)
      +h34 : MNat.le(Nat.mul(q, 3n), Nat.mul(q, 4n)) = MNat.mul_le_mul_left(3n, 4n, q, {==})
      +m3 = ((n >> 2n) * 3 : U32)
      +em3 : {U32.to_nat(m3) == Nat.mul(q, 3n) : Nat} = Lemmas.u32_mul_nat((n >> 2n : U32), 3, Hex.lt_rw(Nat.mul(q, 3n), Nat.mul(q, U32.to_nat(3)), Lemmas.pow2(32n), {==}, MNat.lt_of_le_of_lt(Nat.mul(q, 3n), Nat.mul(q, 4n), Lemmas.pow2(32n), h34, hw)))
      +hpm : MNat.le(p, Nat.mul(q, 3n)) = pads_le(q, s, e4s, hp)
      +len = (m3 - pads : U32)
      +l = U32.to_nat(len)
      +elen : {l == Nat.sub(Nat.mul(q, 3n), p) : Nat} = Equal.trans(Nat, l, Nat.sub(U32.to_nat(m3), p), Nat.sub(Nat.mul(q, 3n), p),
        Lemmas.u32_sub_nat(m3, pads, (%Equal.sym(Nat, U32.to_nat(m3), Nat.mul(q, 3n), em3) : MNat.le(p, _); hpm)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, p), U32.to_nat(m3), Nat.mul(q, 3n), em3))
      +e5 : {Nat.add(p, l) == Nat.mul(q, 3n) : Nat} = (%Equal.sym(Nat, l, Nat.sub(Nat.mul(q, 3n), p), elen) : {Nat.add(p, _) == Nat.mul(q, 3n) : Nat}; MNat.add_sub_of_le(p, Nat.mul(q, 3n), hpm))
      +hq : MNat.le(Nat.mul(q, 3n), Nat.add(l, 2n)) = (%e5 : MNat.le(_, Nat.add(l, 2n)); %Equal.sym(Nat, Nat.add(l, 2n), Nat.add(2n, l), MNat.add_comm(l, 2n)) : MNat.le(Nat.add(p, l), _); MNat.add_le_add_right(p, 2n, l, hp))
      +hll : MNat.le(l, Nat.mul(q, 4n)) = (%Equal.sym(Nat, l, Nat.sub(Nat.mul(q, 3n), p), elen) : MNat.le(_, Nat.mul(q, 4n)); MNat.le_trans(Nat.sub(Nat.mul(q, 3n), p), Nat.mul(q, 3n), Nat.mul(q, 4n), MNat.sub_le(Nat.mul(q, 3n), p), h34))
      +hq4 : MNat.le(Nat.mul(q, 4n), ls) = (%e4s : MNat.le(Nat.mul(q, 4n), _); MNat.le_refl(Nat.mul(q, 4n)))
      +hnl : MNat.lt(Nat.add(l, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(l, 3n), Nat.add(ls, 3n), limit, MNat.add_le_add_right(l, ls, 3n, MNat.le_trans(l, Nat.mul(q, 4n), ls, hll, hq4)), hn)
      +hk0 : MNat.le(Nat.add(U32.to_nat(0), ls), Nat.mul(q, 4n)) = (%Equal.sym(Nat, Nat.mul(q, 4n), ls, e4s) : MNat.le(ls, _); MNat.le_refl(ls))
      +body = (n - pads : U32)
      %Packed.fresh_bridge(Bytes.depth(Bytes.words(len))) : {Hex.dc(Bytes.decoded(len, Bytes.unb64.go(s, _, 0, 0, True{}, len, body))) == True{} : Bool}
      %Equal.sym(Array<U32> & Bool, Bytes.unb64.go(s, Tree.reify(U32, Packed.alloc(len)), 0, 0, True{}, len, body), (Tree.reify(U32, unb64_t(s, Packed.alloc(len), 0, 0, len)), unb64_ok(s, 0, True{}, body)), unb64_bridge(s, Packed.alloc(len), 0, 0, True{}, len, body)) : {Hex.dc(Bytes.decoded(len, _)) == True{} : Bool}
      Hex.decoded_canon(unb64_ok(s, 0, True{}, body), len, unb64_t(s, Packed.alloc(len), 0, 0, len), unb64_canon(s, len, Packed.alloc(len), 0, 0, q, Put.alloc_canon(len, limit, hnl, hu), hk0, hq, hw, limit, hnl, hu))

# The combined scan agrees with the length and trailing-padding models.
def size(+s: String, +n: U32, +run: U32) -> {Bytes.b64.size(s, n, run) == (Bytes.count(s, n), Bytes.b64.pads(s, run)) : U32 & U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      size(t, (n + 1 : U32), Bool.pick(U32, U32.is_eq(c, 61), (run + 1 : U32), 0))

# from_base64 answers None or a canonical buffer.
def canonical_from_base64(+s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Hex.dc(Bytes.from_base64(s)) == True{} : Bool}:
  %Equal.sym(U32 & U32, Bytes.b64.size(s, 0, 0), (Bytes.count(s, 0), Bytes.b64.pads(s, 0)), size(s, 0, 0)) : {Hex.dc(Bytes.b64.sized(s, _)) == True{} : Bool}
  b64_canon(Bool.and(U32.is_eq((Bytes.count(s, 0) .&. 3 : U32), 0), U32.is_le(Bytes.b64.pads(s, 0), 2)), s, limit, hn, hu, {==})
