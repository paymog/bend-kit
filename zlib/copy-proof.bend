# inflate's packed match copy on the byte-string model: it appends what the byte loop appends.
import Base
import ./zlib.bend as Z
import ./out-proof.bend as O
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/ops-proof.bend as Ops
import ../bytes/shift-proof.bend as Shift
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the byte loop on strings

def cpy_add(a: Nat, +b: Nat, +d: Nat, +o: String) -> {O.cpy(Nat.add(a, b), d, o) == O.cpy(b, d, O.cpy(a, d, o)) : String}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cpy_add(p, b, d, O.snoc(o, BM.byte_at(o, Nat.sub(String.length(o), d))))

def cpy_byte(+P: String, +c: U32, +t: String, +d: Nat, +eS: {1n+String.length(t) == d : Nat}) -> {BM.byte_at(P ++ SCon{Chr{c}, t}, Nat.sub(String.length(P ++ SCon{Chr{c}, t}), d)) == c : U32}:
  +S = {SCon{Chr{c}, t} : String}
  +lp = String.length(P)
  +es : {Nat.sub(String.length(P ++ S), d) == lp : Nat} = (
    %Equal.sym(Nat, String.length(P ++ S), Nat.add(lp, String.length(S)), Packed.length_append(P, S)) : {Nat.sub(_, d) == lp : Nat}
    %Equal.sym(Nat, String.length(S), d, eS) : {Nat.sub(Nat.add(lp, _), d) == lp : Nat}
    MNat.add_sub_cancel(lp, d))
  %Equal.sym(Nat, Nat.sub(String.length(P ++ S), d), lp, es) : {BM.byte_at(P ++ S, _) == c : U32}
  %Equal.sym(U32, BM.byte_at(P ++ S, lp), BM.byte_at(S, Nat.sub(lp, lp)), BM.byte_at_right(P, S, lp, MNat.le_refl(lp))) : {_ == c : U32}
  %Equal.sym(Nat, Nat.sub(lp, lp), 0n, MNat.sub_self(lp)) : {BM.byte_at(S, _) == c : U32}
  {==}

# Without overlap, k bytes copied from d back are the k bytes starting d back.
def cpy_ps(k: Nat, +d: Nat, +P: String, S: String, +eS: {String.length(S) == d : Nat}, +hk: MNat.le(k, d)) -> {O.cpy(k, d, P ++ S) == P ++ (S ++ BM.take_s(k, S)) : String}:
  match k S:
    case 0n _:
      Equal.cong(String, String, r => P ++ r, S, S ++ SNil{}, Equal.sym(String, S ++ SNil{}, S, O.append_nil(S)))
    case 1n+p SNil{}:
      +h0 : MNat.le(1n+p, 0n) = (%Equal.sym(Nat, 0n, d, eS) : MNat.le(1n+p, _); hk)
      Empty.absurd({O.cpy(1n+p, d, P ++ SNil{}) == P ++ (SNil{} ++ BM.take_s(1n+p, SNil{})) : String}, MNat.internal_false_ne_true(h0))
    case 1n+ +p SCon{Chr{+c}, +t}:
      +C = {SCon{Chr{c}, SNil{}} : String}
      +S = {SCon{Chr{c}, t} : String}
      +x = BM.take_s(p, t)
      +R = {P ++ SCon{Chr{c}, t ++ SCon{Chr{c}, x}} : String}
      +e2 : {O.snoc(P ++ S, c) == (P ++ C) ++ (t ++ C) : String} = Equal.trans(String, (P ++ S) ++ C, P ++ (S ++ C), (P ++ C) ++ (t ++ C), Packed.append_assoc(P, S, C), Equal.sym(String, (P ++ C) ++ (t ++ C), P ++ (C ++ (t ++ C)), Packed.append_assoc(P, C, t ++ C)))
      +eS2 : {String.length(t ++ C) == d : Nat} = Equal.trans(Nat, String.length(O.snoc(t, c)), 1n+String.length(t), d, O.len_snoc(t, c), eS)
      +ht : MNat.le(p, String.length(t)) = (%Equal.sym(Nat, 1n+String.length(t), d, eS) : MNat.le(1n+p, _); hk)
      +ih = cpy_ps(p, d, P ++ C, t ++ C, eS2, MNat.le_trans(p, 1n+p, d, MNat.le_of_lt(p, 1n+p, MNat.lt_succ_self(p)), hk))
      +e3 : {(P ++ C) ++ ((t ++ C) ++ BM.take_s(p, t ++ C)) == R : String} = (
        %Equal.sym(String, BM.take_s(p, t ++ C), x, O.take_app_le(p, t, C, ht)) : {(P ++ C) ++ ((t ++ C) ++ _) == R : String}
        %Equal.sym(String, (t ++ C) ++ x, t ++ (C ++ x), Packed.append_assoc(t, C, x)) : {(P ++ C) ++ _ == R : String}
        Packed.append_assoc(P, C, t ++ SCon{Chr{c}, x}))
      %Equal.sym(U32, BM.byte_at(P ++ S, Nat.sub(String.length(P ++ S), d)), c, cpy_byte(P, c, t, d, eS)) : {O.cpy(p, d, O.snoc(P ++ S, _)) == R : String}
      %Equal.sym(String, O.snoc(P ++ S, c), (P ++ C) ++ (t ++ C), e2) : {O.cpy(p, d, _) == R : String}
      Equal.trans(String, O.cpy(p, d, (P ++ C) ++ (t ++ C)), (P ++ C) ++ ((t ++ C) ++ BM.take_s(p, t ++ C)), R, ih, e3)

# The same, for the string as it stands: the k bytes from d back are appended.
def cpy_sl(+k: Nat, +d: Nat, +o: String, +hd: MNat.le(d, String.length(o)), +hk: MNat.le(k, d)) -> {O.cpy(k, d, o) == o ++ BM.take_s(k, Lane.drop_s(Nat.sub(String.length(o), d), o)) : String}:
  +m = Nat.sub(String.length(o), d)
  +P = BM.take_s(m, o)
  +S = Lane.drop_s(m, o)
  +eS : {String.length(S) == d : Nat} = (
    %Equal.sym(Nat, String.length(S), Nat.sub(String.length(o), m), BM.length_drop(m, o)) : {_ == d : Nat}
    MNat.sub_sub_self(String.length(o), d, hd))
  +T = BM.take_s(k, S)
  %BM.take_drop(m, o) : {O.cpy(k, d, _) == _ ++ T : String}
  %Equal.sym(String, (P ++ S) ++ T, P ++ (S ++ T), Packed.append_assoc(P, S, T)) : {O.cpy(k, d, P ++ S) == _ : String}
  cpy_ps(k, d, P, S, eS, hk)

# ---- whole words

def add4_nat(+n: U32, +want: U32, +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> {U32.to_nat((n + 4 : U32)) == Nat.add(U32.to_nat(n), 4n) : Nat}:
  # U32.to_nat(4), not 4n, so the checker never unfolds 2^32: https://github.com/bendlang/bend/issues/1071
  +h : MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(4)), Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(n), U32.to_nat(4)), U32.to_nat(want), Lemmas.pow2(32n), hr, Lemmas.u32_to_nat_lt(want))
  Lemmas.u32_add_nat(n, 4, h)

def wput_h(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +j: U32, +v: U32, q: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == O.D(want) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(j), 4n) : Nat}, +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> O.PreF<Packed.set(t, j, v), dep, (n + 4 : U32), o ++ Lane.lanes(4n, v), want>:
  match q:
    case Tuple{sa, sb}:
      +dd = U32.to_nat(dep)
      +nn = U32.to_nat(n)
      +s = BM.bytes_of(t)
      +L = Lane.lanes(4n, v)
      +R = Lane.drop_s(Nat.add(nn, 4n), s)
      +M = Nat.mul(Lemmas.pow2(dd), 4n)
      +hcap : MNat.le(Nat.add(nn, 4n), M) = MNat.le_trans(Nat.add(nn, 4n), U32.to_nat(want), M, hr, cap)
      +hlt : MNat.lt(nn, M) = MNat.lt_of_lt_of_le(nn, Nat.add(nn, 4n), M, MNat.lt_add_of_pos_right(nn, 3n), hcap)
      +hj : MNat.lt(U32.to_nat(j), Lemmas.pow2(dd)) = MNat.lt_of_mul_lt_mul_right(U32.to_nat(j), Lemmas.pow2(dd), 4n, (%hal : MNat.lt(_, M); hlt))
      +eb : {BM.bytes_of(Packed.set(t, j, v)) == BM.splice(s, Nat.mul(U32.to_nat(j), 4n), L) : String} = BM.set_bytes(dd, t, j, v, Nat.is_lt(U32.to_nat(j), BM.half_w(dd)), {==}, BM.triple(dd, t, sb), MNat.lt_of_le_of_lt(dd, 30n, 31n, hd, {==}), hj)
      +eb2 : {BM.bytes_of(Packed.set(t, j, v)) == o ++ (L ++ R) : String} = Equal.trans(String, BM.bytes_of(Packed.set(t, j, v)), BM.splice(s, Nat.mul(U32.to_nat(j), 4n), L), o ++ (L ++ R), eb, (
        %hal : {BM.splice(s, _, L) == o ++ (L ++ R) : String}
        %Equal.sym(String, BM.take_s(nn, s), o, lo) : {_ ++ (L ++ R) == o ++ (L ++ R) : String}
        {==}))
      +e4 : {U32.to_nat((n + 4 : U32)) == Nat.add(nn, 4n) : Nat} = add4_nat(n, want, hr)
      +hlo : MNat.le(String.length(o), Nat.add(nn, 4n)) = (%en : MNat.le(_, Nat.add(nn, 4n)); MNat.le_add_right(nn, 4n))
      +es4 : {Nat.sub(Nat.add(nn, 4n), String.length(o)) == 4n : Nat} = (%en : {Nat.sub(Nat.add(nn, 4n), _) == 4n : Nat}; MNat.add_sub_cancel_left(nn, 4n))
      +lo2 : {BM.take_s(U32.to_nat((n + 4 : U32)), BM.bytes_of(Packed.set(t, j, v))) == o ++ L : String} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {BM.take_s(_, BM.bytes_of(Packed.set(t, j, v))) == o ++ L : String}
        %Equal.sym(String, BM.bytes_of(Packed.set(t, j, v)), o ++ (L ++ R), eb2) : {BM.take_s(Nat.add(nn, 4n), _) == o ++ L : String}
        %Equal.sym(String, BM.take_s(Nat.add(nn, 4n), o ++ (L ++ R)), BM.take_s(Nat.add(nn, 4n), o) ++ BM.take_s(Nat.sub(Nat.add(nn, 4n), String.length(o)), L ++ R), BM.take_append(Nat.add(nn, 4n), o, L ++ R)) : {_ == o ++ L : String}
        %Equal.sym(String, BM.take_s(Nat.add(nn, 4n), o), o, BM.take_past(Nat.add(nn, 4n), o, hlo)) : {_ ++ BM.take_s(Nat.sub(Nat.add(nn, 4n), String.length(o)), L ++ R) == o ++ L : String}
        %Equal.sym(Nat, Nat.sub(Nat.add(nn, 4n), String.length(o)), 4n, es4) : {o ++ BM.take_s(_, L ++ R) == o ++ L : String}
        {==})
      z2 : Lane.Zero(Lane.drop_s(U32.to_nat((n + 4 : U32)), BM.bytes_of(Packed.set(t, j, v)))) = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : Lane.Zero(Lane.drop_s(_, BM.bytes_of(Packed.set(t, j, v))))
        %Equal.sym(String, BM.bytes_of(Packed.set(t, j, v)), o ++ (L ++ R), eb2) : Lane.Zero(Lane.drop_s(Nat.add(nn, 4n), _))
        %Equal.sym(String, Lane.drop_s(Nat.add(nn, 4n), o ++ (L ++ R)), Lane.drop_s(Nat.add(nn, 4n), o) ++ Lane.drop_s(Nat.sub(Nat.add(nn, 4n), String.length(o)), L ++ R), BM.drop_append(Nat.add(nn, 4n), o, L ++ R)) : Lane.Zero(_)
        %Equal.sym(String, Lane.drop_s(Nat.add(nn, 4n), o), SNil{}, Lane.drop_past(Nat.add(nn, 4n), o, hlo)) : Lane.Zero(_ ++ Lane.drop_s(Nat.sub(Nat.add(nn, 4n), String.length(o)), L ++ R))
        %Equal.sym(Nat, Nat.sub(Nat.add(nn, 4n), String.length(o)), 4n, es4) : Lane.Zero(SNil{} ++ Lane.drop_s(_, L ++ R))
        %Equal.sym(String, Lane.drop_s(Nat.add(nn, 4n), s), Lane.drop_s(4n, Lane.drop_s(nn, s)), Pad.drop_add(nn, 4n, s)) : Lane.Zero(_)
        Pad.zero_drop(4n, Lane.drop_s(nn, s), z))
      +en2 : {U32.to_nat((n + 4 : U32)) == String.length(o ++ L) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {_ == String.length(o ++ L) : Nat}
        %Equal.sym(Nat, String.length(o ++ L), Nat.add(String.length(o), String.length(L)), Packed.length_append(o, L)) : {Nat.add(nn, 4n) == _ : Nat}
        %Equal.sym(Nat, nn, String.length(o), en) : {Nat.add(_, 4n) == Nat.add(String.length(o), 4n) : Nat}
        {==})
      +hw2 : MNat.le(U32.to_nat((n + 4 : U32)), U32.to_nat(want)) = (%Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : MNat.le(_, U32.to_nat(want)); hr)
      sh2 : Bound.shape(dd, Packed.as_bits(Packed.set(t, j, v))) = Packed.set_shape(dd, t, j, v, sa)
      O.PreF{sh2, ed, hd, lo2, z2, en2, hw2, cap}

# Writing whole word j at the end of the output (n = 4j) appends its four bytes.
def wput(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +j: U32, +v: U32, f: O.PreF<t, dep, n, o, want>, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(j), 4n) : Nat}, +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> O.PreF<Packed.set(t, j, v), dep, (n + 4 : U32), o ++ Lane.lanes(4n, v), want>:
  match f:
    case O.PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      wput_h(t, dep, n, o, want, j, v, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), sh), ed, hd, lo, z, en, cap, hal, hr)

# ---- reading source words

def take_take(b: Nat, l: Nat, +s: String, h: MNat.le(b, l)) -> {BM.take_s(b, BM.take_s(l, s)) == BM.take_s(b, s) : String}:
  match b l s:
    case 0n _ _:
      {==}
    case 1n+p 0n _:
      Empty.absurd({BM.take_s(1n+p, BM.take_s(0n, s)) == BM.take_s(1n+p, s) : String}, MNat.internal_false_ne_true(h))
    case 1n+p 1n+q SNil{}:
      {==}
    case 1n+p 1n+q SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, BM.take_s(p, BM.take_s(q, t)), BM.take_s(p, t), take_take(p, q, t, h))

def le_sub_of_add_le(+a: Nat, +m: Nat, +c: Nat, h: MNat.le(Nat.add(a, m), c)) -> MNat.le(m, Nat.sub(c, a)):
  BM.and_right(Nat.is_le(a, c), Nat.is_le(m, Nat.sub(c, a)), Equal.trans(Bool, Bool.and(Nat.is_le(a, c), Nat.is_le(m, Nat.sub(c, a))), Nat.is_le(Nat.add(a, m), c), True{}, MNat.le_and_le_sub_iff_add_le(a, m, c), h))

# The first m bytes of word j, when they lie in o, are bytes of o.
def rd_h(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +j: U32, +m: Nat, s3: BM.Shape3(U32.to_nat(dep), t), +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, +hm: MNat.le(m, 4n), +hj: MNat.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), m), String.length(o)), +hjc: MNat.lt(U32.to_nat(j), Lemmas.pow2(U32.to_nat(dep)))) -> {BM.take_s(m, Lane.lanes(4n, Tree.read(U32, t, j))) == BM.take_s(m, Lane.drop_s(Nat.mul(U32.to_nat(j), 4n), o)) : String}:
  +dd = U32.to_nat(dep)
  +nn = U32.to_nat(n)
  +a = Nat.mul(U32.to_nat(j), 4n)
  +s = BM.bytes_of(t)
  +Y = Lane.drop_s(nn, s)
  +wl : {Lane.lanes(4n, Tree.read(U32, t, j)) == BM.take_s(4n, Lane.drop_s(a, s)) : String} = Ops.word_lanes(dd, t, j, s3, MNat.lt_of_le_of_lt(dd, 30n, 31n, hd, {==}), hjc)
  +eqs : {o ++ Y == s : String} = Equal.trans(String, o ++ Y, BM.take_s(nn, s) ++ Y, s, Equal.cong(String, String, x => x ++ Y, o, BM.take_s(nn, s), Equal.sym(String, BM.take_s(nn, s), o, lo)), BM.take_drop(nn, s))
  +ha : MNat.le(a, String.length(o)) = MNat.le_trans(a, Nat.add(a, m), String.length(o), MNat.le_add_right(a, m), hj)
  +hmd : MNat.le(m, String.length(Lane.drop_s(a, o))) = (%Equal.sym(Nat, String.length(Lane.drop_s(a, o)), Nat.sub(String.length(o), a), BM.length_drop(a, o)) : MNat.le(m, _); le_sub_of_add_le(a, m, String.length(o), hj))
  %Equal.sym(String, Lane.lanes(4n, Tree.read(U32, t, j)), BM.take_s(4n, Lane.drop_s(a, s)), wl) : {BM.take_s(m, _) == BM.take_s(m, Lane.drop_s(a, o)) : String}
  %Equal.sym(String, BM.take_s(m, BM.take_s(4n, Lane.drop_s(a, s))), BM.take_s(m, Lane.drop_s(a, s)), take_take(m, 4n, Lane.drop_s(a, s), hm)) : {_ == BM.take_s(m, Lane.drop_s(a, o)) : String}
  %eqs : {BM.take_s(m, Lane.drop_s(a, _)) == BM.take_s(m, Lane.drop_s(a, o)) : String}
  %Equal.sym(String, Lane.drop_s(a, o ++ Y), Lane.drop_s(a, o) ++ Y, O.drop_app_le(a, o, Y, ha)) : {BM.take_s(m, _) == BM.take_s(m, Lane.drop_s(a, o)) : String}
  O.take_app_le(m, Lane.drop_s(a, o), Y, hmd)

def rd_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +j: U32, +m: Nat, q: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == O.D(want) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hw: MNat.le(U32.to_nat(n), U32.to_nat(want)), +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hm: MNat.le(m, 4n), +hj4: MNat.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), String.length(o))) -> {BM.take_s(m, Lane.lanes(4n, Tree.read(U32, t, j))) == BM.take_s(m, Lane.drop_s(Nat.mul(U32.to_nat(j), 4n), o)) : String} & O.PreF<t, dep, n, o, want>:
  match q:
    case Tuple{sa, sb}:
      +dd = U32.to_nat(dep)
      +a = Nat.mul(U32.to_nat(j), 4n)
      +M = Nat.mul(Lemmas.pow2(dd), 4n)
      +hlen : MNat.le(String.length(o), M) = MNat.le_trans(String.length(o), U32.to_nat(want), M, (%en : MNat.le(_, U32.to_nat(want)); hw), cap)
      +hlt : MNat.lt(a, M) = MNat.lt_of_lt_of_le(a, Nat.add(a, 4n), M, MNat.lt_add_of_pos_right(a, 3n), MNat.le_trans(Nat.add(a, 4n), String.length(o), M, hj4, hlen))
      +hjc : MNat.lt(U32.to_nat(j), Lemmas.pow2(dd)) = MNat.lt_of_mul_lt_mul_right(U32.to_nat(j), Lemmas.pow2(dd), 4n, hlt)
      +hj : MNat.le(Nat.add(a, m), String.length(o)) = MNat.le_trans(Nat.add(a, m), Nat.add(a, 4n), String.length(o), MNat.add_le_add_left(m, 4n, a, hm), hj4)
      (rd_h(t, dep, n, o, j, m, BM.triple(dd, t, sb), hd, lo, hm, hj, hjc), O.PreF{sa, ed, hd, lo, z, en, hw, cap})

# Reading word j, which lies inside o, leaves the state as it was.
def rd_f(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +j: U32, +m: Nat, f: O.PreF<t, dep, n, o, want>, +hm: MNat.le(m, 4n), +hj4: MNat.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), String.length(o))) -> {BM.take_s(m, Lane.lanes(4n, Tree.read(U32, t, j))) == BM.take_s(m, Lane.drop_s(Nat.mul(U32.to_nat(j), 4n), o)) : String} & O.PreF<t, dep, n, o, want>:
  match f:
    case O.PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      rd_g(t, dep, n, o, want, j, m, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), sh), ed, hd, lo, z, en, hw, cap, hm, hj4)

# ---- the aligned word loop

def le_mul4(+x: Nat) -> MNat.le(x, Nat.mul(x, 4n)):
  %Equal.sym(Nat, Nat.mul(x, 4n), Nat.mul(4n, x), MNat.mul_comm(x, 4n)) : MNat.le(x, _)
  MNat.le_add_right(x, Nat.mul(3n, x))

def sub_src(+o: String, +nn: Nat, +x: Nat, +d: Nat, +en: {nn == String.length(o) : Nat}, +hs: {Nat.add(x, d) == nn : Nat}) -> {Nat.sub(String.length(o), d) == x : Nat}:
  %en : {Nat.sub(_, d) == x : Nat}
  %hs : {Nat.sub(_, d) == x : Nat}
  MNat.add_sub_cancel(x, d)

def step_a2(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +s: U32, +nw: U32, r: {BM.take_s(4n, Lane.lanes(4n, Tree.read(U32, t, s))) == BM.take_s(4n, Lane.drop_s(Nat.mul(U32.to_nat(s), 4n), o)) : String} & O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +hs: {Nat.add(Nat.mul(U32.to_nat(s), 4n), d) == U32.to_nat(n) : Nat}, +hk4: MNat.le(4n, d), +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> O.PreF<Packed.set(t, nw, Tree.read(U32, t, s)), dep, (n + 4 : U32), O.cpy(4n, d, o), want>:
  match r:
    case Tuple{+e, f}:
      +w = Tree.read(U32, t, s)
      +x = Nat.mul(U32.to_nat(s), 4n)
      +nn = U32.to_nat(n)
      +es : {Nat.sub(String.length(o), d) == x : Nat} = sub_src(o, nn, x, d, en, hs)
      +hdo : MNat.le(d, String.length(o)) = (%en : MNat.le(d, _); %hs : MNat.le(d, _); MNat.le_add_left(d, x))
      +e2 : {Lane.lanes(4n, w) == BM.take_s(4n, Lane.drop_s(Nat.sub(String.length(o), d), o)) : String} = (%Equal.sym(Nat, Nat.sub(String.length(o), d), x, es) : {Lane.lanes(4n, w) == BM.take_s(4n, Lane.drop_s(_, o)) : String}; e)
      +eq : {o ++ Lane.lanes(4n, w) == O.cpy(4n, d, o) : String} = Equal.trans(String, o ++ Lane.lanes(4n, w), o ++ BM.take_s(4n, Lane.drop_s(Nat.sub(String.length(o), d), o)), O.cpy(4n, d, o), Equal.cong(String, String, y => o ++ y, Lane.lanes(4n, w), BM.take_s(4n, Lane.drop_s(Nat.sub(String.length(o), d), o)), e2), Equal.sym(String, O.cpy(4n, d, o), o ++ BM.take_s(4n, Lane.drop_s(Nat.sub(String.length(o), d), o)), cpy_sl(4n, d, o, hdo, hk4)))
      %eq : O.PreF<Packed.set(t, nw, w), dep, (n + 4 : U32), _, want>
      wput(t, dep, n, o, want, nw, w, f, hal, hr)

# One aligned step: source word s goes to word nw, four bytes from d back.
def step_a(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +s: U32, +nw: U32, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +hs: {Nat.add(Nat.mul(U32.to_nat(s), 4n), d) == U32.to_nat(n) : Nat}, +hk4: MNat.le(4n, d), +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> O.PreF<Packed.set(t, nw, Tree.read(U32, t, s)), dep, (n + 4 : U32), O.cpy(4n, d, o), want>:
  +x = Nat.mul(U32.to_nat(s), 4n)
  +hj4 : MNat.le(Nat.add(x, 4n), String.length(o)) = (%en : MNat.le(Nat.add(x, 4n), _); %hs : MNat.le(Nat.add(x, 4n), _); MNat.add_le_add_left(4n, d, x, hk4))
  step_a2(t, dep, n, o, want, d, s, nw, rd_f(t, dep, n, o, want, s, 4n, f, MNat.le_refl(4n), hj4), en, hal, hs, hk4, hr)

# The aligned loop appends 4k bytes, each from d back.
def words_go(k: Nat, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +s: U32, +nw: U32, +nb: U32, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +hs: {Nat.add(Nat.mul(U32.to_nat(s), 4n), d) == U32.to_nat(n) : Nat}, +hd4: MNat.le(Nat.mul(k, 4n), d), +hr: MNat.le(Nat.add(U32.to_nat(n), Nat.mul(k, 4n)), U32.to_nat(want)), +enb: {U32.to_nat(nb) == Nat.add(U32.to_nat(n), Nat.mul(k, 4n)) : Nat}) -> O.Pre(Z.Out{Z.cp.words(k, Tree.reify(U32, t), s, nw), dep, nb}, O.cpy(Nat.mul(k, 4n), d, o), want):
  match k:
    case 0n:
      +e : {nb == n : U32} = Lemmas.u32_to_nat_inj(nb, n, Equal.trans(Nat, U32.to_nat(nb), Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), enb, MNat.add_zero(U32.to_nat(n))))
      %Equal.sym(U32, nb, n, e) : O.Pre(Z.Out{Tree.reify(U32, t), dep, _}, o, want)
      (t, dep, n, {==}, f)
    case 1n+ +p:
      +nn = U32.to_nat(n)
      +X = Nat.mul(p, 4n)
      +w = Tree.read(U32, t, s)
      +hk4 : MNat.le(4n, d) = MNat.le_trans(4n, Nat.add(4n, X), d, MNat.le_add_right(4n, X), hd4)
      +hr4 : MNat.le(Nat.add(nn, 4n), U32.to_nat(want)) = MNat.le_trans(Nat.add(nn, 4n), Nat.add(nn, Nat.add(4n, X)), U32.to_nat(want), MNat.add_le_add_left(4n, Nat.add(4n, X), nn, MNat.le_add_right(4n, X)), hr)
      +e4 : {U32.to_nat((n + 4 : U32)) == Nat.add(nn, 4n) : Nat} = add4_nat(n, want, hr4)
      +sx = Nat.mul(U32.to_nat(s), 4n)
      +hsn : MNat.lt(U32.to_nat(s), nn) = MNat.lt_of_le_of_lt(U32.to_nat(s), sx, nn, le_mul4(U32.to_nat(s)), (%hs : MNat.lt(sx, _); MNat.lt_of_lt_of_le(sx, Nat.add(sx, 4n), Nat.add(sx, d), MNat.lt_add_of_pos_right(sx, 3n), MNat.add_le_add_left(4n, d, sx, hk4))))
      +es1 : {U32.to_nat((s + 1 : U32)) == 1n+U32.to_nat(s) : Nat} = O.inc_nat(s, n, hsn)
      +hwn : MNat.lt(U32.to_nat(nw), U32.to_nat(want)) = MNat.lt_of_le_of_lt(U32.to_nat(nw), nn, U32.to_nat(want), (%Equal.sym(Nat, nn, Nat.mul(U32.to_nat(nw), 4n), hal) : MNat.le(U32.to_nat(nw), _); le_mul4(U32.to_nat(nw))), MNat.lt_of_lt_of_le(nn, Nat.add(nn, 4n), U32.to_nat(want), MNat.lt_add_of_pos_right(nn, 3n), hr4))
      +ew1 : {U32.to_nat((nw + 1 : U32)) == 1n+U32.to_nat(nw) : Nat} = O.inc_nat(nw, want, hwn)
      +en2 : {U32.to_nat((n + 4 : U32)) == String.length(O.cpy(4n, d, o)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {_ == String.length(O.cpy(4n, d, o)) : Nat}
        %Equal.sym(Nat, String.length(O.cpy(4n, d, o)), Nat.add(String.length(o), 4n), O.len_cpy(4n, d, o)) : {Nat.add(nn, 4n) == _ : Nat}
        %Equal.sym(Nat, nn, String.length(o), en) : {Nat.add(_, 4n) == Nat.add(String.length(o), 4n) : Nat}
        {==})
      +hal2 : {U32.to_nat((n + 4 : U32)) == Nat.mul(U32.to_nat((nw + 1 : U32)), 4n) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((nw + 1 : U32)), 1n+U32.to_nat(nw), ew1) : {U32.to_nat((n + 4 : U32)) == Nat.mul(_, 4n) : Nat}
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {_ == Nat.mul(1n+U32.to_nat(nw), 4n) : Nat}
        %Equal.sym(Nat, nn, Nat.mul(U32.to_nat(nw), 4n), hal) : {Nat.add(_, 4n) == Nat.mul(1n+U32.to_nat(nw), 4n) : Nat}
        MNat.add_comm(Nat.mul(U32.to_nat(nw), 4n), 4n))
      +hs2 : {Nat.add(Nat.mul(U32.to_nat((s + 1 : U32)), 4n), d) == U32.to_nat((n + 4 : U32)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((s + 1 : U32)), 1n+U32.to_nat(s), es1) : {Nat.add(Nat.mul(_, 4n), d) == U32.to_nat((n + 4 : U32)) : Nat}
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {Nat.add(Nat.mul(1n+U32.to_nat(s), 4n), d) == _ : Nat}
        %hs : {Nat.add(Nat.mul(1n+U32.to_nat(s), 4n), d) == Nat.add(_, 4n) : Nat}
        Equal.sym(Nat, Nat.add(Nat.add(sx, d), 4n), Nat.add(4n, Nat.add(sx, d)), MNat.add_comm(Nat.add(sx, d), 4n)))
      +hd42 : MNat.le(X, d) = MNat.le_trans(X, Nat.add(4n, X), d, MNat.le_add_left(X, 4n), hd4)
      +hr2 : MNat.le(Nat.add(U32.to_nat((n + 4 : U32)), X), U32.to_nat(want)) = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : MNat.le(Nat.add(_, X), U32.to_nat(want))
        %Equal.sym(Nat, Nat.add(Nat.add(nn, 4n), X), Nat.add(nn, Nat.add(4n, X)), MNat.add_assoc(nn, 4n, X)) : MNat.le(_, U32.to_nat(want))
        hr)
      +enb2 : {U32.to_nat(nb) == Nat.add(U32.to_nat((n + 4 : U32)), X) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {U32.to_nat(nb) == Nat.add(_, X) : Nat}
        %Equal.sym(Nat, Nat.add(Nat.add(nn, 4n), X), Nat.add(nn, Nat.add(4n, X)), MNat.add_assoc(nn, 4n, X)) : {U32.to_nat(nb) == _ : Nat}
        enb)
      %Tree.tree_get(U32, t, s) : O.Pre(Z.Out{Z.cp.words(p, Z.cp.word(nw, _), (s + 1 : U32), (nw + 1 : U32)), dep, nb}, O.cpy(Nat.mul(1n+p, 4n), d, o), want)
      %Packed.set_bridge(t, nw, w) : O.Pre(Z.Out{Z.cp.words(p, _, (s + 1 : U32), (nw + 1 : U32)), dep, nb}, O.cpy(Nat.mul(1n+p, 4n), d, o), want)
      words_go(p, Packed.set(t, nw, w), dep, (n + 4 : U32), O.cpy(4n, d, o), want, d, (s + 1 : U32), (nw + 1 : U32), nb, step_a(t, dep, n, o, want, d, s, nw, f, en, hal, hs, hk4, hr4), en2, hal2, hs2, hd42, hr2, enb2)

# ---- the shifted word loop

# The byte offset r of an unaligned source, and the shifts that join two words at it.
def Rlh(r: Nat, +lo: Nat, +hi: Nat) -> Data:
  match r:
    case 0n:
      {False{} == True{} : Bool}
    case 1n+a:
      match a:
        case 0n:
          +Sigma<{lo == 8n : Nat}, _ => {hi == 24n : Nat}>
        case 1n+b:
          match b:
            case 0n:
              +Sigma<{lo == 16n : Nat}, _ => {hi == 16n : Nat}>
            case 1n+c:
              match c:
                case 0n:
                  +Sigma<{lo == 24n : Nat}, _ => {hi == 8n : Nat}>
                case 1n+e:
                  {False{} == True{} : Bool}

def shift_eq(r: Nat, +lo: Nat, +hi: Nat, w: Rlh(r, lo, hi), +x: U32, +y: U32) -> {Lane.lanes(4n, U32.or(U32.shrn(x, lo), U32.shln(y, hi))) == Lane.drop_s(r, Lane.lanes(4n, x)) ++ BM.take_s(r, Lane.lanes(4n, y)) : String}:
  match r:
    case 0n:
      Empty.absurd({Lane.lanes(4n, U32.or(U32.shrn(x, lo), U32.shln(y, hi))) == Lane.drop_s(0n, Lane.lanes(4n, x)) ++ BM.take_s(0n, Lane.lanes(4n, y)) : String}, MNat.internal_false_ne_true(w))
    case 1n+a:
      match a:
        case 0n:
          (+el, +eh) = w
          %Equal.sym(Nat, lo, 8n, el) : {Lane.lanes(4n, U32.or(U32.shrn(x, _), U32.shln(y, hi))) == Lane.drop_s(1n, Lane.lanes(4n, x)) ++ BM.take_s(1n, Lane.lanes(4n, y)) : String}
          %Equal.sym(Nat, hi, 24n, eh) : {Lane.lanes(4n, U32.or(U32.shrn(x, 8n), U32.shln(y, _))) == Lane.drop_s(1n, Lane.lanes(4n, x)) ++ BM.take_s(1n, Lane.lanes(4n, y)) : String}
          Shift.shift_lanes_1(x, y)
        case 1n+b:
          match b:
            case 0n:
              (+el, +eh) = w
              %Equal.sym(Nat, lo, 16n, el) : {Lane.lanes(4n, U32.or(U32.shrn(x, _), U32.shln(y, hi))) == Lane.drop_s(2n, Lane.lanes(4n, x)) ++ BM.take_s(2n, Lane.lanes(4n, y)) : String}
              %Equal.sym(Nat, hi, 16n, eh) : {Lane.lanes(4n, U32.or(U32.shrn(x, 16n), U32.shln(y, _))) == Lane.drop_s(2n, Lane.lanes(4n, x)) ++ BM.take_s(2n, Lane.lanes(4n, y)) : String}
              Shift.shift_lanes_2(x, y)
            case 1n+c:
              match c:
                case 0n:
                  (+el, +eh) = w
                  %Equal.sym(Nat, lo, 24n, el) : {Lane.lanes(4n, U32.or(U32.shrn(x, _), U32.shln(y, hi))) == Lane.drop_s(3n, Lane.lanes(4n, x)) ++ BM.take_s(3n, Lane.lanes(4n, y)) : String}
                  %Equal.sym(Nat, hi, 8n, eh) : {Lane.lanes(4n, U32.or(U32.shrn(x, 24n), U32.shln(y, _))) == Lane.drop_s(3n, Lane.lanes(4n, x)) ++ BM.take_s(3n, Lane.lanes(4n, y)) : String}
                  Shift.shift_lanes_3(x, y)
                case 1n+e:
                  Empty.absurd({Lane.lanes(4n, U32.or(U32.shrn(x, lo), U32.shln(y, hi))) == Lane.drop_s(1n+1n+1n+1n+e, Lane.lanes(4n, x)) ++ BM.take_s(1n+1n+1n+1n+e, Lane.lanes(4n, y)) : String}, MNat.internal_false_ne_true(w))

def shift_tk(r: Nat, +lo: Nat, +hi: Nat, w: Rlh(r, lo, hi), +X: String) -> {Lane.drop_s(r, BM.take_s(4n, X)) ++ BM.take_s(r, BM.take_s(4n, Lane.drop_s(4n, X))) == BM.take_s(4n, Lane.drop_s(r, X)) : String}:
  match r:
    case 0n:
      Empty.absurd({Lane.drop_s(0n, BM.take_s(4n, X)) ++ BM.take_s(0n, BM.take_s(4n, Lane.drop_s(4n, X))) == BM.take_s(4n, Lane.drop_s(0n, X)) : String}, MNat.internal_false_ne_true(w))
    case 1n+a:
      match a:
        case 0n:
          Shift.shift_take_1(X)
        case 1n+b:
          match b:
            case 0n:
              Shift.shift_take_2(X)
            case 1n+c:
              match c:
                case 0n:
                  Shift.shift_take_3(X)
                case 1n+e:
                  Empty.absurd({Lane.drop_s(1n+1n+1n+1n+e, BM.take_s(4n, X)) ++ BM.take_s(1n+1n+1n+1n+e, BM.take_s(4n, Lane.drop_s(4n, X))) == BM.take_s(4n, Lane.drop_s(1n+1n+1n+1n+e, X)) : String}, MNat.internal_false_ne_true(w))

def rlh_le4(r: Nat, +lo: Nat, +hi: Nat, w: Rlh(r, lo, hi)) -> MNat.le(r, 4n):
  match r:
    case 0n:
      {==}
    case 1n+a:
      match a:
        case 0n:
          {==}
        case 1n+b:
          match b:
            case 0n:
              {==}
            case 1n+c:
              match c:
                case 0n:
                  {==}
                case 1n+e:
                  Empty.absurd(MNat.le(1n+1n+1n+1n+e, 4n), MNat.internal_false_ne_true(w))

def mul4_le(a: Nat, b: Nat, h: MNat.le(a, b)) -> MNat.le(Nat.mul(a, 4n), Nat.mul(b, 4n)):
  match a b:
    case 0n _:
      MNat.zero_le(Nat.mul(b, 4n))
    case 1n+x 0n:
      Empty.absurd(MNat.le(Nat.mul(1n+x, 4n), Nat.mul(0n, 4n)), MNat.internal_false_ne_true(h))
    case 1n+x 1n+y:
      mul4_le(x, y, h)

def len_cpy_le(+k: Nat, +d: Nat, +o: String) -> MNat.le(String.length(o), String.length(O.cpy(k, d, o))):
  %Equal.sym(Nat, String.length(O.cpy(k, d, o)), Nat.add(String.length(o), k), O.len_cpy(k, d, o)) : MNat.le(String.length(o), _)
  MNat.le_add_right(String.length(o), k)

def step_s2(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +r: Nat, +lo: Nat, +hi: Nat, +prev: U32, +s: U32, +nw: U32, +q: Nat, +hp: {Lane.lanes(4n, prev) == BM.take_s(4n, Lane.drop_s(Nat.mul(q, 4n), o)) : String}, rdp: {BM.take_s(4n, Lane.lanes(4n, Tree.read(U32, t, s))) == BM.take_s(4n, Lane.drop_s(Nat.mul(U32.to_nat(s), 4n), o)) : String} & O.PreF<t, dep, n, o, want>, +w: Rlh(r, lo, hi), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +es: {U32.to_nat(s) == 1n+q : Nat}, +hs: {Nat.add(Nat.add(Nat.mul(q, 4n), r), d) == U32.to_nat(n) : Nat}, +hk4: MNat.le(4n, d), +hj4s: MNat.le(Nat.add(Nat.mul(1n+q, 4n), 4n), String.length(o)), +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> {Lane.lanes(4n, Tree.read(U32, t, s)) == BM.take_s(4n, Lane.drop_s(Nat.mul(1n+q, 4n), O.cpy(4n, d, o))) : String} & O.PreF<Packed.set(t, nw, U32.or(U32.shrn(prev, lo), U32.shln(Tree.read(U32, t, s), hi))), dep, (n + 4 : U32), O.cpy(4n, d, o), want>:
  match rdp:
    case Tuple{+ew, f}:
      +wv = Tree.read(U32, t, s)
      +v = U32.or(U32.shrn(prev, lo), U32.shln(wv, hi))
      +x4 = Nat.mul(q, 4n)
      +X = Lane.drop_s(x4, o)
      +src = Nat.add(x4, r)
      +M = Nat.mul(1n+q, 4n)
      +nn = U32.to_nat(n)
      +ews : {Lane.lanes(4n, wv) == BM.take_s(4n, Lane.drop_s(M, o)) : String} = (%es : {Lane.lanes(4n, wv) == BM.take_s(4n, Lane.drop_s(Nat.mul(_, 4n), o)) : String}; ew)
      +ed4 : {Lane.drop_s(M, o) == Lane.drop_s(4n, X) : String} = (%MNat.add_comm(x4, 4n) : {Lane.drop_s(_, o) == Lane.drop_s(4n, X) : String}; Pad.drop_add(x4, 4n, o))
      +T4 = BM.take_s(4n, Lane.drop_s(src, o))
      +E : {Lane.drop_s(r, Lane.lanes(4n, prev)) ++ BM.take_s(r, Lane.lanes(4n, wv)) == T4 : String} = (
        %Equal.sym(String, Lane.lanes(4n, prev), BM.take_s(4n, X), hp) : {Lane.drop_s(r, _) ++ BM.take_s(r, Lane.lanes(4n, wv)) == T4 : String}
        %Equal.sym(String, Lane.lanes(4n, wv), BM.take_s(4n, Lane.drop_s(M, o)), ews) : {Lane.drop_s(r, BM.take_s(4n, X)) ++ BM.take_s(r, _) == T4 : String}
        %Equal.sym(String, Lane.drop_s(M, o), Lane.drop_s(4n, X), ed4) : {Lane.drop_s(r, BM.take_s(4n, X)) ++ BM.take_s(r, BM.take_s(4n, _)) == T4 : String}
        %Equal.sym(String, Lane.drop_s(src, o), Lane.drop_s(r, X), Pad.drop_add(x4, r, o)) : {Lane.drop_s(r, BM.take_s(4n, X)) ++ BM.take_s(r, BM.take_s(4n, Lane.drop_s(4n, X))) == BM.take_s(4n, _) : String}
        shift_tk(r, lo, hi, w, X))
      +ev : {Lane.lanes(4n, v) == T4 : String} = Equal.trans(String, Lane.lanes(4n, v), Lane.drop_s(r, Lane.lanes(4n, prev)) ++ BM.take_s(r, Lane.lanes(4n, wv)), T4, shift_eq(r, lo, hi, w, prev, wv), E)
      +es2 : {Nat.sub(String.length(o), d) == src : Nat} = sub_src(o, nn, src, d, en, hs)
      +hdo : MNat.le(d, String.length(o)) = (%en : MNat.le(d, _); %hs : MNat.le(d, _); MNat.le_add_left(d, src))
      +T = BM.take_s(4n, Lane.drop_s(Nat.sub(String.length(o), d), o))
      +ecp : {O.cpy(4n, d, o) == o ++ T : String} = cpy_sl(4n, d, o, hdo, hk4)
      +eq : {o ++ Lane.lanes(4n, v) == O.cpy(4n, d, o) : String} = Equal.trans(String, o ++ Lane.lanes(4n, v), o ++ T, O.cpy(4n, d, o), Equal.cong(String, String, y => o ++ y, Lane.lanes(4n, v), T, (%Equal.sym(Nat, Nat.sub(String.length(o), d), src, es2) : {Lane.lanes(4n, v) == BM.take_s(4n, Lane.drop_s(_, o)) : String}; ev)), Equal.sym(String, O.cpy(4n, d, o), o ++ T, ecp))
      +hM : MNat.le(M, String.length(o)) = MNat.le_trans(M, Nat.add(M, 4n), String.length(o), MNat.le_add_right(M, 4n), hj4s)
      +h4 : MNat.le(4n, String.length(Lane.drop_s(M, o))) = (%Equal.sym(Nat, String.length(Lane.drop_s(M, o)), Nat.sub(String.length(o), M), BM.length_drop(M, o)) : MNat.le(4n, _); le_sub_of_add_le(M, 4n, String.length(o), hj4s))
      +hp2 : {Lane.lanes(4n, wv) == BM.take_s(4n, Lane.drop_s(M, O.cpy(4n, d, o))) : String} = (
        %Equal.sym(String, O.cpy(4n, d, o), o ++ T, ecp) : {Lane.lanes(4n, wv) == BM.take_s(4n, Lane.drop_s(M, _)) : String}
        %Equal.sym(String, Lane.drop_s(M, o ++ T), Lane.drop_s(M, o) ++ T, O.drop_app_le(M, o, T, hM)) : {Lane.lanes(4n, wv) == BM.take_s(4n, _) : String}
        %Equal.sym(String, BM.take_s(4n, Lane.drop_s(M, o) ++ T), BM.take_s(4n, Lane.drop_s(M, o)), O.take_app_le(4n, Lane.drop_s(M, o), T, h4)) : {Lane.lanes(4n, wv) == _ : String}
        ews)
      (hp2, (%eq : O.PreF<Packed.set(t, nw, v), dep, (n + 4 : U32), _, want>; wput(t, dep, n, o, want, nw, v, f, hal, hr)))

def step_s(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +r: Nat, +lo: Nat, +hi: Nat, +prev: U32, +s: U32, +nw: U32, +q: Nat, st: {Lane.lanes(4n, prev) == BM.take_s(4n, Lane.drop_s(Nat.mul(q, 4n), o)) : String} & O.PreF<t, dep, n, o, want>, +w: Rlh(r, lo, hi), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +es: {U32.to_nat(s) == 1n+q : Nat}, +hs: {Nat.add(Nat.add(Nat.mul(q, 4n), r), d) == U32.to_nat(n) : Nat}, +hk4: MNat.le(4n, d), +hj4s: MNat.le(Nat.add(Nat.mul(1n+q, 4n), 4n), String.length(o)), +hr: MNat.le(Nat.add(U32.to_nat(n), 4n), U32.to_nat(want))) -> {Lane.lanes(4n, Tree.read(U32, t, s)) == BM.take_s(4n, Lane.drop_s(Nat.mul(1n+q, 4n), O.cpy(4n, d, o))) : String} & O.PreF<Packed.set(t, nw, U32.or(U32.shrn(prev, lo), U32.shln(Tree.read(U32, t, s), hi))), dep, (n + 4 : U32), O.cpy(4n, d, o), want>:
  match st:
    case Tuple{+hp, f}:
      +hj : MNat.le(Nat.add(Nat.mul(U32.to_nat(s), 4n), 4n), String.length(o)) = (%Equal.sym(Nat, U32.to_nat(s), 1n+q, es) : MNat.le(Nat.add(Nat.mul(_, 4n), 4n), String.length(o)); hj4s)
      step_s2(t, dep, n, o, want, d, r, lo, hi, prev, s, nw, q, hp, rd_f(t, dep, n, o, want, s, 4n, f, MNat.le_refl(4n), hj), w, en, hal, es, hs, hk4, hj4s, hr)

# The shifted loop appends 4k bytes, each from d back. Word s - 1 (prev) and word s hold the
# source; the last source word, L, lies inside o.
def shift_go(k: Nat, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: Nat, +r: Nat, +lo: Nat, +hi: Nat, +prev: U32, +s: U32, +nw: U32, +nb: U32, +q: Nat, +L: Nat, st: {Lane.lanes(4n, prev) == BM.take_s(4n, Lane.drop_s(Nat.mul(q, 4n), o)) : String} & O.PreF<t, dep, n, o, want>, +w: Rlh(r, lo, hi), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hal: {U32.to_nat(n) == Nat.mul(U32.to_nat(nw), 4n) : Nat}, +es: {U32.to_nat(s) == 1n+q : Nat}, +hs: {Nat.add(Nat.add(Nat.mul(q, 4n), r), d) == U32.to_nat(n) : Nat}, +hd4: MNat.le(Nat.mul(k, 4n), d), +eqL: {Nat.add(q, k) == L : Nat}, +hL: MNat.le(Nat.add(Nat.mul(L, 4n), 4n), String.length(o)), +hr: MNat.le(Nat.add(U32.to_nat(n), Nat.mul(k, 4n)), U32.to_nat(want)), +enb: {U32.to_nat(nb) == Nat.add(U32.to_nat(n), Nat.mul(k, 4n)) : Nat}) -> O.Pre(Z.Out{Z.cp.shift(k, prev, Array.get(U32, Tree.reify(U32, t), s), s, nw, lo, hi), dep, nb}, O.cpy(Nat.mul(k, 4n), d, o), want):
  match k:
    case 0n:
      match st:
        case Tuple{hp, f}:
          +e : {nb == n : U32} = Lemmas.u32_to_nat_inj(nb, n, Equal.trans(Nat, U32.to_nat(nb), Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), enb, MNat.add_zero(U32.to_nat(n))))
          %Tree.tree_get(U32, t, s) : O.Pre(Z.Out{Z.cp.shift(0n, prev, _, s, nw, lo, hi), dep, nb}, o, want)
          %Equal.sym(U32, nb, n, e) : O.Pre(Z.Out{Tree.reify(U32, t), dep, _}, o, want)
          (t, dep, n, {==}, f)
    case 1n+ +p:
      +nn = U32.to_nat(n)
      +X = Nat.mul(p, 4n)
      +wv = Tree.read(U32, t, s)
      +v = U32.or(U32.shrn(prev, lo), U32.shln(wv, hi))
      +hk4 : MNat.le(4n, d) = MNat.le_trans(4n, Nat.add(4n, X), d, MNat.le_add_right(4n, X), hd4)
      +hr4 : MNat.le(Nat.add(nn, 4n), U32.to_nat(want)) = MNat.le_trans(Nat.add(nn, 4n), Nat.add(nn, Nat.add(4n, X)), U32.to_nat(want), MNat.add_le_add_left(4n, Nat.add(4n, X), nn, MNat.le_add_right(4n, X)), hr)
      +e4 : {U32.to_nat((n + 4 : U32)) == Nat.add(nn, 4n) : Nat} = add4_nat(n, want, hr4)
      +eL1 : {1n+Nat.add(q, p) == L : Nat} = Equal.trans(Nat, 1n+Nat.add(q, p), Nat.add(q, 1n+p), L, Equal.sym(Nat, Nat.add(q, 1n+p), 1n+Nat.add(q, p), MNat.add_succ(q, p)), eqL)
      +hqL : MNat.le(1n+q, L) = (%eL1 : MNat.le(1n+q, _); MNat.le_add_right(q, p))
      +hj4s : MNat.le(Nat.add(Nat.mul(1n+q, 4n), 4n), String.length(o)) = MNat.le_trans(Nat.add(Nat.mul(1n+q, 4n), 4n), Nat.add(Nat.mul(L, 4n), 4n), String.length(o), MNat.add_le_add_right(Nat.mul(1n+q, 4n), Nat.mul(L, 4n), 4n, mul4_le(1n+q, L, hqL)), hL)
      +hsn : MNat.lt(U32.to_nat(s), nn) = (
        %Equal.sym(Nat, U32.to_nat(s), 1n+q, es) : MNat.lt(_, nn)
        %Equal.sym(Nat, nn, String.length(o), en) : MNat.lt(1n+q, _)
        MNat.lt_of_le_of_lt(1n+q, Nat.mul(1n+q, 4n), String.length(o), le_mul4(1n+q), MNat.lt_of_lt_of_le(Nat.mul(1n+q, 4n), Nat.add(Nat.mul(1n+q, 4n), 4n), String.length(o), MNat.lt_add_of_pos_right(Nat.mul(1n+q, 4n), 3n), hj4s)))
      +es1 : {U32.to_nat((s + 1 : U32)) == 1n+(1n+q) : Nat} = Equal.trans(Nat, U32.to_nat((s + 1 : U32)), 1n+U32.to_nat(s), 1n+(1n+q), O.inc_nat(s, n, hsn), Equal.cong(Nat, Nat, y => 1n+y, U32.to_nat(s), 1n+q, es))
      +hwn : MNat.lt(U32.to_nat(nw), U32.to_nat(want)) = MNat.lt_of_le_of_lt(U32.to_nat(nw), nn, U32.to_nat(want), (%Equal.sym(Nat, nn, Nat.mul(U32.to_nat(nw), 4n), hal) : MNat.le(U32.to_nat(nw), _); le_mul4(U32.to_nat(nw))), MNat.lt_of_lt_of_le(nn, Nat.add(nn, 4n), U32.to_nat(want), MNat.lt_add_of_pos_right(nn, 3n), hr4))
      +ew1 : {U32.to_nat((nw + 1 : U32)) == 1n+U32.to_nat(nw) : Nat} = O.inc_nat(nw, want, hwn)
      +en2 : {U32.to_nat((n + 4 : U32)) == String.length(O.cpy(4n, d, o)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {_ == String.length(O.cpy(4n, d, o)) : Nat}
        %Equal.sym(Nat, String.length(O.cpy(4n, d, o)), Nat.add(String.length(o), 4n), O.len_cpy(4n, d, o)) : {Nat.add(nn, 4n) == _ : Nat}
        %Equal.sym(Nat, nn, String.length(o), en) : {Nat.add(_, 4n) == Nat.add(String.length(o), 4n) : Nat}
        {==})
      +hal2 : {U32.to_nat((n + 4 : U32)) == Nat.mul(U32.to_nat((nw + 1 : U32)), 4n) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((nw + 1 : U32)), 1n+U32.to_nat(nw), ew1) : {U32.to_nat((n + 4 : U32)) == Nat.mul(_, 4n) : Nat}
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {_ == Nat.mul(1n+U32.to_nat(nw), 4n) : Nat}
        %Equal.sym(Nat, nn, Nat.mul(U32.to_nat(nw), 4n), hal) : {Nat.add(_, 4n) == Nat.mul(1n+U32.to_nat(nw), 4n) : Nat}
        MNat.add_comm(Nat.mul(U32.to_nat(nw), 4n), 4n))
      +sx = Nat.add(Nat.add(Nat.mul(q, 4n), r), d)
      +hs2 : {Nat.add(Nat.add(Nat.mul(1n+q, 4n), r), d) == U32.to_nat((n + 4 : U32)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {Nat.add(Nat.add(Nat.mul(1n+q, 4n), r), d) == _ : Nat}
        %hs : {Nat.add(Nat.add(Nat.mul(1n+q, 4n), r), d) == Nat.add(_, 4n) : Nat}
        Equal.sym(Nat, Nat.add(sx, 4n), Nat.add(4n, sx), MNat.add_comm(sx, 4n)))
      +hd42 : MNat.le(X, d) = MNat.le_trans(X, Nat.add(4n, X), d, MNat.le_add_left(X, 4n), hd4)
      +hL2 : MNat.le(Nat.add(Nat.mul(L, 4n), 4n), String.length(O.cpy(4n, d, o))) = MNat.le_trans(Nat.add(Nat.mul(L, 4n), 4n), String.length(o), String.length(O.cpy(4n, d, o)), hL, len_cpy_le(4n, d, o))
      +hr2 : MNat.le(Nat.add(U32.to_nat((n + 4 : U32)), X), U32.to_nat(want)) = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : MNat.le(Nat.add(_, X), U32.to_nat(want))
        %Equal.sym(Nat, Nat.add(Nat.add(nn, 4n), X), Nat.add(nn, Nat.add(4n, X)), MNat.add_assoc(nn, 4n, X)) : MNat.le(_, U32.to_nat(want))
        hr)
      +enb2 : {U32.to_nat(nb) == Nat.add(U32.to_nat((n + 4 : U32)), X) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 4 : U32)), Nat.add(nn, 4n), e4) : {U32.to_nat(nb) == Nat.add(_, X) : Nat}
        %Equal.sym(Nat, Nat.add(Nat.add(nn, 4n), X), Nat.add(nn, Nat.add(4n, X)), MNat.add_assoc(nn, 4n, X)) : {U32.to_nat(nb) == _ : Nat}
        enb)
      %Tree.tree_get(U32, t, s) : O.Pre(Z.Out{Z.cp.shift(1n+p, prev, _, s, nw, lo, hi), dep, nb}, O.cpy(Nat.mul(1n+p, 4n), d, o), want)
      %Packed.set_bridge(t, nw, v) : O.Pre(Z.Out{Z.cp.shift(p, wv, Array.get(U32, _, (s + 1 : U32)), (s + 1 : U32), (nw + 1 : U32), lo, hi), dep, nb}, O.cpy(Nat.mul(1n+p, 4n), d, o), want)
      shift_go(p, Packed.set(t, nw, v), dep, (n + 4 : U32), O.cpy(4n, d, o), want, d, r, lo, hi, wv, (s + 1 : U32), (nw + 1 : U32), nb, 1n+q, L, step_s(t, dep, n, o, want, d, r, lo, hi, prev, s, nw, q, st, w, en, hal, es, hs, hk4, hj4s, hr4), w, en2, hal2, es1, hs2, hd42, eL1, hL2, hr2, enb2)

# ---- U32 index facts for the match copy

def lane_lt4(+i: U32, l: Packed.Lane(i)) -> MNat.lt(U32.to_nat(U32.and(i, 3)), 4n):
  match l:
    case Tuple{e, h}:
      h

def lane_shift(+i: U32, l: Packed.Lane(i)) -> {Nat.mul(U32.to_nat(U32.and(i, 3)), 8n) == Bytes.shift(i) : Nat}:
  match l:
    case Tuple{e, h}:
      e

def al_of(+v: U32, +m: Nat, +e: {U32.to_nat(v) == Nat.mul(m, 4n) : Nat}) -> {U32.and(v, 3) == 0 : U32}:
  Lemmas.u32_to_nat_inj(U32.and(v, 3), 0, (
    %Equal.sym(Nat, U32.to_nat(U32.and(v, 3)), Nat.mod(U32.to_nat(v), 4n), Field.mask_mod(v, 2, {==})) : {_ == 0n : Nat}
    %Equal.sym(Nat, U32.to_nat(v), Nat.mul(m, 4n), e) : {Nat.mod(_, 4n) == 0n : Nat}
    MNat.mul_mod_left(m, 4n)))

def pos_of_ne(r: Nat, e: {Nat.is_eq(r, 0n) == False{} : Bool}) -> MNat.lt(0n, r):
  match r:
    case 0n:
      Empty.absurd(MNat.lt(0n, 0n), MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case 1n+p:
      {==}

def whole_nat(+len: U32) -> {U32.to_nat((len - (len .&. 3) : U32)) == Nat.mul(U32.to_nat(U32.shrn(len, 2n)), 4n) : Nat}:
  +K4 = Nat.mul(U32.to_nat(U32.shrn(len, 2n)), 4n)
  +r = U32.to_nat(U32.and(len, 3))
  +ei : {Nat.add(K4, r) == U32.to_nat(len) : Nat} = Packed.index_nat(len)
  +hle : MNat.le(r, U32.to_nat(len)) = (%ei : MNat.le(r, _); MNat.le_add_left(r, K4))
  %Equal.sym(Nat, U32.to_nat((len - (len .&. 3) : U32)), Nat.sub(U32.to_nat(len), r), Lemmas.u32_sub_nat(len, U32.and(len, 3), hle)) : {_ == K4 : Nat}
  %ei : {Nat.sub(_, r) == K4 : Nat}
  MNat.add_sub_cancel(K4, r)

def lt_zero(g: Nat, h: MNat.lt(g, 0n)) -> Empty:
  match g:
    case 0n:
      MNat.internal_false_ne_true(h)
    case 1n+p:
      MNat.internal_false_ne_true(h)

# lo = 8r for r in 1..3: the shifts that join two words.
def rlh_of(r: Nat, +lo32: U32, +el: {U32.to_nat(lo32) == Nat.mul(r, 8n) : Nat}, hr4: MNat.lt(r, 4n), hr0: MNat.lt(0n, r)) -> Rlh(r, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))):
  match r:
    case 0n:
      Empty.absurd(Rlh(0n, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))), MNat.internal_false_ne_true(hr0))
    case 1n+a:
      match a:
        case 0n:
          +e : {lo32 == 8 : U32} = Lemmas.u32_to_nat_inj(lo32, 8, el)
          (el, (%Equal.sym(U32, lo32, 8, e) : {U32.to_nat((32 - _ : U32)) == 24n : Nat}; {==}))
        case 1n+b:
          match b:
            case 0n:
              +e : {lo32 == 16 : U32} = Lemmas.u32_to_nat_inj(lo32, 16, el)
              (el, (%Equal.sym(U32, lo32, 16, e) : {U32.to_nat((32 - _ : U32)) == 16n : Nat}; {==}))
            case 1n+c:
              match c:
                case 0n:
                  +e : {lo32 == 24 : U32} = Lemmas.u32_to_nat_inj(lo32, 24, el)
                  (el, (%Equal.sym(U32, lo32, 24, e) : {U32.to_nat((32 - _ : U32)) == 8n : Nat}; {==}))
                case 1n+g:
                  Empty.absurd(Rlh(1n+1n+1n+1n+g, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))), lt_zero(g, hr4))

def lt_add_pos(+x: Nat, r: Nat, hr0: MNat.lt(0n, r)) -> MNat.lt(x, Nat.add(x, r)):
  match r:
    case 0n:
      Empty.absurd(MNat.lt(x, Nat.add(x, 0n)), MNat.internal_false_ne_true(hr0))
    case 1n+k:
      MNat.lt_add_of_pos_right(x, k)

# The last source word of a shifted copy lies below the aligned destination.
def hL_of(+q: Nat, +K: Nat, +r: Nat, +D: Nat, +w: Nat, +h: {Nat.add(Nat.add(Nat.mul(q, 4n), r), D) == Nat.mul(w, 4n) : Nat}, +hr0: MNat.lt(0n, r), +hd: MNat.le(Nat.mul(K, 4n), D)) -> MNat.le(Nat.add(Nat.mul(Nat.add(q, K), 4n), 4n), Nat.mul(w, 4n)):
  +Q = Nat.mul(q, 4n)
  +X = Nat.mul(Nat.add(q, K), 4n)
  +le1 : MNat.le(Nat.add(Q, Nat.mul(K, 4n)), Nat.add(Q, D)) = MNat.add_le_add_left(Nat.mul(K, 4n), D, Q, hd)
  +lt1 : MNat.lt(Nat.add(Q, D), Nat.mul(w, 4n)) = (%h : MNat.lt(Nat.add(Q, D), _); MNat.add_lt_add_right(Q, Nat.add(Q, r), D, lt_add_pos(Q, r, hr0)))
  +h3 : MNat.lt(X, Nat.mul(w, 4n)) = (%Equal.sym(Nat, X, Nat.add(Q, Nat.mul(K, 4n)), MNat.add_mul(q, K, 4n)) : MNat.lt(_, Nat.mul(w, 4n)); MNat.lt_of_le_of_lt(Nat.add(Q, Nat.mul(K, 4n)), Nat.add(Q, D), Nat.mul(w, 4n), le1, lt1))
  +h5 : MNat.le(1n+Nat.add(q, K), w) = MNat.succ_le_of_lt(Nat.add(q, K), w, MNat.lt_of_mul_lt_mul_right(Nat.add(q, K), w, 4n, h3))
  %Equal.sym(Nat, Nat.add(X, 4n), Nat.add(4n, X), MNat.add_comm(X, 4n)) : MNat.le(_, Nat.mul(w, 4n))
  mul4_le(1n+Nat.add(q, K), w, h5)

def pick_al(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: U32, +kU: U32, +nb: U32, +K: Nat, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +eK: {U32.to_nat(kU) == K : Nat}, +eas: {U32.and((n - d : U32), 3) == 0 : U32}, +ean: {U32.and(n, 3) == 0 : U32}, +hdn: MNat.le(U32.to_nat(d), U32.to_nat(n)), +hd4: MNat.le(Nat.mul(K, 4n), U32.to_nat(d)), +hr: MNat.le(Nat.add(U32.to_nat(n), Nat.mul(K, 4n)), U32.to_nat(want)), +enb: {U32.to_nat(nb) == Nat.add(U32.to_nat(n), Nat.mul(K, 4n)) : Nat}) -> O.Pre(Z.Out{Z.cp.pick(True{}, kU, Tree.reify(U32, t), (n - d : U32), n), dep, nb}, O.cpy(Nat.mul(K, 4n), U32.to_nat(d), o), want):
  +s = (n - d : U32)
  +D = U32.to_nat(d)
  +nn = U32.to_nat(n)
  +es : {U32.to_nat(s) == Nat.sub(nn, D) : Nat} = Lemmas.u32_sub_nat(n, d, hdn)
  +hal : {nn == Nat.mul(U32.to_nat(U32.shrn(n, 2n)), 4n) : Nat} = Packed.aligned_nat(n, ean)
  +hs : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(s, 2n)), 4n), D) == nn : Nat} = (
    %Packed.aligned_nat(s, eas) : {Nat.add(_, D) == nn : Nat}
    %Equal.sym(Nat, U32.to_nat(s), Nat.sub(nn, D), es) : {Nat.add(_, D) == nn : Nat}
    MNat.sub_add_cancel(nn, D, hdn))
  %Equal.sym(Nat, U32.to_nat(kU), K, eK) : O.Pre(Z.Out{Z.cp.words(_, Tree.reify(U32, t), U32.shrn(s, 2n), U32.shrn(n, 2n)), dep, nb}, O.cpy(Nat.mul(K, 4n), D, o), want)
  words_go(K, t, dep, n, o, want, D, U32.shrn(s, 2n), U32.shrn(n, 2n), nb, f, en, hal, hs, hd4, hr, enb)

def pick_sh(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: U32, +kU: U32, +nb: U32, +p: Nat, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +eK: {U32.to_nat(kU) == 1n+p : Nat}, +hr0: MNat.lt(0n, U32.to_nat(U32.and((n - d : U32), 3))), +ean: {U32.and(n, 3) == 0 : U32}, +hdn: MNat.le(U32.to_nat(d), U32.to_nat(n)), +hd4: MNat.le(Nat.mul(1n+p, 4n), U32.to_nat(d)), +hr: MNat.le(Nat.add(U32.to_nat(n), Nat.mul(1n+p, 4n)), U32.to_nat(want)), +enb: {U32.to_nat(nb) == Nat.add(U32.to_nat(n), Nat.mul(1n+p, 4n)) : Nat}) -> O.Pre(Z.Out{Z.cp.pick(False{}, kU, Tree.reify(U32, t), (n - d : U32), n), dep, nb}, O.cpy(Nat.mul(1n+p, 4n), U32.to_nat(d), o), want):
  +K = {1n+p : Nat}
  +s = (n - d : U32)
  +sw = U32.shrn(s, 2n)
  +nw = U32.shrn(n, 2n)
  +lo32 = U32.mul(U32.and(s, 3), 8)
  +D = U32.to_nat(d)
  +nn = U32.to_nat(n)
  +q = U32.to_nat(sw)
  +r = U32.to_nat(U32.and(s, 3))
  +Q = Nat.mul(q, 4n)
  +es : {U32.to_nat(s) == Nat.sub(nn, D) : Nat} = Lemmas.u32_sub_nat(n, d, hdn)
  +hal : {nn == Nat.mul(U32.to_nat(nw), 4n) : Nat} = Packed.aligned_nat(n, ean)
  +hs : {Nat.add(Nat.add(Q, r), D) == nn : Nat} = (
    %Equal.sym(Nat, Nat.add(Q, r), U32.to_nat(s), Packed.index_nat(s)) : {Nat.add(_, D) == nn : Nat}
    %Equal.sym(Nat, U32.to_nat(s), Nat.sub(nn, D), es) : {Nat.add(_, D) == nn : Nat}
    MNat.sub_add_cancel(nn, D, hdn))
  +hk4 : MNat.le(4n, D) = MNat.le_trans(4n, Nat.add(4n, Nat.mul(p, 4n)), D, MNat.le_add_right(4n, Nat.mul(p, 4n)), hd4)
  +h1 : MNat.le(Nat.add(Q, 4n), Nat.add(Nat.add(Q, r), D)) = MNat.le_trans(Nat.add(Q, 4n), Nat.add(Q, D), Nat.add(Nat.add(Q, r), D), MNat.add_le_add_left(4n, D, Q, hk4), MNat.add_le_add_right(Q, Nat.add(Q, r), D, MNat.le_add_right(Q, r)))
  +hjn : MNat.le(Nat.add(Q, 4n), nn) = (%hs : MNat.le(Nat.add(Q, 4n), _); h1)
  +hj4 : MNat.le(Nat.add(Q, 4n), String.length(o)) = (%en : MNat.le(Nat.add(Q, 4n), _); hjn)
  +hsn : MNat.lt(q, nn) = MNat.lt_of_le_of_lt(q, Q, nn, le_mul4(q), MNat.lt_of_lt_of_le(Q, Nat.add(Q, 4n), nn, MNat.lt_add_of_pos_right(Q, 3n), hjn))
  +es1 : {U32.to_nat((sw + 1 : U32)) == 1n+q : Nat} = O.inc_nat(sw, n, hsn)
  +hw : {Nat.add(Nat.add(Q, r), D) == Nat.mul(U32.to_nat(nw), 4n) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(Q, r), D), nn, Nat.mul(U32.to_nat(nw), 4n), hs, hal)
  +hLn : MNat.le(Nat.add(Nat.mul(Nat.add(q, K), 4n), 4n), Nat.mul(U32.to_nat(nw), 4n)) = hL_of(q, K, r, D, U32.to_nat(nw), hw, hr0, hd4)
  +hL : MNat.le(Nat.add(Nat.mul(Nat.add(q, K), 4n), 4n), String.length(o)) = (%en : MNat.le(Nat.add(Nat.mul(Nat.add(q, K), 4n), 4n), _); %Equal.sym(Nat, nn, Nat.mul(U32.to_nat(nw), 4n), hal) : MNat.le(Nat.add(Nat.mul(Nat.add(q, K), 4n), 4n), _); hLn)
  +el : {U32.to_nat(lo32) == Nat.mul(r, 8n) : Nat} = Equal.sym(Nat, Nat.mul(r, 8n), U32.to_nat(lo32), lane_shift(s, Packed.lane_facts(s)))
  +w = rlh_of(r, lo32, el, lane_lt4(s, Packed.lane_facts(s)), hr0)
  %Tree.tree_get(U32, t, sw) : O.Pre(Z.Out{Z.cp.shift.start(kU, sw, nw, lo32, _), dep, nb}, O.cpy(Nat.mul(K, 4n), D, o), want)
  %Equal.sym(Nat, U32.to_nat(kU), K, eK) : O.Pre(Z.Out{Z.cp.shift(_, Tree.read(U32, t, sw), Array.get(U32, Tree.reify(U32, t), (sw + 1 : U32)), (sw + 1 : U32), nw, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))), dep, nb}, O.cpy(Nat.mul(K, 4n), D, o), want)
  shift_go(K, t, dep, n, o, want, D, r, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32)), Tree.read(U32, t, sw), (sw + 1 : U32), nw, nb, q, Nat.add(q, K), rd_f(t, dep, n, o, want, sw, 4n, f, MNat.le_refl(4n), hj4), w, en, hal, es1, hs, hd4, {==}, hL, hr, enb)

def pick_zero(isal: Bool, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: U32, +kU: U32, +nb: U32, f: O.PreF<t, dep, n, o, want>, +eK: {U32.to_nat(kU) == 0n : Nat}, +enb: {U32.to_nat(nb) == U32.to_nat(n) : Nat}) -> O.Pre(Z.Out{Z.cp.pick(isal, kU, Tree.reify(U32, t), (n - d : U32), n), dep, nb}, o, want):
  match isal:
    case True{}:
      +s = (n - d : U32)
      +sw = U32.shrn(s, 2n)
      +nw = U32.shrn(n, 2n)
      +e : {nb == n : U32} = Lemmas.u32_to_nat_inj(nb, n, enb)
      %Equal.sym(Nat, U32.to_nat(kU), 0n, eK) : O.Pre(Z.Out{Z.cp.words(_, Tree.reify(U32, t), sw, nw), dep, nb}, o, want)
      %Equal.sym(U32, nb, n, e) : O.Pre(Z.Out{Tree.reify(U32, t), dep, _}, o, want)
      (t, dep, n, {==}, f)
    case False{}:
      +s = (n - d : U32)
      +sw = U32.shrn(s, 2n)
      +nw = U32.shrn(n, 2n)
      +lo32 = U32.mul(U32.and(s, 3), 8)
      +e : {nb == n : U32} = Lemmas.u32_to_nat_inj(nb, n, enb)
      %Tree.tree_get(U32, t, sw) : O.Pre(Z.Out{Z.cp.shift.start(kU, sw, nw, lo32, _), dep, nb}, o, want)
      %Equal.sym(Nat, U32.to_nat(kU), 0n, eK) : O.Pre(Z.Out{Z.cp.shift(_, Tree.read(U32, t, sw), Array.get(U32, Tree.reify(U32, t), (sw + 1 : U32)), (sw + 1 : U32), nw, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))), dep, nb}, o, want)
      %Tree.tree_get(U32, t, (sw + 1 : U32)) : O.Pre(Z.Out{Z.cp.shift(0n, Tree.read(U32, t, sw), _, (sw + 1 : U32), nw, U32.to_nat(lo32), U32.to_nat((32 - lo32 : U32))), dep, nb}, o, want)
      %Equal.sym(U32, nb, n, e) : O.Pre(Z.Out{Tree.reify(U32, t), dep, _}, o, want)
      (t, dep, n, {==}, f)


def whole_pick(K: Nat, isal: Bool, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +d: U32, +kU: U32, +nb: U32, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +eK: {U32.to_nat(kU) == K : Nat}, +eal: {U32.is_eq(U32.and((n - d : U32), 3), 0) == isal : Bool}, +ean: {U32.and(n, 3) == 0 : U32}, +hdn: MNat.le(U32.to_nat(d), U32.to_nat(n)), +hd4: MNat.le(Nat.mul(K, 4n), U32.to_nat(d)), +hr: MNat.le(Nat.add(U32.to_nat(n), Nat.mul(K, 4n)), U32.to_nat(want)), +enb: {U32.to_nat(nb) == Nat.add(U32.to_nat(n), Nat.mul(K, 4n)) : Nat}) -> O.Pre(Z.Out{Z.cp.pick(isal, kU, Tree.reify(U32, t), (n - d : U32), n), dep, nb}, O.cpy(Nat.mul(K, 4n), U32.to_nat(d), o), want):
  match K isal:
    case 0n _:
      pick_zero(isal, t, dep, n, o, want, d, kU, nb, f, eK, Equal.trans(Nat, U32.to_nat(nb), Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), enb, MNat.add_zero(U32.to_nat(n))))
    case 1n+p True{}:
      pick_al(t, dep, n, o, want, d, kU, nb, 1n+p, f, en, eK, Packed.u32_eq_true(U32.and((n - d : U32), 3), 0, eal), ean, hdn, hd4, hr, enb)
    case 1n+p False{}:
      +r = U32.to_nat(U32.and((n - d : U32), 3))
      +hr0 : MNat.lt(0n, r) = pos_of_ne(r, Equal.trans(Bool, Nat.is_eq(r, U32.to_nat(0)), U32.is_eq(U32.and((n - d : U32), 3), 0), False{}, Equal.sym(Bool, U32.is_eq(U32.and((n - d : U32), 3), 0), Nat.is_eq(r, U32.to_nat(0)), Lemmas.u32_is_eq_nat(U32.and((n - d : U32), 3), 0)), eal))
      pick_sh(t, dep, n, o, want, d, kU, nb, p, f, en, eK, hr0, ean, hdn, hd4, hr, enb)
# An aligned output: whole words, then the tail through the byte loop.
def whole_t(+K: Nat, isal: Bool, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +len1: U32, +d: U32, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +eK: {U32.to_nat(U32.shrn(len1, 2n)) == K : Nat}, +eal: {U32.is_eq(U32.and((n - d : U32), 3), 0) == isal : Bool}, +ean: {U32.and(n, 3) == 0 : U32}, +hk: MNat.le(Nat.add(U32.to_nat(n), U32.to_nat(len1)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hdn: MNat.le(U32.to_nat(d), U32.to_nat(n)), +hno: MNat.le(U32.to_nat(len1), U32.to_nat(d))) -> O.Pre(Z.cp.whole(True{}, len1, d, Z.Out{Tree.reify(U32, t), dep, n}), O.cpy(U32.to_nat(len1), U32.to_nat(d), o), want):
  +nn = U32.to_nat(n)
  +D = U32.to_nat(d)
  +L1 = U32.to_nat(len1)
  +T = U32.to_nat(U32.and(len1, 3))
  +K4 = Nat.mul(K, 4n)
  +s = (n - d : U32)
  +whole = (len1 - (len1 .&. 3) : U32)
  +nb = (n + whole : U32)
  +eL : {Nat.add(K4, T) == L1 : Nat} = (%eK : {Nat.add(Nat.mul(_, 4n), T) == L1 : Nat}; Packed.index_nat(len1))
  +ew : {U32.to_nat(whole) == K4 : Nat} = (%eK : {U32.to_nat(whole) == Nat.mul(_, 4n) : Nat}; whole_nat(len1))
  +hKL : MNat.le(K4, L1) = (%eL : MNat.le(K4, _); MNat.le_add_right(K4, T))
  +hr : MNat.le(Nat.add(nn, K4), U32.to_nat(want)) = MNat.le_trans(Nat.add(nn, K4), Nat.add(nn, L1), U32.to_nat(want), MNat.add_le_add_left(K4, L1, nn, hKL), hk)
  +hd4 : MNat.le(K4, D) = MNat.le_trans(K4, L1, D, hKL, hno)
  +hwh : MNat.le(Nat.add(nn, U32.to_nat(whole)), U32.to_nat(want)) = (%Equal.sym(Nat, U32.to_nat(whole), K4, ew) : MNat.le(Nat.add(nn, _), U32.to_nat(want)); hr)
  +enw : {U32.to_nat(nb) == Nat.add(nn, U32.to_nat(whole)) : Nat} = Lemmas.u32_add_nat(n, whole, MNat.lt_of_le_of_lt(Nat.add(nn, U32.to_nat(whole)), U32.to_nat(want), Lemmas.pow2(32n), hwh, Lemmas.u32_to_nat_lt(want)))
  +enb : {U32.to_nat(nb) == Nat.add(nn, K4) : Nat} = (%ew : {U32.to_nat(nb) == Nat.add(nn, _) : Nat}; enw)
  +o2 = O.cpy(K4, D, o)
  hp : O.Pre(Z.Out{Z.cp.pick(isal, U32.shrn(len1, 2n), Tree.reify(U32, t), s, n), dep, nb}, o2, want) = whole_pick(K, isal, t, dep, n, o, want, d, U32.shrn(len1, 2n), nb, f, en, eK, eal, ean, hdn, hd4, hr, enb)
  +hlen2 : {String.length(o2) == Nat.add(String.length(o), K4) : Nat} = O.len_cpy(K4, D, o)
  +hkT : MNat.le(Nat.add(String.length(o2), T), U32.to_nat(want)) = (
    %Equal.sym(Nat, String.length(o2), Nat.add(String.length(o), K4), hlen2) : MNat.le(Nat.add(_, T), U32.to_nat(want))
    %Equal.sym(Nat, Nat.add(Nat.add(String.length(o), K4), T), Nat.add(String.length(o), Nat.add(K4, T)), MNat.add_assoc(String.length(o), K4, T)) : MNat.le(_, U32.to_nat(want))
    %Equal.sym(Nat, Nat.add(K4, T), L1, eL) : MNat.le(Nat.add(String.length(o), _), U32.to_nat(want))
    %en : MNat.le(Nat.add(_, L1), U32.to_nat(want))
    hk)
  +hd2 : MNat.le(D, String.length(o2)) = MNat.le_trans(D, String.length(o), String.length(o2), (%en : MNat.le(D, _); hdn), len_cpy_le(K4, D, o))
  +E : {O.cpy(T, D, o2) == O.cpy(L1, D, o) : String} = Equal.trans(String, O.cpy(T, D, o2), O.cpy(Nat.add(K4, T), D, o), O.cpy(L1, D, o), Equal.sym(String, O.cpy(Nat.add(K4, T), D, o), O.cpy(T, D, o2), cpy_add(K4, T, D, o)), Equal.cong(Nat, String, x => O.cpy(x, D, o), Nat.add(K4, T), L1, eL))
  %Equal.sym(Bool, U32.is_eq(U32.and(s, 3), 0), isal, eal) : O.Pre(Z.cp.go(T, d, Z.Out{Z.cp.pick(_, U32.shrn(len1, 2n), Tree.reify(U32, t), s, n), dep, nb}), O.cpy(L1, D, o), want)
  %E : O.Pre(Z.cp.go(T, d, Z.Out{Z.cp.pick(isal, U32.shrn(len1, 2n), Tree.reify(U32, t), s, n), dep, nb}), _, want)
  O.pre_go(T, Z.Out{Z.cp.pick(isal, U32.shrn(len1, 2n), Tree.reify(U32, t), s, n), dep, nb}, o2, want, d, hp, hkT, hd1, hd2)

# ---- the whole match copy

def min_pick(c: Bool, +x: Word(32n), +y: Word(32n), +ec: {U32.is_lt(U32{x}, U32{y}) == c : Bool}) -> MNat.le(U32.to_nat(Bool.pick(U32, c, U32{x}, U32{y})), U32.to_nat(U32{x})):
  match c:
    case True{}:
      MNat.le_refl(U32.to_nat(U32{x}))
    case False{}:
      MNat.le_of_not_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y}), Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), U32.is_lt(U32{x}, U32{y}), False{}, Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), Lemmas.u32_is_lt_nat(U32{x}, U32{y})), ec))

def min_le(+a: U32, +b: U32) -> MNat.le(U32.to_nat(U32.min(a, b)), U32.to_nat(a)):
  match a b:
    case U32{+x} U32{+y}:
      min_pick(U32.is_lt(U32{x}, U32{y}), x, y, {==})

def packed_a(al: Bool, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +len1: U32, +d: U32, f: O.PreF<t, dep, n, o, want>, +en: {U32.to_nat(n) == String.length(o) : Nat}, +ea: {U32.is_eq(U32.and(n, 3), 0) == al : Bool}, +hk: MNat.le(Nat.add(String.length(o), U32.to_nat(len1)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o)), +hno: MNat.le(U32.to_nat(len1), U32.to_nat(d))) -> O.Pre(Z.cp.whole(al, len1, d, Z.Out{Tree.reify(U32, t), dep, n}), O.cpy(U32.to_nat(len1), U32.to_nat(d), o), want):
  match al:
    case False{}:
      O.pre_go(U32.to_nat(len1), Z.Out{Tree.reify(U32, t), dep, n}, o, want, d, (t, dep, n, {==}, f), hk, hd1, hd2)
    case True{}:
      +hk2 : MNat.le(Nat.add(U32.to_nat(n), U32.to_nat(len1)), U32.to_nat(want)) = (%Equal.sym(Nat, U32.to_nat(n), String.length(o), en) : MNat.le(Nat.add(_, U32.to_nat(len1)), U32.to_nat(want)); hk)
      +hdn : MNat.le(U32.to_nat(d), U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), String.length(o), en) : MNat.le(U32.to_nat(d), _); hd2)
      whole_t(U32.to_nat(U32.shrn(len1, 2n)), U32.is_eq(U32.and((n - d : U32), 3), 0), t, dep, n, o, want, len1, d, f, en, {==}, {==}, Packed.u32_eq_true(U32.and(n, 3), 0, ea), hk2, hd1, hdn, hno)

def packed_n(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +len1: U32, +d: U32, r: {U32.to_nat(n) == String.length(o) : Nat} & O.PreF<t, dep, n, o, want>, +hk: MNat.le(Nat.add(String.length(o), U32.to_nat(len1)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o)), +hno: MNat.le(U32.to_nat(len1), U32.to_nat(d))) -> O.Pre(Z.cp.packed(len1, d, Z.Out{Tree.reify(U32, t), dep, n}), O.cpy(U32.to_nat(len1), U32.to_nat(d), o), want):
  match r:
    case Tuple{+en, f}:
      packed_a(U32.is_eq(U32.and(n, 3), 0), t, dep, n, o, want, len1, d, f, en, {==}, hk, hd1, hd2, hno)

def packed_pre(-y: Z.Out, +o: String, +want: U32, +len1: U32, +d: U32, h: O.Pre(y, o, want), +hk: MNat.le(Nat.add(String.length(o), U32.to_nat(len1)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o)), +hno: MNat.le(U32.to_nat(len1), U32.to_nat(d))) -> O.Pre(Z.cp.packed(len1, d, y), O.cpy(U32.to_nat(len1), U32.to_nat(d), o), want):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{+n, Tuple{ex, f}}}}:
      %Equal.sym(Z.Out, y, Z.Out{Tree.reify(U32, t), dep, n}, ex) : O.Pre(Z.cp.packed(len1, d, _), O.cpy(U32.to_nat(len1), U32.to_nat(d), o), want)
      packed_n(t, dep, n, o, want, len1, d, O.n_of(t, dep, n, o, want, f), hk, hd1, hd2, hno)

def pre_start(-x: Z.Out, +o: String, +want: U32, +len: U32, +d: U32, h: O.Pre(x, o, want), +hk: MNat.le(Nat.add(String.length(o), U32.to_nat(len)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o)), +hno: MNat.le(U32.to_nat(len), U32.to_nat(d))) -> O.Pre(Z.cp.start(len, d, x), O.cpy(U32.to_nat(len), U32.to_nat(d), o), want):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{+n, Tuple{ex, f}}}}:
      +D = U32.to_nat(d)
      +L = U32.to_nat(len)
      +prefix = U32.min(len, U32.and(U32.sub(4, U32.and(n, 3)), 3))
      +P = U32.to_nat(prefix)
      +len1 = (len - prefix : U32)
      +L1 = U32.to_nat(len1)
      +hPL : MNat.le(P, L) = min_le(len, U32.and(U32.sub(4, U32.and(n, 3)), 3))
      +e1 : {L1 == Nat.sub(L, P) : Nat} = Lemmas.u32_sub_nat(len, prefix, hPL)
      +eL : {Nat.add(P, L1) == L : Nat} = (%Equal.sym(Nat, L1, Nat.sub(L, P), e1) : {Nat.add(P, _) == L : Nat}; MNat.add_sub_of_le(P, L, hPL))
      +hkP : MNat.le(Nat.add(String.length(o), P), U32.to_nat(want)) = MNat.le_trans(Nat.add(String.length(o), P), Nat.add(String.length(o), L), U32.to_nat(want), MNat.add_le_add_left(P, L, String.length(o), hPL), hk)
      h1 = O.pre_go(P, Z.Out{Tree.reify(U32, t), dep, n}, o, want, d, (t, dep, n, {==}, f), hkP, hd1, hd2)
      +o1 = O.cpy(P, D, o)
      +hk1 : MNat.le(Nat.add(String.length(o1), L1), U32.to_nat(want)) = (
        %Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), P), O.len_cpy(P, D, o)) : MNat.le(Nat.add(_, L1), U32.to_nat(want))
        %Equal.sym(Nat, Nat.add(Nat.add(String.length(o), P), L1), Nat.add(String.length(o), Nat.add(P, L1)), MNat.add_assoc(String.length(o), P, L1)) : MNat.le(_, U32.to_nat(want))
        %Equal.sym(Nat, Nat.add(P, L1), L, eL) : MNat.le(Nat.add(String.length(o), _), U32.to_nat(want))
        hk)
      +hd21 : MNat.le(D, String.length(o1)) = MNat.le_trans(D, String.length(o), String.length(o1), hd2, len_cpy_le(P, D, o))
      +hno1 : MNat.le(L1, D) = MNat.le_trans(L1, L, D, (%Equal.sym(Nat, L1, Nat.sub(L, P), e1) : MNat.le(_, L); MNat.sub_le(L, P)), hno)
      +E : {O.cpy(L1, D, o1) == O.cpy(L, D, o) : String} = Equal.trans(String, O.cpy(L1, D, o1), O.cpy(Nat.add(P, L1), D, o), O.cpy(L, D, o), Equal.sym(String, O.cpy(Nat.add(P, L1), D, o), O.cpy(L1, D, o1), cpy_add(P, L1, D, o)), Equal.cong(Nat, String, z => O.cpy(z, D, o), Nat.add(P, L1), L, eL))
      %Equal.sym(Z.Out, x, Z.Out{Tree.reify(U32, t), dep, n}, ex) : O.Pre(Z.cp.start(len, d, _), O.cpy(L, D, o), want)
      %E : O.Pre(Z.cp.packed(len1, d, Z.cp.go(P, d, Z.Out{Tree.reify(U32, t), dep, n})), _, want)
      packed_pre(Z.cp.go(P, d, Z.Out{Tree.reify(U32, t), dep, n}), o1, want, len1, d, h1, hk1, hd1, hd21, hno1)

# inflate's match copy, either path, appends len bytes, each copied from d back.
def pre_match(flag: Bool, -x: Z.Out, +o: String, +want: U32, +len: U32, +d: U32, h: O.Pre(x, o, want), +ef: {U32.is_le(len, d) == flag : Bool}, +hk: MNat.le(Nat.add(String.length(o), U32.to_nat(len)), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> O.Pre(Z.cp.match(flag, len, d, x), O.cpy(U32.to_nat(len), U32.to_nat(d), o), want):
  match flag:
    case False{}:
      O.pre_go(U32.to_nat(len), x, o, want, d, h, hk, hd1, hd2)
    case True{}:
      +hno : MNat.le(U32.to_nat(len), U32.to_nat(d)) = Equal.trans(Bool, Nat.is_le(U32.to_nat(len), U32.to_nat(d)), U32.is_le(len, d), True{}, Equal.sym(Bool, U32.is_le(len, d), Nat.is_le(U32.to_nat(len), U32.to_nat(d)), Lemmas.u32_is_le_nat(len, d)), ef)
      pre_start(x, o, want, len, d, h, hk, hd1, hd2, hno)
