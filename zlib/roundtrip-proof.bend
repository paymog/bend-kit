# inflate(deflate(b)) == Some{b}: the block loop's bits, finished as bytes, decode back to the input.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./writer-proof.bend as W
import ./tok-proof.bend as T
import ./out-proof.bend as O
import ./loop-proof.bend as L
import ./stream-proof.bend as S
import ./match-proof.bend as P
import ./lz-proof.bend as M
import ./distance-proof.bend as X
import ./len-proof.bend as LP
import ./rt-proof.bend as RT
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/position-proof.bend as PP
import ../bytes/bytes.bend as LB
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ../bytes/canonical-model.bend as BM
import ../bytes/reverse-proof.bend as Rev
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the blocks as the stream decoder sees them

def lbits_s(+t: List<&2, S.Blk>, +b: S.Blk, +r: List<&2, Bool>) -> {RT.lbits(Con{b, t}, r) == S.sbits(t, b, r) : List<&2, Bool>}:
  match t:
    case Nil{}:
      {==}
    case Con{+b2, +t2}:
      %lbits_s(t2, b2, r) : {S.bbits(b, RT.lbits(Con{b2, t2}, r)) == S.bbits(b, _) : List<&2, Bool>}
      {==}

def lexp_s(+t: List<&2, S.Blk>, +b: S.Blk, +o: String) -> {RT.lexp(Con{b, t}, o) == S.sexp(t, b, o) : String}:
  match t:
    case Nil{}:
      {==}
    case Con{+b2, +t2}:
      lexp_s(t2, b2, L.expand(S.bxs(b), o))

def lfuel_s(+t: List<&2, S.Blk>, +b: S.Blk, +f: Nat) -> {S.sfuel(t, b, f) == Nat.add(RT.lfuel(Con{b, t}), f) : Nat}:
  match t:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(1n+L.nsteps(S.bxs(b)), 0n), 1n+L.nsteps(S.bxs(b)), MNat.add_zero(1n+L.nsteps(S.bxs(b)))) : {Nat.add(1n+L.nsteps(S.bxs(b)), f) == Nat.add(_, f) : Nat}
      {==}
    case Con{+b2, +t2}:
      +A : Nat = 1n+L.nsteps(S.bxs(b))
      +lc = RT.lfuel(Con{b2, t2})
      %Equal.sym(Nat, S.sfuel(t2, b2, f), Nat.add(lc, f), lfuel_s(t2, b2, f)) : {Nat.add(A, _) == Nat.add(Nat.add(A, lc), f) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(A, lc), f), Nat.add(A, Nat.add(lc, f)), MNat.add_assoc(A, lc, f))

def lok_all(+t: List<&2, S.Blk>, +b: S.Blk, +o: String, +h: RT.LOk(Con{b, t}, o)) -> S.AllOk(t, b, o):
  match t:
    case Nil{}:
      match h:
        case Tuple{+hk, Tuple{+eb, u}}:
          (hk, eb)
    case Con{+b2, +t2}:
      match h:
        case Tuple{+hk, Tuple{+eb, +hr}}:
          (hk, (eb, lok_all(t2, b2, L.expand(S.bxs(b), o), hr)))

def go_done(f: Nat, -b: Z.Br, -x: Z.Out, +lt: Bool) -> {Z.inf.go(f, Z.Is{b, x, Z.MoDone{}, lt}) == Z.Is{b, x, Z.MoDone{}, lt} : Z.Is}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def pad_split(+c: Nat, +xs: List<&2, Bool>, +h: MNat.le(B.len(xs), c)) -> {B.pad(c, xs) == B.app(xs, B.zs(Nat.sub(c, B.len(xs)))) : List<&2, Bool>}:
  +k = Nat.sub(c, B.len(xs))
  %B.pad_nil(k) : {B.pad(c, xs) == B.app(xs, _) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(xs, B.pad(k, Nil{})), B.pad(Nat.add(B.len(xs), k), B.app(xs, Nil{})), B.app_pad(xs, k, Nil{})) : {B.pad(c, xs) == _ : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(xs, Nil{}), xs, B.app_nil(xs)) : {B.pad(c, xs) == B.pad(Nat.add(B.len(xs), k), _) : List<&2, Bool>}
  %Equal.sym(Nat, Nat.add(B.len(xs), k), c, MNat.add_sub_of_le(B.len(xs), c, h)) : {B.pad(c, xs) == B.pad(_, xs) : List<&2, Bool>}
  {==}

# ---- U32 and bit-count arithmetic

def sub0(+x: U32) -> {(x - 0 : U32) == x : U32}:
  Lemmas.u32_to_nat_inj((x - 0 : U32), x, Equal.trans(Nat, U32.to_nat((x - 0 : U32)), Nat.sub(U32.to_nat(x), 0n), U32.to_nat(x), Lemmas.u32_sub_nat(x, 0, MNat.zero_le(U32.to_nat(x))), MNat.sub_zero(U32.to_nat(x))))

def le0(+x: U32) -> {U32.is_le(0, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(0, x), Nat.is_le(0n, U32.to_nat(x)), True{}, Lemmas.u32_is_le_nat(0, x), MNat.zero_le(U32.to_nat(x)))

def rounded_mul8(k: Nat) -> {PP.rounded(Nat.mul(k, 8n)) == Nat.mul(k, 8n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      %Equal.sym(Nat, PP.rounded(8n+Nat.mul(j, 8n)), 8n+PP.rounded(Nat.mul(j, 8n)), PP.rounded_step(Nat.mul(j, 8n))) : {_ == 8n+Nat.mul(j, 8n) : Nat}
      %Equal.sym(Nat, PP.rounded(Nat.mul(j, 8n)), Nat.mul(j, 8n), rounded_mul8(j)) : {8n+_ == 8n+Nat.mul(j, 8n) : Nat}
      {==}

def rounded_le(+a: Nat, +b: Nat, +h: MNat.le(a, b)) -> MNat.le(PP.rounded(a), PP.rounded(b)):
  MNat.mul_le_mul_right(Nat.div(Nat.add(a, 7n), 8n), Nat.div(Nat.add(b, 7n), 8n), 8n, MNat.div_le_div(Nat.add(a, 7n), Nat.add(b, 7n), 7n, MNat.add_le_add_right(a, b, 7n, h)))

def cap_rounded(+d: Nat) -> {PP.rounded(TB.cap(d)) == TB.cap(d) : Nat}:
  +M8 = Nat.mul(Nat.mul(Lemmas.pow2(d), 4n), 8n)
  +e : {M8 == TB.cap(d) : Nat} = MNat.mul_assoc(Lemmas.pow2(d), 4n, 8n)
  %e : {PP.rounded(_) == _ : Nat}
  rounded_mul8(Nat.mul(Lemmas.pow2(d), 4n))

# The writer's bytes, read back as bits, hold rounded(L) bits.
def total_eq(+L: Nat, +n35: Nat, +e35: {n35 == 35n : Nat}, +h: MNat.lt(Nat.add(PP.rounded(L), 7n), Lemmas.pow2(n35))) -> {Nat.mul(U32.to_nat(Bits.pos.bytes(PP.rounded(L))), 8n) == PP.rounded(L) : Nat}:
  +p = PP.rounded(L)
  +h2 : MNat.lt(Nat.add(p, 7n), Lemmas.pow2(35n)) = (%e35 : MNat.lt(Nat.add(p, 7n), Lemmas.pow2(_)); h)
  Equal.trans(Nat, Nat.mul(U32.to_nat(Bits.pos.bytes(p)), 8n), PP.rounded(p), p, PP.finish_product(p, h2), rounded_mul8(Nat.div(Nat.add(L, 7n), 8n)))

def plus14(+L: Nat, +Y: Nat, +h: MNat.le(L, Y)) -> MNat.le(Nat.add(Nat.add(L, 7n), 7n), Nat.add(Y, 31n)):
  %Equal.sym(Nat, Nat.add(Nat.add(L, 7n), 7n), Nat.add(L, Nat.add(7n, 7n)), MNat.add_assoc(L, 7n, 7n)) : MNat.le(_, Nat.add(Y, 31n))
  MNat.add_le_add(L, 14n, Y, 31n, h, {==})

def two_le(+q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}) -> MNat.le(2n, Lemmas.pow2(q)):
  LP.le_pow(1n, q, 14n, Equal.trans(Nat, Nat.add(14n, 1n), Nat.add(6n, 9n), q, {==}, eq))

def le_mul_pos(+m: Nat, K: Nat, +h: MNat.lt(0n, K)) -> MNat.le(m, Nat.mul(m, K)):
  match K:
    case 0n:
      Empty.absurd(MNat.le(m, Nat.mul(m, 0n)), MNat.lt_irrefl(0n)(h))
    case 1n+ +k:
      MNat.le_mul_of_pos_right(m, k)

# 128 + K <= 128 K once K >= 2: a block's allowance fits the loop's bound.
def hw_k(K: Nat, +h: MNat.le(2n, K)) -> MNat.le(128n+K, LP.sh(7n, K)):
  match K:
    case 0n:
      Empty.absurd(MNat.le(128n, LP.sh(7n, 0n)), B.absurd_le(1n, h))
    case 1n+k:
      match k:
        case 0n:
          Empty.absurd(MNat.le(129n, LP.sh(7n, 1n)), B.absurd_le(0n, h))
        case 1n+ +j:
          MNat.le_trans(130n+j, 130n+LP.sh(7n, j), 256n+LP.sh(7n, j), MNat.add_le_add_left(j, LP.sh(7n, j), 130n, LP.sh_ge(7n, j)), MNat.add_le_add_right(130n, 256n, LP.sh(7n, j), {==}))

def sum_lt(+A: Nat, +Bn: Nat, +e: Nat, +hA: MNat.lt(A, Lemmas.pow2(e)), +hB: MNat.le(Bn, Lemmas.pow2(e))) -> MNat.lt(Nat.add(A, Bn), Lemmas.pow2(1n+e)):
  +Pe = Lemmas.pow2(e)
  %Equal.sym(Nat, Nat.double(Pe), Nat.add(Pe, Pe), MNat.double_eq_add(Pe)) : MNat.lt(Nat.add(A, Bn), _)
  MNat.lt_of_lt_of_le(Nat.add(A, Bn), Nat.add(Pe, Bn), Nat.add(Pe, Pe), MNat.add_lt_add_right(A, Pe, Bn, hA), MNat.add_le_add_left(Bn, Pe, Pe, hB))

# Inputs under 2^26 bytes meet every bound the round trip needs. The exponents stay abstract:
# the checker overflows when it expands a large power of two (bendlang/bend#1071).
def b32(+N: Nat, +e: Nat, +ee: {e == 26n : Nat}, +f: Nat, +ef: {f == 32n : Nat}, +hN: MNat.lt(N, Lemmas.pow2(e))) -> MNat.lt(Nat.add(N, 3n), Lemmas.pow2(f)):
  +h3 : MNat.le(3n, Lemmas.pow2(e)) = MNat.le_trans(3n, Lemmas.pow2(2n), Lemmas.pow2(e), {==}, LP.le_pow(2n, e, 24n, (%Equal.sym(Nat, e, 26n, ee) : {Nat.add(24n, 2n) == _ : Nat}; {==})))
  +ek : {Nat.add(5n, 1n+e) == f : Nat} = (%Equal.sym(Nat, f, 32n, ef) : {Nat.add(5n, 1n+e) == _ : Nat}; %Equal.sym(Nat, e, 26n, ee) : {Nat.add(5n, 1n+_) == 32n : Nat}; {==})
  MNat.lt_of_lt_of_le(Nat.add(N, 3n), Lemmas.pow2(1n+e), Lemmas.pow2(f), sum_lt(N, 3n, e, hN, h3), LP.le_pow(1n+e, f, 5n, ek))

def b35_plus(+N: Nat, +e: Nat, +ee: {e == 26n : Nat}, +q: Nat, +eq: {q == 15n : Nat}, +g: Nat, +eg: {g == 35n : Nat}, +tail: Nat, +ht: MNat.le(tail, 256n), +hN: MNat.lt(N, Lemmas.pow2(e))) -> MNat.lt(Nat.add(Nat.add(LP.sh(8n, N), RT.CC(q)), tail), Lemmas.pow2(g)):
  +Pq = Lemmas.pow2(q)
  +P33 = Lemmas.pow2(7n+e)
  +sN = LP.sh(8n, N)
  +hs : MNat.lt(sN, Lemmas.pow2(8n+e)) = (%LP.sh_pow2(8n, e) : MNat.lt(sN, _); LP.sh_lt(8n, N, Lemmas.pow2(e), hN))
  +hq : MNat.le(Pq, P33) = LP.le_pow(q, 7n+e, 18n, (%Equal.sym(Nat, q, 15n, eq) : {Nat.add(18n, _) == 7n+e : Nat}; %Equal.sym(Nat, e, 26n, ee) : {Nat.add(18n, 15n) == 7n+_ : Nat}; {==}))
  +h384 : MNat.le(384n, P33) = MNat.le_trans(384n, Lemmas.pow2(9n), P33, {==}, LP.le_pow(9n, 7n+e, 24n, (%Equal.sym(Nat, e, 26n, ee) : {Nat.add(24n, 9n) == 7n+_ : Nat}; {==})))
  +hhead : MNat.le(Nat.add(128n, tail), P33) = MNat.le_trans(Nat.add(128n, tail), 384n, P33, MNat.add_le_add_left(tail, 256n, 128n, ht), h384)
  +hc : MNat.le(Nat.add(RT.CC(q), tail), Lemmas.pow2(8n+e)) = (
    %Equal.sym(Nat, Nat.double(P33), Nat.add(P33, P33), MNat.double_eq_add(P33)) : MNat.le(Nat.add(RT.CC(q), tail), _)
    %MNat.add_comm(tail, Pq) : MNat.le(128n+_, Nat.add(P33, P33))
    MNat.add_le_add(Nat.add(128n, tail), Pq, P33, P33, hhead, hq))
  +e9 : {9n+e == g : Nat} = Equal.trans(Nat, 9n+e, 35n, g, (%Equal.sym(Nat, e, 26n, ee) : {9n+_ == 35n : Nat}; {==}), Equal.sym(Nat, g, 35n, eg))
  %Equal.sym(Nat, Nat.add(Nat.add(sN, RT.CC(q)), tail), Nat.add(sN, Nat.add(RT.CC(q), tail)), MNat.add_assoc(sN, RT.CC(q), tail)) : MNat.lt(_, Lemmas.pow2(g))
  %e9 : MNat.lt(Nat.add(sN, Nat.add(RT.CC(q), tail)), Lemmas.pow2(_))
  sum_lt(sN, Nat.add(RT.CC(q), tail), 8n+e, hs, hc)

def b35(+N: Nat, +e: Nat, +ee: {e == 26n : Nat}, +q: Nat, +eq: {q == 15n : Nat}, +g: Nat, +eg: {g == 35n : Nat}, +hN: MNat.lt(N, Lemmas.pow2(e))) -> MNat.lt(Nat.add(Nat.add(LP.sh(8n, N), RT.CC(q)), 31n), Lemmas.pow2(g)):
  b35_plus(N, e, ee, q, eq, g, eg, 31n, {==}, hN)

# ---- the input as its byte string

def take_succ(j: Nat, +s: String, +h: MNat.lt(j, String.length(s))) -> {BM.take_s(1n+j, s) == BM.take_s(j, s) ++ SCon{Chr{BM.byte_at(s, j)}, SNil{}} : String}:
  match j s:
    case _ SNil{}:
      Empty.absurd({BM.take_s(1n+j, SNil{}) == BM.take_s(j, SNil{}) ++ SCon{Chr{BM.byte_at(SNil{}, j)}, SNil{}} : String}, MNat.internal_false_ne_true(h))
    case 0n SCon{Chr{+c}, +t}:
      {==}
    case 1n+ +p SCon{Chr{+c}, +t}:
      Equal.cong(String, String, r => SCon{Chr{c}, r}, BM.take_s(1n+p, t), BM.take_s(p, t) ++ SCon{Chr{BM.byte_at(t, p)}, SNil{}}, take_succ(p, t, h))

# A natural below 2^32 survives the trip through U32. Kept apart: a context that mentions 2^32
# makes the checker overflow while printing an error (bendlang/bend#1071).
def fits32(+j: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +h: MNat.lt(j, Lemmas.pow2(n32))) -> {U32.to_nat(U32.from_nat(j)) == j : Nat}:
  Lemmas.u32_to_from_nat(j, (%e32 : MNat.lt(j, Lemmas.pow2(_)); h))

# The first k bytes of a well-shaped buffer are the input prefix the proofs use.
def pre_take(k: Nat, +s: Tree.Tree<U32>, +d: Nat, hs: BM.Shape3(d, s), +hd: MNat.lt(d, 31n), +hk: MNat.le(k, Nat.mul(Lemmas.pow2(d), 4n)), +n32: Nat, +e32: {n32 == 32n : Nat}, +hk32: MNat.le(k, Lemmas.pow2(n32))) -> {BM.take_s(k, BM.bytes_of(s)) == P.pre(s, k) : String}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      match hs:
        case Tuple{s1, Tuple{s2, s3}}:
          +bb = BM.bytes_of(s)
          +C4 = Nat.mul(Lemmas.pow2(d), 4n)
          +hjc : MNat.lt(j, C4) = MNat.lt_of_lt_of_le(j, 1n+j, C4, MNat.lt_succ_self(j), hk)
          +hjl : MNat.lt(j, String.length(bb)) = (%Equal.sym(Nat, String.length(bb), C4, BM.len_bytes(d, s, s1)) : MNat.lt(j, _); hjc)
          +eu : {U32.to_nat(U32.from_nat(j)) == j : Nat} = fits32(j, n32, e32, MNat.lt_of_lt_of_le(j, 1n+j, Lemmas.pow2(n32), MNat.lt_succ_self(j), hk32))
          +hi : MNat.lt(U32.to_nat(U32.from_nat(j)), C4) = (%Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, eu) : MNat.lt(_, C4); hjc)
          +eb : {P.byte(s, j) == BM.byte_at(bb, j) : U32} = (%eu : {P.byte(s, j) == BM.byte_at(bb, _) : U32}; BM.peek_bytes(d, s, U32.from_nat(j), Nat.is_lt(U32.to_nat(U32.from_nat(j)), BM.half_bytes(d)), {==}, BM.triple(d, s, s2), hd, hi))
          +ih = pre_take(j, s, d, BM.triple(d, s, s3), hd, MNat.le_of_lt(j, C4, hjc), n32, e32, MNat.le_trans(j, 1n+j, Lemmas.pow2(n32), MNat.le_succ(j), hk32))
          %Equal.sym(String, BM.take_s(1n+j, bb), BM.take_s(j, bb) ++ SCon{Chr{BM.byte_at(bb, j)}, SNil{}}, take_succ(j, bb, hjl)) : {_ == P.pre(s, 1n+j) : String}
          %Equal.sym(String, BM.take_s(j, bb), P.pre(s, j), ih) : {_ ++ SCon{Chr{BM.byte_at(bb, j)}, SNil{}} == P.pre(s, 1n+j) : String}
          %eb : {P.pre(s, j) ++ SCon{Chr{_}, SNil{}} == P.pre(s, 1n+j) : String}
          {==}

# A buffer whose first N bytes are the input's and whose rest is zero is the input's buffer.
def teq(+dd: Nat, +t2: Tree.Tree<U32>, +s: Tree.Tree<U32>, +len: U32, +N: Nat, +eN: {U32.to_nat(len) == N : Nat}, +hc: {LB.canonical.go(dd, Tree.reify(U32, s), len) == True{} : Bool}, +hd: MNat.lt(dd, 31n), +hk: MNat.le(N, Nat.mul(Lemmas.pow2(dd), 4n)), +n32: Nat, +e32: {n32 == 32n : Nat}, +hk32: MNat.le(N, Lemmas.pow2(n32)), sp: Bound.shape(dd, Packed.as_bits(t2)) & Bound.shape(dd, Packed.as_bits(t2)), +tx: {BM.take_s(N, BM.bytes_of(t2)) == P.pre(s, N) : String}, zx: Lane.Zero(Lane.drop_s(N, BM.bytes_of(t2)))) -> {t2 == s : Tree.Tree<U32>}:
  match sp:
    case Tuple{sa, sb}:
      +ty = pre_take(N, s, dd, BM.triple(dd, s, Rev.shape_of_canon(dd, s, len, hc)), hd, hk, n32, e32, hk32)
      zy : Lane.Zero(Lane.drop_s(N, BM.bytes_of(s))) = (%eN : Lane.Zero(Lane.drop_s(_, BM.bytes_of(s))); BM.canon_zero(dd, s, len, U32.is_lt(len, BM.half_u(dd)), {==}, BM.triple(dd, s, Rev.shape_of_canon(dd, s, len, hc)), hd, hc))
      +C = Nat.sub(Nat.mul(Lemmas.pow2(dd), 4n), N)
      +el = Equal.trans(Nat, String.length(Lane.drop_s(N, BM.bytes_of(t2))), C, String.length(Lane.drop_s(N, BM.bytes_of(s))), Rev.len_drop(dd, t2, N, sa), Equal.sym(Nat, String.length(Lane.drop_s(N, BM.bytes_of(s))), C, Rev.len_drop(dd, s, N, Rev.shape_of_canon(dd, s, len, hc))))
      BM.ext(dd, t2, s, BM.triple(dd, t2, sb), BM.triple(dd, s, Rev.shape_of_canon(dd, s, len, hc)), Rev.same_bytes(N, BM.bytes_of(t2), BM.bytes_of(s), P.pre(s, N), tx, ty, zx, zy, el))

# ---- inflate reads the blocks back

def dec_fin(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +total: Nat, +f: Nat, -A: Z.Is, -O1: Z.Out, -Q: Type, r: {A == Z.inf.go(f, Z.Is{S.brf(tt, total, S.spos(t, b, 0n)), O1, Z.MoDone{}, True{}}) : Z.Is} & Q) -> {Z.inflate.out(Z.inf.result(A)) == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>} & Q:
  match r:
    case Tuple{e, q}:
      -B1 : Z.Br = S.brf(tt, total, S.spos(t, b, 0n))
      -S1 : Z.Is = Z.Is{B1, O1, Z.MoDone{}, True{}}
      ((%Equal.sym(Z.Is, A, Z.inf.go(f, S1), e) : {Z.inflate.out(Z.inf.result(_)) == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>}
        %Equal.sym(Z.Is, Z.inf.go(f, S1), S1, go_done(f, B1, O1, True{})) : {Z.inflate.out(Z.inf.result(_)) == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>}
        {==}), q)

# The bytes the writer holds decode to every block's bytes.
def dec(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +dep: U32, inv: W.WInv<tt, dep, RT.lbits(Con{b, t}, Nil{})>, +hok: RT.LOk(Con{b, t}, SNil{}), +hst: MNat.le(RT.lfuel(Con{b, t}), B.len(RT.lbits(Con{b, t}, Nil{}))), +n35: Nat, +e35: {n35 == 35n : Nat}, +h35: MNat.lt(Nat.add(PP.rounded(B.len(RT.lbits(Con{b, t}, Nil{}))), 7n), Lemmas.pow2(n35)), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(S.sexp(t, b, SNil{})), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inflate(Bytes.Bytes{Bits.pos.bytes(PP.rounded(B.len(RT.lbits(Con{b, t}, Nil{})))), Tree.reify(U32, tt)}) == Some{Z.out.bytes(S.srun(t, b, Z.Out{Array.new(U32, 0n, 0), 0, 0}))} : Maybe<&1, Bytes.Bytes>} & O.Pre(S.srun(t, b, Z.Out{Array.new(U32, 0n, 0), 0, 0}), S.sexp(t, b, SNil{}), S.swnt(t, b, 0)) & {U32.to_nat(S.swnt(t, b, 0)) == String.length(S.sexp(t, b, SNil{})) : Nat}:
  match inv:
    case W.WInv{+hb, +hd, +hl, +he}:
      +d = U32.to_nat(dep)
      +X = RT.lbits(Con{b, t}, Nil{})
      +L = B.len(X)
      +p = PP.rounded(L)
      +len = Bits.pos.bytes(p)
      +total = Nat.mul(U32.to_nat(len), 8n)
      +eT : {total == p : Nat} = total_eq(L, n35, e35, h35)
      +hLT : MNat.le(L, total) = (%Equal.sym(Nat, total, p, eT) : MNat.le(L, _); PP.rounded_lower(L))
      +htc : MNat.le(total, TB.cap(d)) = (%Equal.sym(Nat, total, p, eT) : MNat.le(_, TB.cap(d)); %cap_rounded(d) : MNat.le(p, _); rounded_le(L, TB.cap(d), hl))
      +Z0 = B.zs(Nat.sub(TB.cap(d), L))
      +ez : {TB.tb(tt) == B.app(S.sbits(t, b, Nil{}), Z0) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, TB.tb(tt), B.pad(TB.cap(d), X), B.app(S.sbits(t, b, Nil{}), Z0), he, (%lbits_s(t, b, Nil{}) : {B.pad(TB.cap(d), X) == B.app(_, Z0) : List<&2, Bool>}; pad_split(TB.cap(d), X, hl)))
      +hLs : MNat.le(B.len(S.sbits(t, b, Nil{})), total) = (%lbits_s(t, b, Nil{}) : MNat.le(B.len(_), total); hLT)
      +vw : T.View(tt, total, 0n, S.sbits(t, b, Nil{})) = ((Z0, ez), hLs)
      +LF = RT.lfuel(Con{b, t})
      +FU = Nat.add(total, 8n)
      +hF : MNat.le(LF, FU) = MNat.le_trans(LF, L, FU, hst, MNat.le_trans(L, total, FU, hLT, MNat.le_add_right(total, 8n)))
      +f = Nat.sub(FU, LF)
      +eF : {S.sfuel(t, b, f) == Nat.add(Nat.mul(Z.bits((len - 0 : U32)), 8n), 8n) : Nat} = (
        %Equal.sym(U32, (len - 0 : U32), len, sub0(len)) : {S.sfuel(t, b, f) == Nat.add(Nat.mul(Z.bits(_), 8n), 8n) : Nat}
        %Equal.sym(Nat, S.sfuel(t, b, f), Nat.add(LF, f), lfuel_s(t, b, f)) : {_ == FU : Nat}
        MNat.add_sub_of_le(LF, FU, hF))
      -X0 : Z.Out = Z.Out{Array.new(U32, 0n, 0), 0, 0}
      -Q : Type = O.Pre(S.srun(t, b, X0), S.sexp(t, b, SNil{}), S.swnt(t, b, 0)) & {U32.to_nat(S.swnt(t, b, 0)) == String.length(S.sexp(t, b, SNil{})) : Nat}
      -S0 : Z.Is = Z.Is{R.br(tt, total, 0n, None{}), X0, Z.MoHead{}, False{}}
      %Equal.sym(Bool, U32.is_le(0, len), True{}, le0(len)) : {Z.inflate.out(Z.inf.start(_, len, Tree.reify(U32, tt), 0)) == Some{Z.out.bytes(S.srun(t, b, X0))} : Maybe<&1, Bytes.Bytes>} & Q
      %eF : {Z.inflate.out(Z.inf.result(Z.inf.go(_, S0))) == Some{Z.out.bytes(S.srun(t, b, X0))} : Maybe<&1, Bytes.Bytes>} & Q
      dec_fin(t, b, tt, total, f, Z.inf.go(S.sfuel(t, b, f), S0), S.srun(t, b, X0), Q, S.str_eq(t, b, f, d, tt, total, 0n, None{}, Nil{}, X0, SNil{}, 0, False{}, Unit{}, hb, hd, htc, vw, lok_all(t, b, SNil{}, hok), (O.pre_new(), {==}), limit, hn, n32, e32, hu))

# ---- deflate, then inflate

def PackT(-E0: Maybe<&1, Bytes.Bytes>, +o2: String, +w: U32) -> Type:
  &t2: Tree.Tree<U32> -> &dep2: U32 -> &m: U32 -> {E0 == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>} & O.PreF<t2, dep2, m, o2, w> & {U32.to_nat(w) == String.length(o2) : Nat}

# Nested pairs of affine facts are taken apart one level per def: a nested pattern makes the checker
# infer the inner pair's type, which it cannot.
def pack3(-E0: Maybe<&1, Bytes.Bytes>, -E1: Maybe<&1, Bytes.Bytes>, -O1: Z.Out, +o: String, +o2: String, +w: U32, +eo: {o == o2 : String}, eE: {E0 == E1 : Maybe<&1, Bytes.Bytes>}, e: {E1 == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>}, hp: O.Pre(O1, o, w), +ew: {U32.to_nat(w) == String.length(o) : Nat}) -> PackT(E0, o2, w):
  match hp:
    case Tuple{+t2, Tuple{+dep2, Tuple{+m, Tuple{ex, f}}}}:
      (t2, dep2, m, (%Equal.sym(Maybe<&1, Bytes.Bytes>, E0, E1, eE) : {_ == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>}; %ex : {E1 == Some{Z.out.bytes(_)} : Maybe<&1, Bytes.Bytes>}; e), (%eo : O.PreF<t2, dep2, m, _, w>; f), (%eo : {U32.to_nat(w) == String.length(_) : Nat}; ew))

def pack2(-E0: Maybe<&1, Bytes.Bytes>, -E1: Maybe<&1, Bytes.Bytes>, -O1: Z.Out, +o: String, +o2: String, +w: U32, +eo: {o == o2 : String}, eE: {E0 == E1 : Maybe<&1, Bytes.Bytes>}, e: {E1 == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>}, rest: O.Pre(O1, o, w) & {U32.to_nat(w) == String.length(o) : Nat}) -> PackT(E0, o2, w):
  match rest:
    case Tuple{hp, +ew}:
      pack3(E0, E1, O1, o, o2, w, eo, eE, e, hp, ew)

def pack(-E0: Maybe<&1, Bytes.Bytes>, -E1: Maybe<&1, Bytes.Bytes>, -O1: Z.Out, +o: String, +o2: String, +w: U32, +eo: {o == o2 : String}, eE: {E0 == E1 : Maybe<&1, Bytes.Bytes>}, r: {E1 == Some{Z.out.bytes(O1)} : Maybe<&1, Bytes.Bytes>} & O.Pre(O1, o, w) & {U32.to_nat(w) == String.length(o) : Nat}) -> PackT(E0, o2, w):
  match r:
    case Tuple{e, rest}:
      pack2(E0, E1, O1, o, o2, w, eo, eE, e, rest)

# What inflate gives back for deflate's output: some buffer holding the input's bytes.
def RtOut(+F: Nat, +s: Tree.Tree<U32>, +x: M.Hp, +n: U32) -> Type:
  &want: U32 -> &t2: Tree.Tree<U32> -> &dep2: U32 -> &m: U32 -> {Z.inflate(Bits.Writer.finish(Z.blocks.go(F, Z.Blocks{M.lzh(s, x), Bits.Writer.new(), 0, n, True{}}))) == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>} & O.PreF<t2, dep2, m, P.pre(s, U32.to_nat(n)), want> & {U32.to_nat(want) == String.length(P.pre(s, U32.to_nat(n))) : Nat}

def rt_out(+F: Nat, +s: Tree.Tree<U32>, +x: M.Hp, +n: U32, +q: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +hR: MNat.lt(Nat.add(Nat.add(LP.sh(8n, U32.to_nat(n)), RT.CC(q)), 31n), Lemmas.pow2(n35)), +hN: MNat.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), rt: RT.Rt<F, True{}, s, x, Bits.Writer.new(), Nil{}, 0, n, RT.CC(q), 0n>) -> RtOut(F, s, x, n):
  match rt:
    case RT.Rt{+bs, ws, +en, +ok, +ex, +st, +bd}:
      match bs:
        case Nil{}:
          Empty.absurd(RtOut(F, s, x, n), MNat.internal_false_ne_true(Equal.sym(Bool, RT.isnil(Nil{}), Bool.not(True{}), en)))
        case Con{+b, +t}:
          match ws:
            case Tuple{+tt, Tuple{+dep, Tuple{ew, inv}}}:
              +N = U32.to_nat(n)
              +X = RT.lbits(Con{b, t}, Nil{})
              +L = B.len(X)
              +Y = Nat.add(LP.sh(8n, N), RT.CC(q))
              -st0 : Z.Blocks = Z.Blocks{M.lzh(s, x), Bits.Writer.new(), 0, n, True{}}
              -X0 : Z.Out = Z.Out{Array.new(U32, 0n, 0), 0, 0}
              +h35 : MNat.lt(Nat.add(PP.rounded(L), 7n), Lemmas.pow2(n35)) = MNat.lt_of_le_of_lt(Nat.add(PP.rounded(L), 7n), Nat.add(Y, 31n), Lemmas.pow2(n35), MNat.le_trans(Nat.add(PP.rounded(L), 7n), Nat.add(Nat.add(L, 7n), 7n), Nat.add(Y, 31n), MNat.add_le_add_right(PP.rounded(L), Nat.add(L, 7n), 7n, PP.rounded_upper(L)), plus14(L, Y, bd)), hR)
              +esx : {S.sexp(t, b, SNil{}) == P.pre(s, N) : String} = Equal.trans(String, S.sexp(t, b, SNil{}), RT.lexp(Con{b, t}, SNil{}), P.pre(s, N), Equal.sym(String, RT.lexp(Con{b, t}, SNil{}), S.sexp(t, b, SNil{}), lexp_s(t, b, SNil{})), ex)
              +hn : MNat.lt(Nat.add(String.length(S.sexp(t, b, SNil{})), 3n), Lemmas.pow2(n32)) = (%Equal.sym(String, S.sexp(t, b, SNil{}), P.pre(s, N), esx) : MNat.lt(Nat.add(String.length(_), 3n), Lemmas.pow2(n32)); %Equal.sym(Nat, String.length(P.pre(s, N)), N, P.len_pre(s, N)) : MNat.lt(Nat.add(_, 3n), Lemmas.pow2(n32)); hN)
              -E1 : Maybe<&1, Bytes.Bytes> = Z.inflate(Bytes.Bytes{Bits.pos.bytes(PP.rounded(L)), Tree.reify(U32, tt)})
              eE : {Z.inflate(Bits.Writer.finish(Z.blocks.go(F, st0))) == E1 : Maybe<&1, Bytes.Bytes>} = (
                %Equal.sym(Bits.Writer, Z.blocks.go(F, st0), Bits.Writer.align(RT.bgw(F, st0)), RT.bgw_eq(F, Z.Blocks{M.lzh(s, x), Bits.Writer.new(), 0, n, True{}})) : {Z.inflate(Bits.Writer.finish(_)) == E1 : Maybe<&1, Bytes.Bytes>}
                %Equal.sym(Bits.Writer, RT.bgw(F, st0), Bits.Writer{Tree.reify(U32, tt), dep, L, False{}}, ew) : {Z.inflate(Bits.Writer.finish(Bits.Writer.align(_))) == E1 : Maybe<&1, Bytes.Bytes>}
                {==})
              (S.swnt(t, b, 0), pack(Z.inflate(Bits.Writer.finish(Z.blocks.go(F, st0))), E1, S.srun(t, b, X0), S.sexp(t, b, SNil{}), P.pre(s, N), S.swnt(t, b, 0), esx, eE, dec(t, b, tt, dep, inv, ok, st, n35, e35, h35, Lemmas.pow2(n32), hn, n32, e32, MNat.le_refl(Lemmas.pow2(n32)))))

def rt_from(+n: U32, +s: Tree.Tree<U32>, +x: M.Hp, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +eW: {U32.to_nat(32768) == Lemmas.pow2(q) : Nat}, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, -w: Bits.Writer, +prefix: List<&2, Bool>, h: W.WS(w, prefix), +hR: MNat.lt(Nat.add(Nat.add(B.len(prefix), Nat.add(LP.sh(8n, U32.to_nat(n)), RT.CC(q))), 31n), Lemmas.pow2(n35))) -> RT.Rt<Nat.add(Z.bits(n), 1n), True{}, s, x, w, prefix, 0, n, RT.CC(q), B.len(prefix)>:
  +N = U32.to_nat(n)
  +Wv = Lemmas.pow2(q)
  +h2 = two_le(q, eq)
  +hf : MNat.le(Nat.add(N, 1n), Nat.mul(Nat.add(N, 1n), Wv)) = le_mul_pos(Nat.add(N, 1n), Wv, MNat.lt_of_lt_of_le(0n, 2n, Wv, {==}, h2))
  RT.go_rt(Nat.add(Z.bits(n), 1n), True{}, s, x, w, prefix, 0, n, q, B.len(prefix), eq, Wv, eW, n32, e32, n35, e35, h, MNat.le_add_right(B.len(prefix), 0n), hf, MNat.zero_le(N), {==}, hR, hw_k(Wv, h2))

def rt_main(+n: U32, +s: Tree.Tree<U32>, +x: M.Hp, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +eW: {U32.to_nat(32768) == Lemmas.pow2(q) : Nat}, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +hR: MNat.lt(Nat.add(Nat.add(LP.sh(8n, U32.to_nat(n)), RT.CC(q)), 31n), Lemmas.pow2(n35)), +hN: MNat.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32))) -> RtOut(Nat.add(Z.bits(n), 1n), s, x, n):
  rt_out(Nat.add(Z.bits(n), 1n), s, x, n, q, n32, e32, n35, e35, hR, hN, rt_from(n, s, x, q, eq, eW, n32, e32, n35, e35, Bits.Writer.new(), Nil{}, W.ws_new(), hR))

def le32(+n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.le(Lemmas.pow2(n32), Lemmas.pow2(32n)):
  (%e32 : MNat.le(Lemmas.pow2(n32), Lemmas.pow2(_)); MNat.le_refl(Lemmas.pow2(n32)))

def depth32(+len: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32))) -> MNat.lt(LB.depth(LB.words(len)), 31n):
  Rev.depth_of(len, Lemmas.pow2(n32), hN, le32(n32, e32))

def cap32(+len: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32))) -> MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(LB.depth(LB.words(len))), 4n)):
  Rev.cap_of(len, Lemmas.pow2(n32), hN, le32(n32, e32))

def fin3(-E: Maybe<&1, Bytes.Bytes>, +s: Tree.Tree<U32>, +len: U32, +valid: {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32)), +want: U32, +t2: Tree.Tree<U32>, +dep2: U32, +m: U32, e: {E == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>}, f: O.PreF<t2, dep2, m, P.pre(s, U32.to_nat(len)), want>, +ew: {U32.to_nat(want) == String.length(P.pre(s, U32.to_nat(len))) : Nat}) -> {E == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}:
  match f:
    case O.PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      +N = U32.to_nat(len)
      +o = P.pre(s, N)
      +eo : {String.length(o) == N : Nat} = P.len_pre(s, N)
      +em : {U32.to_nat(m) == N : Nat} = Equal.trans(Nat, U32.to_nat(m), String.length(o), N, en, eo)
      +emL : {m == len : U32} = Lemmas.u32_to_nat_inj(m, len, em)
      +ewL : {want == len : U32} = Lemmas.u32_to_nat_inj(want, len, Equal.trans(Nat, U32.to_nat(want), String.length(o), N, ew, eo))
      +dd = LB.depth(LB.words(len))
      +L32 = Lemmas.pow2(n32)
      +hc : {LB.canonical.go(dd, Tree.reify(U32, s), len) == True{} : Bool} = BM.and_right(U32.is_le(len, 4294967292), LB.canonical.go(dd, Tree.reify(U32, s), len), valid)
      +hd31 : MNat.lt(dd, 31n) = depth32(len, n32, e32, hN)
      +hk : MNat.le(N, Nat.mul(Lemmas.pow2(dd), 4n)) = cap32(len, n32, e32, hN)
      +hk32 : MNat.le(N, L32) = MNat.le_of_lt(N, L32, MNat.lt_of_le_of_lt(N, Nat.add(N, 3n), L32, MNat.le_add_right(N, 3n), hN))
      +eDep : {U32.to_nat(dep2) == dd : Nat} = Equal.trans(Nat, U32.to_nat(dep2), O.D(want), dd, ed, (%Equal.sym(U32, want, len, ewL) : {O.D(_) == dd : Nat}; Equal.sym(Nat, dd, O.D(len), O.eD(len))))
      sh2 : Bound.shape(dd, Packed.as_bits(t2)) = (%eDep : Bound.shape(_, Packed.as_bits(t2)); sh)
      +tx : {BM.take_s(N, BM.bytes_of(t2)) == o : String} = (%em : {BM.take_s(_, BM.bytes_of(t2)) == o : String}; lo)
      zx : Lane.Zero(Lane.drop_s(N, BM.bytes_of(t2))) = (%em : Lane.Zero(Lane.drop_s(_, BM.bytes_of(t2))); z)
      +et = teq(dd, t2, s, len, N, {==}, hc, hd31, hk, n32, e32, hk32, Bound.shape_copy(dd, Packed.as_bits(t2), sh2), tx, zx)
      %emL : {E == Some{Bytes.Bytes{_, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}
      %et : {E == Some{Bytes.Bytes{m, Tree.reify(U32, _)}} : Maybe<&1, Bytes.Bytes>}
      e

def fin2b(-E: Maybe<&1, Bytes.Bytes>, +s: Tree.Tree<U32>, +len: U32, +valid: {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32)), +want: U32, +t2: Tree.Tree<U32>, +dep2: U32, +m: U32, e: {E == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>}, rest: O.PreF<t2, dep2, m, P.pre(s, U32.to_nat(len)), want> & {U32.to_nat(want) == String.length(P.pre(s, U32.to_nat(len))) : Nat}) -> {E == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}:
  match rest:
    case Tuple{f, +ew}:
      fin3(E, s, len, valid, n32, e32, hN, want, t2, dep2, m, e, f, ew)

def fin2(-E: Maybe<&1, Bytes.Bytes>, +s: Tree.Tree<U32>, +len: U32, +valid: {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32)), +want: U32, +t2: Tree.Tree<U32>, +dep2: U32, +m: U32, rest: {E == Some{Bytes.Bytes{m, Tree.reify(U32, t2)}} : Maybe<&1, Bytes.Bytes>} & O.PreF<t2, dep2, m, P.pre(s, U32.to_nat(len)), want> & {U32.to_nat(want) == String.length(P.pre(s, U32.to_nat(len))) : Nat}) -> {E == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}:
  match rest:
    case Tuple{e, r2}:
      fin2b(E, s, len, valid, n32, e32, hN, want, t2, dep2, m, e, r2)

def fin_eq(+F: Nat, +s: Tree.Tree<U32>, +x: M.Hp, +len: U32, +valid: {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32)), r: RtOut(F, s, x, len)) -> {Z.inflate(Bits.Writer.finish(Z.blocks.go(F, Z.Blocks{M.lzh(s, x), Bits.Writer.new(), 0, len, True{}}))) == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}:
  match r:
    case Tuple{+want, Tuple{+t2, Tuple{+dep2, Tuple{+m, rest}}}}:
      fin2(Z.inflate(Bits.Writer.finish(Z.blocks.go(F, Z.Blocks{M.lzh(s, x), Bits.Writer.new(), 0, len, True{}}))), s, len, valid, n32, e32, hN, want, t2, dep2, m, rest)

def deflate_rt(+len: U32, +s: Tree.Tree<U32>, +h0: Tree.Tree<U32>, +valid: {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool}, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +eW: {U32.to_nat(32768) == Lemmas.pow2(q) : Nat}, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +hN: MNat.lt(Nat.add(U32.to_nat(len), 3n), Lemmas.pow2(n32)), +hR: MNat.lt(Nat.add(Nat.add(LP.sh(8n, U32.to_nat(len)), RT.CC(q)), 31n), Lemmas.pow2(n35))) -> {Z.inflate(Bits.Writer.finish(Z.blocks.go(Nat.add(Z.bits(len), 1n), Z.Blocks{M.lzh(s, M.Hp{h0, h0}), Bits.Writer.new(), 0, len, True{}}))) == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}:
  fin_eq(Nat.add(Z.bits(len), 1n), s, M.Hp{h0, h0}, len, valid, n32, e32, hN, rt_main(len, s, M.Hp{h0, h0}, q, eq, eW, n32, e32, n35, e35, hR, hN))

# inflate(deflate(b)) == Some{b} for every canonical buffer under 2^26 bytes.
def law_of(+len: U32, -buf: Array<U32>, +valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}, +bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n)), sa: Tree.Snapshot(U32, buf), sh: Tree.Snapshot(U32, Array.new(U32, 15n, 0))) -> {Z.inflate(Z.deflate(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}:
  match sa sh:
    case Tuple{+s, Tuple{+es, u}} Tuple{+h0, Tuple{+eh, u2}}:
      +N = U32.to_nat(len)
      +valid2 : {LB.canonical(LB.Bytes{len, Tree.reify(U32, s)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, s), buf, es) : {LB.canonical(LB.Bytes{len, _}) == True{} : Bool}; valid)
      %es : {Z.inflate(Z.deflate(Bytes.Bytes{len, _})) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      %eh : {Z.inflate(Bits.Writer.finish(Z.blocks.go(Nat.add(Z.bits(len), 1n), Z.Blocks{Z.Lz{Tree.reify(U32, s), _, _}, Bits.Writer.new(), 0, len, True{}}))) == Some{Bytes.Bytes{len, Tree.reify(U32, s)}} : Maybe<&1, Bytes.Bytes>}
      deflate_rt(len, s, h0, valid2, 15n, {==}, X.p15(Unit{}), 32n, {==}, 35n, {==}, b32(N, 26n, {==}, 32n, {==}, bound), b35(N, 26n, {==}, 15n, {==}, 35n, {==}, bound))
