# The tokenizer's matches on the input string: a match the finder reports copies bytes the input repeats.
import Base
import ./zlib.bend as Z
import ./encode.bend as Encode
import ./out-proof.bend as O
import ./copy-proof.bend as C
import ./loop-proof.bend as L
import ./lz-proof.bend as M
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as BM
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- arithmetic

def u32eq(+x: U32, +y: U32, +e: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  +e2 : {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} = (%Lemmas.u32_is_eq_nat(x, y) : {_ == True{} : Bool}; e)
  Lemmas.u32_to_nat_inj(x, y, MNat.eq_of_is_eq(U32.to_nat(x), U32.to_nat(y), e2))

# U32 addition below a bound N <= 2^32 adds the naturals.
def add32(+a: U32, +b: U32, +N: Nat, +h: MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), N), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(N, Lemmas.pow2(n32))) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +s = Nat.add(U32.to_nat(a), U32.to_nat(b))
  Lemmas.u32_add_nat(a, b, (%e32 : MNat.lt(s, Lemmas.pow2(_)); MNat.lt_of_lt_of_le(s, N, Lemmas.pow2(n32), h, hu)))

def sub_lt_self(+n: Nat, +m: Nat, +h0: MNat.lt(0n, m), +hm: MNat.le(m, n)) -> MNat.lt(Nat.sub(n, m), n):
  match n m:
    case 0n 0n:
      Empty.absurd(MNat.lt(Nat.sub(0n, 0n), 0n), MNat.lt_zero(0n)(h0))
    case 0n 1n+q:
      Empty.absurd(MNat.lt(Nat.sub(0n, 1n+q), 0n), MNat.lt_zero(1n+q)(hm))
    case 1n+p 0n:
      Empty.absurd(MNat.lt(Nat.sub(1n+p, 0n), 1n+p), MNat.lt_zero(0n)(h0))
    case 1n+p 1n+q:
      MNat.sub_lt(p, q)

# ---- the input as a byte string

def byte(+s: Tree.Tree<U32>, +j: Nat) -> U32:
  M.pk(s, U32.from_nat(j))

# The first k bytes of the input.
def pre(+s: Tree.Tree<U32>, k: Nat) -> String:
  match k:
    case 0n:
      SNil{}
    case 1n+ +j:
      O.snoc(pre(s, j), byte(s, j))

def len_pre(+s: Tree.Tree<U32>, k: Nat) -> {String.length(pre(s, k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      %Equal.sym(Nat, String.length(O.snoc(pre(s, j), byte(s, j))), 1n+String.length(pre(s, j)), O.len_snoc(pre(s, j), byte(s, j))) : {_ == 1n+j : Nat}
      %Equal.sym(Nat, String.length(pre(s, j)), j, len_pre(s, j)) : {1n+_ == 1n+j : Nat}
      {==}

def byte_last(+s: Tree.Tree<U32>, +m: Nat, +j: Nat, +ec: {Nat.is_lt(j, m) == False{} : Bool}, +h: MNat.lt(j, 1n+m)) -> {BM.byte_at(pre(s, 1n+m), j) == byte(s, j) : U32}:
  +A = pre(s, m)
  +Bc : String = SCon{Chr{byte(s, m)}, SNil{}}
  +ejm : {j == m : Nat} = MNat.le_antisymm(j, m, MNat.le_of_lt_succ(j, m, h), MNat.le_of_not_lt(j, m, ec))
  +hl : MNat.le(String.length(A), j) = (%Equal.sym(Nat, String.length(A), m, len_pre(s, m)) : MNat.le(_, j); MNat.le_of_not_lt(j, m, ec))
  %Equal.sym(U32, BM.byte_at(A ++ Bc, j), BM.byte_at(Bc, Nat.sub(j, String.length(A))), BM.byte_at_right(A, Bc, j, hl)) : {_ == byte(s, j) : U32}
  %Equal.sym(Nat, String.length(A), m, len_pre(s, m)) : {BM.byte_at(Bc, Nat.sub(j, _)) == byte(s, j) : U32}
  %Equal.sym(Nat, j, m, ejm) : {BM.byte_at(Bc, Nat.sub(_, m)) == byte(s, _) : U32}
  %Equal.sym(Nat, Nat.sub(m, m), 0n, MNat.sub_self(m)) : {BM.byte_at(Bc, _) == byte(s, m) : U32}
  {==}

def byte_pre.go(m: Nat, c: Bool, +s: Tree.Tree<U32>, +j: Nat, +ec: {Nat.is_lt(j, m) == c : Bool}, +h: MNat.lt(j, 1n+m)) -> {BM.byte_at(pre(s, 1n+m), j) == byte(s, j) : U32}:
  match m c:
    case 0n True{}:
      Empty.absurd({BM.byte_at(pre(s, 1n), j) == byte(s, j) : U32}, MNat.lt_zero(j)(ec))
    case 1n+ +q True{}:
      +A = pre(s, 1n+q)
      +Bc : String = SCon{Chr{byte(s, 1n+q)}, SNil{}}
      +hl : MNat.lt(j, String.length(A)) = (%Equal.sym(Nat, String.length(A), 1n+q, len_pre(s, 1n+q)) : MNat.lt(j, _); ec)
      %Equal.sym(U32, BM.byte_at(A ++ Bc, j), BM.byte_at(A, j), BM.byte_at_left(A, Bc, j, hl)) : {_ == byte(s, j) : U32}
      byte_pre.go(q, Nat.is_lt(j, q), s, j, {==}, ec)
    case 0n False{}:
      byte_last(s, 0n, j, ec, h)
    case 1n+ +q False{}:
      byte_last(s, 1n+q, j, ec, h)

def byte_pre(k: Nat, +s: Tree.Tree<U32>, +j: Nat, +h: MNat.lt(j, k)) -> {BM.byte_at(pre(s, k), j) == byte(s, j) : U32}:
  match k:
    case 0n:
      Empty.absurd({BM.byte_at(pre(s, 0n), j) == byte(s, j) : U32}, MNat.lt_zero(j)(h))
    case 1n+ +m:
      byte_pre.go(m, Nat.is_lt(j, m), s, j, {==}, h)

# The byte loop past a prefix copies one more byte when the input repeats it D back.
def cpy_ext(+s: Tree.Tree<U32>, +A: Nat, +K: Nat, +D: Nat, +hd0: MNat.lt(0n, D), +hdA: MNat.le(D, A), +e: {O.cpy(K, D, pre(s, A)) == pre(s, Nat.add(A, K)) : String}, +eb: {byte(s, Nat.sub(Nat.add(A, K), D)) == byte(s, Nat.add(A, K)) : U32}) -> {O.cpy(1n+K, D, pre(s, A)) == pre(s, 1n+Nat.add(A, K)) : String}:
  +AK = Nat.add(A, K)
  +P = pre(s, AK)
  +RHS = pre(s, 1n+AK)
  +hDK : MNat.le(D, AK) = MNat.le_trans(D, A, AK, hdA, MNat.le_add_right(A, K))
  +hlt : MNat.lt(Nat.sub(AK, D), AK) = sub_lt_self(AK, D, hd0, hDK)
  %MNat.add_comm(K, 1n) : {O.cpy(_, D, pre(s, A)) == RHS : String}
  %Equal.sym(String, O.cpy(Nat.add(K, 1n), D, pre(s, A)), O.cpy(1n, D, O.cpy(K, D, pre(s, A))), C.cpy_add(K, 1n, D, pre(s, A))) : {_ == RHS : String}
  %Equal.sym(String, O.cpy(K, D, pre(s, A)), P, e) : {O.cpy(1n, D, _) == RHS : String}
  %Equal.sym(Nat, String.length(P), AK, len_pre(s, AK)) : {O.snoc(P, BM.byte_at(P, Nat.sub(_, D))) == RHS : String}
  %Equal.sym(U32, BM.byte_at(P, Nat.sub(AK, D)), byte(s, Nat.sub(AK, D)), byte_pre(AK, s, Nat.sub(AK, D), hlt)) : {O.snoc(P, _) == RHS : String}
  %Equal.sym(U32, byte(s, Nat.sub(AK, D)), byte(s, AK), eb) : {O.snoc(P, _) == RHS : String}
  {==}

# A + K - D == B + K when B + D == A.
def sub_shift(+B: Nat, +D: Nat, +K: Nat, +A: Nat, +eb: {Nat.add(B, D) == A : Nat}) -> {Nat.sub(Nat.add(A, K), D) == Nat.add(B, K) : Nat}:
  %eb : {Nat.sub(Nat.add(_, K), D) == Nat.add(B, K) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(B, D), K), Nat.add(B, Nat.add(D, K)), MNat.add_assoc(B, D, K)) : {Nat.sub(_, D) == Nat.add(B, K) : Nat}
  %MNat.add_comm(K, D) : {Nat.sub(Nat.add(B, _), D) == Nat.add(B, K) : Nat}
  %MNat.add_assoc(B, K, D) : {Nat.sub(_, D) == Nat.add(B, K) : Nat}
  MNat.add_sub_cancel(Nat.add(B, K), D)

# ---- match length

# What ml.go knows after K compared bytes at a and D before it: while the last pair matched, all K
# bytes repeat; after a miss, the first K - 1 do.
def MlI(eq: Bool, +s: Tree.Tree<U32>, +A: Nat, +D: Nat, +K: Nat) -> Data:
  match eq:
    case True{}:
      {O.cpy(K, D, pre(s, A)) == pre(s, Nat.add(A, K)) : String}
    case False{}:
      L.And(MNat.lt(0n, K), {O.cpy(Nat.sub(K, 1n), D, pre(s, A)) == pre(s, Nat.add(A, Nat.sub(K, 1n))) : String})

def from_to(+x: U32) -> {x == U32.from_nat(U32.to_nat(x)) : U32}:
  Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Lemmas.u32_from_to_nat(x))

def mli_next(c: Bool, +s: Tree.Tree<U32>, +a: U32, +b: U32, +k: U32, +D: Nat, +ec: {U32.is_eq(M.pk(s, (a + k : U32)), M.pk(s, (b + k : U32))) == c : Bool}, +e0: {O.cpy(U32.to_nat(k), D, pre(s, U32.to_nat(a))) == pre(s, Nat.add(U32.to_nat(a), U32.to_nat(k))) : String}, +eb: {Nat.add(U32.to_nat(b), D) == U32.to_nat(a) : Nat}, +hd0: MNat.lt(0n, D), +hdA: MNat.le(D, U32.to_nat(a)), +eak: {U32.to_nat((a + k : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(k)) : Nat}, +ebk: {U32.to_nat((b + k : U32)) == Nat.add(U32.to_nat(b), U32.to_nat(k)) : Nat}) -> MlI(c, s, U32.to_nat(a), D, 1n+U32.to_nat(k)):
  match c:
    case True{}:
      +A = U32.to_nat(a)
      +B = U32.to_nat(b)
      +K = U32.to_nat(k)
      +ak = (a + k : U32)
      +bk = (b + k : U32)
      +epk : {M.pk(s, ak) == M.pk(s, bk) : U32} = u32eq(M.pk(s, ak), M.pk(s, bk), ec)
      +eb2 : {byte(s, Nat.sub(Nat.add(A, K), D)) == byte(s, Nat.add(A, K)) : U32} = (
        %Equal.sym(Nat, Nat.sub(Nat.add(A, K), D), Nat.add(B, K), sub_shift(B, D, K, A, eb)) : {byte(s, _) == byte(s, Nat.add(A, K)) : U32}
        %ebk : {byte(s, _) == byte(s, Nat.add(A, K)) : U32}
        %eak : {byte(s, U32.to_nat(bk)) == byte(s, _) : U32}
        %from_to(bk) : {M.pk(s, _) == M.pk(s, U32.from_nat(U32.to_nat(ak))) : U32}
        %from_to(ak) : {M.pk(s, bk) == M.pk(s, _) : U32}
        Equal.sym(U32, M.pk(s, ak), M.pk(s, bk), epk))
      %Equal.sym(Nat, Nat.add(A, 1n+K), 1n+Nat.add(A, K), MNat.add_succ(A, K)) : {O.cpy(1n+K, D, pre(s, A)) == pre(s, _) : String}
      cpy_ext(s, A, K, D, hd0, hdA, e0, eb2)
    case False{}:
      +K = U32.to_nat(k)
      +A = U32.to_nat(a)
      ({==}, (%Equal.sym(Nat, Nat.sub(K, 0n), K, MNat.sub_zero(K)) : {O.cpy(_, D, pre(s, A)) == pre(s, Nat.add(A, _)) : String}; e0))

# ml.go's answer after a miss: the bytes before the miss.
def ml_last(+s: Tree.Tree<U32>, +a: U32, +k: U32, +D: Nat, +Mx: Nat, +hK: MNat.le(U32.to_nat(k), Mx), +mi: L.And(MNat.lt(0n, U32.to_nat(k)), {O.cpy(Nat.sub(U32.to_nat(k), 1n), D, pre(s, U32.to_nat(a))) == pre(s, Nat.add(U32.to_nat(a), Nat.sub(U32.to_nat(k), 1n))) : String})) -> L.And(MNat.le(U32.to_nat((k - 1 : U32)), Mx), {O.cpy(U32.to_nat((k - 1 : U32)), D, pre(s, U32.to_nat(a))) == pre(s, Nat.add(U32.to_nat(a), U32.to_nat((k - 1 : U32)))) : String}):
  match mi:
    case Tuple{+hpos, +ecp}:
      +K = U32.to_nat(k)
      +A = U32.to_nat(a)
      +e1 : {U32.to_nat((k - 1 : U32)) == Nat.sub(K, 1n) : Nat} = Lemmas.u32_sub_nat(k, 1, MNat.succ_le_of_lt(0n, K, hpos))
      %Equal.sym(Nat, U32.to_nat((k - 1 : U32)), Nat.sub(K, 1n), e1) : L.And(MNat.le(_, Mx), {O.cpy(_, D, pre(s, A)) == pre(s, Nat.add(A, _)) : String})
      (MNat.le_trans(Nat.sub(K, 1n), K, Mx, MNat.sub_le(K, 1n), hK), ecp)

# ml.go from a and b = a - D, with K bytes compared and fuel more allowed, answers a length
# within the budget Mx whose bytes repeat D back.
def ml_ok(fuel: Nat, +s: Tree.Tree<U32>, +a: U32, +b: U32, +k: U32, eq: Bool, +D: Nat, +Mx: Nat, +N: Nat, +eb: {Nat.add(U32.to_nat(b), D) == U32.to_nat(a) : Nat}, +hd0: MNat.lt(0n, D), +hdA: MNat.le(D, U32.to_nat(a)), +hkf: MNat.le(Nat.add(U32.to_nat(k), fuel), Mx), +hM: MNat.lt(Nat.add(U32.to_nat(a), Mx), N), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(N, Lemmas.pow2(n32)), +mi: MlI(eq, s, U32.to_nat(a), D, U32.to_nat(k))) -> L.And(MNat.le(U32.to_nat(M.mml(fuel, s, a, b, k, eq)), Mx), {O.cpy(U32.to_nat(M.mml(fuel, s, a, b, k, eq)), D, pre(s, U32.to_nat(a))) == pre(s, Nat.add(U32.to_nat(a), U32.to_nat(M.mml(fuel, s, a, b, k, eq)))) : String}):
  match fuel eq:
    case 0n True{}:
      +K = U32.to_nat(k)
      +hK : MNat.le(K, Mx) = (%MNat.add_zero(K) : MNat.le(_, Mx); hkf)
      (hK, mi)
    case 0n False{}:
      +K = U32.to_nat(k)
      +hK : MNat.le(K, Mx) = (%MNat.add_zero(K) : MNat.le(_, Mx); hkf)
      ml_last(s, a, k, D, Mx, hK, mi)
    case 1n+ +f True{}:
      +K = U32.to_nat(k)
      +A = U32.to_nat(a)
      +B = U32.to_nat(b)
      +hKM : MNat.lt(K, Mx) = MNat.lt_of_lt_of_le(K, Nat.add(K, 1n+f), Mx, MNat.lt_add_of_pos_right(K, f), hkf)
      +hAK : MNat.lt(Nat.add(A, K), N) = MNat.lt_trans(Nat.add(A, K), Nat.add(A, Mx), N, MNat.add_lt_add_left(K, Mx, A, hKM), hM)
      +hBA : MNat.le(B, A) = (%eb : MNat.le(B, _); MNat.le_add_right(B, D))
      +hBK : MNat.lt(Nat.add(B, K), N) = MNat.lt_of_le_of_lt(Nat.add(B, K), Nat.add(A, K), N, MNat.add_le_add_right(B, A, K, hBA), hAK)
      +hK1 : MNat.lt(Nat.add(K, U32.to_nat(1)), N) = (%Equal.sym(Nat, Nat.add(K, 1n), Nat.add(1n, K), MNat.add_comm(K, 1n)) : MNat.lt(_, N); MNat.lt_of_le_of_lt(1n+K, Mx, N, MNat.succ_le_of_lt(K, Mx, hKM), MNat.lt_of_le_of_lt(Mx, Nat.add(A, Mx), N, MNat.le_add_left(Mx, A), hM)))
      +eak = add32(a, k, N, hAK, n32, e32, hu)
      +ebk = add32(b, k, N, hBK, n32, e32, hu)
      +k1 = (k + 1 : U32)
      +ek1 : {U32.to_nat(k1) == 1n+K : Nat} = Equal.trans(Nat, U32.to_nat(k1), Nat.add(K, 1n), 1n+K, add32(k, 1, N, hK1, n32, e32, hu), MNat.add_comm(K, 1n))
      +c = U32.is_eq(M.pk(s, (a + k : U32)), M.pk(s, (b + k : U32)))
      +mi1 : MlI(c, s, A, D, U32.to_nat(k1)) = (%Equal.sym(Nat, U32.to_nat(k1), 1n+K, ek1) : MlI(c, s, A, D, _); mli_next(c, s, a, b, k, D, {==}, mi, eb, hd0, hdA, eak, ebk))
      +hkf1 : MNat.le(Nat.add(U32.to_nat(k1), f), Mx) = (
        %Equal.sym(Nat, U32.to_nat(k1), 1n+K, ek1) : MNat.le(Nat.add(_, f), Mx)
        %MNat.add_succ(K, f) : MNat.le(_, Mx)
        hkf)
      ml_ok(f, s, a, b, k1, c, D, Mx, N, eb, hd0, hdA, hkf1, hM, n32, e32, hu, mi1)
    case 1n+ +f False{}:
      +K = U32.to_nat(k)
      +hKM : MNat.le(K, Mx) = MNat.le_trans(K, Nat.add(K, 1n+f), Mx, MNat.le_add_right(K, 1n+f), hkf)
      ml_last(s, a, k, D, Mx, hKM, mi)

# ---- the chain walk

def ult(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> MNat.lt(U32.to_nat(a), U32.to_nat(b)):
  (%Lemmas.u32_is_lt_nat(a, b) : {_ == True{} : Bool}; e)

def ule(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> MNat.le(U32.to_nat(a), U32.to_nat(b)):
  (%Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}; e)

def nat_nz(x: Nat, +y: Nat, +h: MNat.lt(y, x)) -> {Nat.is_eq(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, MNat.lt_zero(y)(h))
    case 1n+p:
      {==}

def nz_of_gt(+a: U32, +b: U32, +h: MNat.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_eq(b, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, 0), Nat.is_eq(U32.to_nat(b), U32.to_nat(0)), Lemmas.u32_is_eq_nat(b, 0)) : {_ == False{} : Bool}
  nat_nz(U32.to_nat(b), U32.to_nat(a), h)

# I - (C - 1) == 1 + (I - C) for 1 <= C <= I.
def d_eq(C: Nat, +I: Nat, +hCI: MNat.le(C, I), +h1: MNat.lt(0n, C)) -> {Nat.sub(I, Nat.sub(C, 1n)) == 1n+Nat.sub(I, C) : Nat}:
  match C:
    case 0n:
      Empty.absurd({Nat.sub(I, Nat.sub(0n, 1n)) == 1n+Nat.sub(I, 0n) : Nat}, MNat.lt_zero(0n)(h1))
    case 1n+ +c:
      +X = Nat.sub(I, 1n+c)
      %Equal.sym(Nat, Nat.sub(c, 0n), c, MNat.sub_zero(c)) : {Nat.sub(I, _) == 1n+X : Nat}
      %MNat.sub_add_cancel(I, 1n+c, hCI) : {Nat.sub(_, c) == 1n+X : Nat}
      %Equal.sym(Nat, Nat.add(X, 1n+c), 1n+Nat.add(X, c), MNat.add_succ(X, c)) : {Nat.sub(_, c) == 1n+X : Nat}
      MNat.add_sub_cancel(1n+X, c)

# A match the finder may report at i: at most 258 bytes, inside the block that ends at N, 1 to
# 32768 bytes back and no further back than the input's start, and its bytes repeat the input.
def MatchAt(+s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32) -> Data:
  +I = U32.to_nat(i)
  +K = U32.to_nat(len)
  +D = U32.to_nat(d)
  L.And(MNat.le(K, U32.to_nat(258)), L.And(MNat.le(Nat.add(I, K), U32.to_nat(N)), L.And(MNat.lt(0n, D), L.And({U32.is_le(d, 32768) == True{} : Bool}, L.And(MNat.le(D, I), {O.cpy(K, D, pre(s, I)) == pre(s, Nat.add(I, K)) : String})))))

# The longest match so far: none (length 0) or one the finder may report.
def Best(z: Bool, +s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32) -> Data:
  match z:
    case True{}:
      Unit
    case False{}:
      MatchAt(s, i, len, d, N)

# One compared candidate: the longer of it and the best so far.
def best_next(more: Bool, +s: Tree.Tree<U32>, +i: U32, +blen: U32, +bdist: U32, +len: U32, +dd: U32, +N: U32, +Mx: Nat, +em: {U32.is_lt(blen, len) == more : Bool}, +hb: Best(U32.is_eq(blen, 0), s, i, blen, bdist, N), +hd0: MNat.lt(0n, U32.to_nat(dd)), +hd32: {U32.is_le(dd, 32768) == True{} : Bool}, +hdI: MNat.le(U32.to_nat(dd), U32.to_nat(i)), +r: L.And(MNat.le(U32.to_nat(len), Mx), {O.cpy(U32.to_nat(len), U32.to_nat(dd), pre(s, U32.to_nat(i))) == pre(s, Nat.add(U32.to_nat(i), U32.to_nat(len))) : String}), +hm: MNat.le(Mx, U32.to_nat(258)), +hfit: MNat.le(Nat.add(U32.to_nat(i), Mx), U32.to_nat(N))) -> Best(U32.is_eq(Bool.pick(U32, more, len, blen), 0), s, i, Bool.pick(U32, more, len, blen), Bool.pick(U32, more, dd, bdist), N):
  match more:
    case True{}:
      match r:
        case Tuple{+hlm, +ecp}:
          +I = U32.to_nat(i)
          +K = U32.to_nat(len)
          +ez : {U32.is_eq(len, 0) == False{} : Bool} = nz_of_gt(blen, len, ult(blen, len, em))
          %Equal.sym(Bool, U32.is_eq(len, 0), False{}, ez) : Best(_, s, i, len, dd, N)
          (MNat.le_trans(K, Mx, U32.to_nat(258), hlm, hm), (MNat.le_trans(Nat.add(I, K), Nat.add(I, Mx), U32.to_nat(N), MNat.add_le_add_left(K, Mx, I, hlm), hfit), (hd0, (hd32, (hdI, ecp)))))
    case False{}:
      hb

def ChRun(+s: Tree.Tree<U32>, +i0: U32, +N: U32, st: M.ChM) -> Data:
  match st:
    case M.ChM{x, +i, +c, +max, +blen, +bdist, +go}:
      L.And({i == i0 : U32}, L.And(MNat.le(U32.to_nat(max), U32.to_nat(258)), L.And(MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(max)), U32.to_nat(N)), L.And({go == Z.ch.ok(i, c, max, blen) : Bool}, Best(U32.is_eq(blen, 0), s, i, blen, bdist, N)))))

def nat32(+N: U32, +n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.lt(U32.to_nat(N), Lemmas.pow2(n32)):
  (%Equal.sym(Nat, n32, 32n, e32) : MNat.lt(U32.to_nat(N), Lemmas.pow2(_)); Lemmas.u32_to_nat_lt(N))

def probe_le(eq: Bool, +max: Nat) -> MNat.le(Bool.pick(Nat, eq, max, 0n), max):
  match eq:
    case False{}:
      MNat.zero_le(max)
    case True{}:
      MNat.le_refl(max)

# The chain walk keeps a match the finder may report, or none.

def ch_run(fuel: Nat, +s: Tree.Tree<U32>, x: M.Hp, +i: U32, +c: U32, +max: U32, +blen: U32, +bdist: U32, go: Bool, +N: U32, +W: U32, +eW: {W == 32768 : U32}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hm: MNat.le(U32.to_nat(max), U32.to_nat(258)), +hfit: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(max)), U32.to_nat(N)), +ego: {go == Z.ch.ok(i, c, max, blen) : Bool}, +hb: Best(U32.is_eq(blen, 0), s, i, blen, bdist, N)) -> ChRun(s, i, N, M.mch(fuel, s, M.ChM{x, i, c, max, blen, bdist, go})):
  match fuel:
    case 0n:
      ({==}, (hm, (hfit, (ego, hb))))
    case 1n+f:
      match x:
        case M.Hp{+h, +p}:
          match go:
            case True{}:
              +lt0c = U32.is_lt(0, c)
              +lec = U32.is_le(c, i)
              +ltd = U32.is_lt((i - c : U32), 32768)
              +ltb = U32.is_lt(blen, max)
              +a2 = Bool.and(lt0c, lec)
              +a1 = Bool.and(a2, ltd)
              +eok : {Bool.and(a1, ltb) == True{} : Bool} = Equal.sym(Bool, True{}, Z.ch.ok(i, c, max, blen), ego)
              +ea1 = BM.and_left(a1, ltb, eok)
              +ea2 = BM.and_left(a2, ltd, ea1)
              +C = U32.to_nat(c)
              +I = U32.to_nat(i)
              +hC0 : MNat.lt(0n, C) = ult(0, c, BM.and_left(lt0c, lec, ea2))
              +hCI : MNat.le(C, I) = ule(c, i, BM.and_right(lt0c, lec, ea2))
              +hd32c : MNat.lt(U32.to_nat((i - c : U32)), U32.to_nat(W)) = ult((i - c : U32), W, (%Equal.sym(U32, W, 32768, eW) : {U32.is_lt((i - c : U32), _) == True{} : Bool}; BM.and_right(a2, ltd, ea1)))
              +q = (c - 1 : U32)
              +Q = U32.to_nat(q)
              +eq1 : {Q == Nat.sub(C, 1n) : Nat} = Lemmas.u32_sub_nat(c, 1, MNat.succ_le_of_lt(0n, C, hC0))
              +h1C : MNat.le(1n, C) = MNat.succ_le_of_lt(0n, C, hC0)
              +hQI : MNat.le(Q, I) = (%Equal.sym(Nat, Q, Nat.sub(C, 1n), eq1) : MNat.le(_, I); MNat.le_trans(Nat.sub(C, 1n), C, I, MNat.sub_le(C, 1n), hCI))
              +hQlt : MNat.lt(Q, I) = (%Equal.sym(Nat, Q, Nat.sub(C, 1n), eq1) : MNat.lt(_, I); MNat.lt_of_lt_of_le(Nat.sub(C, 1n), C, I, sub_lt_self(C, 1n, {==}, h1C), hCI))
              +dd = (i - q : U32)
              +D = Nat.sub(I, Q)
              +ed : {U32.to_nat(dd) == D : Nat} = Lemmas.u32_sub_nat(i, q, hQI)
              +eb : {Nat.add(Q, D) == I : Nat} = MNat.add_sub_of_le(Q, I, hQI)
              +hd0 : MNat.lt(0n, D) = MNat.sub_pos_of_lt(Q, I, hQlt)
              +hdA : MNat.le(D, I) = MNat.sub_le(I, Q)
              +Mx = U32.to_nat(max)
              +P = Lemmas.pow2(n32)
              +hM : MNat.lt(Nat.add(I, Mx), P) = MNat.lt_of_le_of_lt(Nat.add(I, Mx), U32.to_nat(N), P, hfit, nat32(N, n32, e32))
              +mi : MlI(True{}, s, I, D, U32.to_nat(0)) = (%Equal.sym(Nat, Nat.add(I, 0n), I, MNat.add_zero(I)) : {pre(s, I) == pre(s, _) : String}; {==})
              +k = M.probe(s, i, q, max, blen)
              +hk = probe_le(U32.is_eq(M.pk(s, (i + blen : U32)), M.pk(s, (q + blen : U32))), Mx)
              +r = ml_ok(k, s, i, q, 0, True{}, D, Mx, P, eb, hd0, hdA, hk, hM, n32, e32, MNat.le_refl(P), mi)
              +len = M.mml(k, s, i, q, 0, True{})
              +r2 : L.And(MNat.le(U32.to_nat(len), Mx), {O.cpy(U32.to_nat(len), U32.to_nat(dd), pre(s, I)) == pre(s, Nat.add(I, U32.to_nat(len))) : String}) = (%Equal.sym(Nat, U32.to_nat(dd), D, ed) : L.And(MNat.le(U32.to_nat(len), Mx), {O.cpy(U32.to_nat(len), _, pre(s, I)) == pre(s, Nat.add(I, U32.to_nat(len))) : String}); r)
              +hd0d : MNat.lt(0n, U32.to_nat(dd)) = (%Equal.sym(Nat, U32.to_nat(dd), D, ed) : MNat.lt(0n, _); hd0)
              +hdId : MNat.le(U32.to_nat(dd), I) = (%Equal.sym(Nat, U32.to_nat(dd), D, ed) : MNat.le(_, I); hdA)
              +eic : {U32.to_nat((i - c : U32)) == Nat.sub(I, C) : Nat} = Lemmas.u32_sub_nat(i, c, hCI)
              +hd32d : MNat.le(U32.to_nat(dd), U32.to_nat(W)) = (
                %Equal.sym(Nat, U32.to_nat(dd), D, ed) : MNat.le(_, U32.to_nat(W))
                %Equal.sym(Nat, Q, Nat.sub(C, 1n), eq1) : MNat.le(Nat.sub(I, _), U32.to_nat(W))
                %Equal.sym(Nat, Nat.sub(I, Nat.sub(C, 1n)), 1n+Nat.sub(I, C), d_eq(C, I, hCI, hC0)) : MNat.le(_, U32.to_nat(W))
                MNat.succ_le_of_lt(Nat.sub(I, C), U32.to_nat(W), (%eic : MNat.lt(_, U32.to_nat(W)); hd32c)))
              +hd32u : {U32.is_le(dd, 32768) == True{} : Bool} = (%eW : {U32.is_le(dd, _) == True{} : Bool}; %Equal.sym(Bool, U32.is_le(dd, W), Nat.is_le(U32.to_nat(dd), U32.to_nat(W)), Lemmas.u32_is_le_nat(dd, W)) : {_ == True{} : Bool}; hd32d)
              +c2 = Tree.read(U32, p, U32.and(q, 32767))
              +more = U32.is_lt(blen, len)
              +bl = Bool.pick(U32, more, len, blen)
              +bd = Bool.pick(U32, more, dd, bdist)
              +hb2 = best_next(more, s, i, blen, bdist, len, dd, N, Mx, {==}, hb, hd0d, hd32u, hdId, r2, hm, hfit)
              ch_run(f, s, M.Hp{h, p}, i, c2, max, bl, bd, Z.ch.ok(i, c2, max, bl), N, W, eW, n32, e32, hm, hfit, {==}, hb2)
            case False{}:
              ({==}, (hm, (hfit, (ego, hb))))
