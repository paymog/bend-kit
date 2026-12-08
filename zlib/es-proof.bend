# deflate's tokenizer on the input string: es.go's tokens cover the input, each one as inflate decodes it.
import Base
import ./zlib.bend as Z
import ./encode.bend as Encode
import ./out-proof.bend as O
import ./huff-proof.bend as H
import ./loop-proof.bend as L
import ./lz-proof.bend as M
import ./match-proof.bend as P
import ./cx-proof.bend as X
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as BM
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- tokens on the input

# A token at byte j of the input, as inflate decodes it.
def TokAt(t: Encode.Token, +j: Nat, +s: Tree.Tree<U32>) -> Data:
  match t:
    case Encode.Lit{+c}:
      {c == P.byte(s, j) : U32}
    case Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}:
      +K = U32.to_nat(L.LEN(ls, lv))
      +D = U32.to_nat(L.DIST(ds, dv))
      L.And(X.CopyS(ls, le, lv, ds, de, dv), L.And(MNat.lt(0n, D), L.And(MNat.le(D, j), {O.cpy(K, D, P.pre(s, j)) == P.pre(s, Nat.add(j, K)) : String})))

# The tokens so far, newest first, cover the input from start to i.
def Rev(acc: List<&2, Encode.Token>, +start: Nat, +i: Nat, +s: Tree.Tree<U32>) -> Data:
  match acc:
    case Nil{}:
      {i == start : Nat}
    case Con{+t, r}:
      +Sigma<Nat, j => L.And(Rev(r, start, j, s), L.And(TokAt(t, j, s), {i == Nat.add(j, L.tlen(t)) : Nat}))>

# A remembered match, when it is 3 bytes or more.
def Rem(c: Bool, +s: Tree.Tree<U32>, +i: U32, +len: U32, +dist: U32, +N: U32) -> Data:
  match c:
    case True{}:
      P.MatchAt(s, i, len, dist, N)
    case False{}:
      Unit

def es_x(st: M.EsM) -> M.Hp:
  match st:
    case M.EsM{x, tokens, i, n, more, len, dist}:
      x

def es_tok(st: M.EsM) -> List<&2, Encode.Token>:
  match st:
    case M.EsM{x, tokens, i, n, more, len, dist}:
      tokens

def es_i(st: M.EsM) -> U32:
  match st:
    case M.EsM{x, tokens, +i, n, more, len, dist}:
      i

def es_n(st: M.EsM) -> U32:
  match st:
    case M.EsM{x, tokens, i, +n, more, len, dist}:
      n

def es_more(st: M.EsM) -> Bool:
  match st:
    case M.EsM{x, tokens, i, n, more, len, dist}:
      more

def es_len(st: M.EsM) -> U32:
  match st:
    case M.EsM{x, tokens, i, n, more, +len, dist}:
      len

def es_dist(st: M.EsM) -> U32:
  match st:
    case M.EsM{x, tokens, i, n, more, len, +dist}:
      dist

def es_eta(+st: M.EsM) -> {M.EsM{es_x(st), es_tok(st), es_i(st), es_n(st), es_more(st), es_len(st), es_dist(st)} == st : M.EsM}:
  match st:
    case M.EsM{+x, +tokens, +i, +n, +more, +len, +dist}:
      {==}

# The tokenizer's state: tokens from start to i, i inside the block ending at N, more while i < N,
# and a remembered match it may report; lo bounds i from below.
def EsOk(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat) -> Data:
  +i = es_i(st)
  +len = es_len(st)
  L.And({es_n(st) == N : U32}, L.And(Rev(es_tok(st), start, U32.to_nat(i), s), L.And(MNat.le(U32.to_nat(i), U32.to_nat(N)), L.And({es_more(st) == U32.is_lt(i, N) : Bool}, L.And(Rem(U32.is_le(3, len), s, i, len, es_dist(st), N), MNat.le(lo, U32.to_nat(i)))))))

# ---- small facts

def inc(+i: U32, +N: U32, +h: MNat.lt(U32.to_nat(i), U32.to_nat(N))) -> {U32.to_nat((i + 1 : U32)) == Nat.add(U32.to_nat(i), 1n) : Nat}:
  Equal.trans(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), Nat.add(U32.to_nat(i), 1n), H.succ_u32(i, N, h), Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n), Nat.add(1n, U32.to_nat(i)), MNat.add_comm(U32.to_nat(i), 1n)))

def succ_add(+I: Nat, K: Nat, +h: MNat.lt(0n, K)) -> MNat.le(1n+I, Nat.add(I, K)):
  match K:
    case 0n:
      Empty.absurd(MNat.le(1n+I, Nat.add(I, 0n)), MNat.lt_zero(0n)(h))
    case 1n+ +k:
      (%Equal.sym(Nat, Nat.add(I, 1n+k), 1n+Nat.add(I, k), MNat.add_succ(I, k)) : MNat.le(1n+I, _); MNat.le_add_right(I, k))

def ge3(+v: U32, +e: {U32.is_le(3, v) == True{} : Bool}) -> MNat.le(U32.to_nat(3), U32.to_nat(v)):
  P.ule(3, v, e)

def nz3(+v: U32, +h: MNat.le(U32.to_nat(3), U32.to_nat(v))) -> {U32.is_eq(v, 0) == False{} : Bool}:
  P.nz_of_gt(0, v, MNat.lt_of_lt_of_le(0n, U32.to_nat(3), U32.to_nat(v), {==}, h))

def best_of(+s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32, +ez: {U32.is_eq(len, 0) == False{} : Bool}, +hb: P.Best(U32.is_eq(len, 0), s, i, len, d, N)) -> P.MatchAt(s, i, len, d, N):
  (%ez : P.Best(_, s, i, len, d, N); hb)

def match_best(+s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32, +ez: {U32.is_eq(len, 0) == False{} : Bool}, +hm: P.MatchAt(s, i, len, d, N)) -> P.Best(U32.is_eq(len, 0), s, i, len, d, N):
  (%Equal.sym(Bool, U32.is_eq(len, 0), False{}, ez) : P.Best(_, s, i, len, d, N); hm)

def rem_of(c: Bool, +s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32, +hm: P.MatchAt(s, i, len, d, N)) -> Rem(c, s, i, len, d, N):
  match c:
    case True{}:
      hm
    case False{}:
      Unit{}

def match_of_rem(+s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32, +e: {U32.is_le(3, len) == True{} : Bool}, +hr: Rem(U32.is_le(3, len), s, i, len, d, N)) -> P.MatchAt(s, i, len, d, N):
  (%e : Rem(_, s, i, len, d, N); hr)

def room_go(c: Bool, +r: U32, +ec: {U32.is_lt(r, 258) == c : Bool}) -> L.And(MNat.le(U32.to_nat(Bool.pick(U32, c, r, 258)), U32.to_nat(258)), MNat.le(U32.to_nat(Bool.pick(U32, c, r, 258)), U32.to_nat(r))):
  match c:
    case True{}:
      +R = U32.to_nat(r)
      (MNat.le_trans(R, 1n+R, U32.to_nat(258), MNat.le_succ(R), MNat.succ_le_of_lt(R, U32.to_nat(258), P.ult(r, 258, ec))), MNat.le_refl(R))
    case False{}:
      (MNat.le_refl(U32.to_nat(258)), MNat.le_of_not_lt(U32.to_nat(r), U32.to_nat(258), (%Lemmas.u32_is_lt_nat(r, 258) : {_ == False{} : Bool}; ec)))

def room_le2(+n: U32, +j: U32, +q: L.And(MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat(258)), MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat((n - j : U32))))) -> MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat(258)):
  match q:
    case Tuple{+a, b}:
      a

def room_le(+n: U32, +j: U32) -> MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat(258)):
  room_le2(n, j, room_go(U32.is_lt((n - j : U32), 258), (n - j : U32), {==}))

def room_fit2(+n: U32, +j: U32, +hj: MNat.le(U32.to_nat(j), U32.to_nat(n)), +q: L.And(MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat(258)), MNat.le(U32.to_nat(M.room(n, j)), U32.to_nat((n - j : U32))))) -> MNat.le(Nat.add(U32.to_nat(j), U32.to_nat(M.room(n, j))), U32.to_nat(n)):
  match q:
    case Tuple{+a, +b}:
      +J = U32.to_nat(j)
      +Nn = U32.to_nat(n)
      +es : {U32.to_nat((n - j : U32)) == Nat.sub(Nn, J) : Nat} = Lemmas.u32_sub_nat(n, j, hj)
      +b2 : MNat.le(U32.to_nat(M.room(n, j)), Nat.sub(Nn, J)) = (%es : MNat.le(U32.to_nat(M.room(n, j)), _); b)
      %MNat.add_sub_of_le(J, Nn, hj) : MNat.le(Nat.add(J, U32.to_nat(M.room(n, j))), _)
      MNat.add_le_add_left(U32.to_nat(M.room(n, j)), Nat.sub(Nn, J), J, b2)

def room_fit(+n: U32, +j: U32, +hj: MNat.le(U32.to_nat(j), U32.to_nat(n))) -> MNat.le(Nat.add(U32.to_nat(j), U32.to_nat(M.room(n, j))), U32.to_nat(n)):
  room_fit2(n, j, hj, room_go(U32.is_lt((n - j : U32), 258), (n - j : U32), {==}))

# ---- one token

def pk_byte(+s: Tree.Tree<U32>, +i: U32) -> {M.pk(s, i) == P.byte(s, U32.to_nat(i)) : U32}:
  %P.from_to(i) : {M.pk(s, i) == M.pk(s, _) : U32}
  {==}

# A literal at i, then the state remembers len and dist at i + 1.
def lit_with(+s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +len: U32, +dist: U32, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hrem: Rem(U32.is_le(3, len), s, (i + 1 : U32), len, dist, N)) -> EsOk(M.EsM{x, Con{Encode.Lit{M.pk(s, i)}, tokens}, (i + 1 : U32), N, U32.is_lt((i + 1 : U32), N), len, dist}, s, start, N, 1n+U32.to_nat(i)):
  +I = U32.to_nat(i)
  +j = (i + 1 : U32)
  +ej : {U32.to_nat(j) == Nat.add(I, 1n) : Nat} = inc(i, N, hiN)
  +ej1 : {U32.to_nat(j) == 1n+I : Nat} = H.succ_u32(i, N, hiN)
  +hjN : MNat.le(U32.to_nat(j), U32.to_nat(N)) = (%Equal.sym(Nat, U32.to_nat(j), 1n+I, ej1) : MNat.le(_, U32.to_nat(N)); MNat.succ_le_of_lt(I, U32.to_nat(N), hiN))
  +hlo : MNat.le(1n+I, U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(j), 1n+I, ej1) : MNat.le(1n+I, _); MNat.le_refl(1n+I))
  ({==}, ((I, (hR, (pk_byte(s, i), ej))), (hjN, ({==}, (hrem, hlo)))))

def lit_ok(+s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N))) -> EsOk(M.m.lit(s, x, tokens, i, N), s, start, N, 1n+U32.to_nat(i)):
  lit_with(s, x, tokens, i, N, start, 0, 0, hR, hiN, Unit{})
