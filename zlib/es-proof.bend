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
import ./distance-proof.bend as D
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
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
      L.And(X.CopyS(ls, le, lv, ds, de, dv), L.And(MNat.lt(0n, K), L.And(MNat.lt(0n, D), L.And(MNat.le(D, j), {O.cpy(K, D, P.pre(s, j)) == P.pre(s, Nat.add(j, K)) : String}))))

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

# ---- one copy

def tok_eq(+blen: U32, +bdist: U32) -> {M.tok(blen, bdist) == Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)} : Encode.Token}:
  %D.cx_eta(Z.cx.length(blen)) : {Z.es.copy(blen, bdist, _, Z.cx.distance(bdist)) == Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)} : Encode.Token}
  %D.cx_eta(Z.cx.distance(bdist)) : {Z.es.copy(blen, bdist, Z.Cx{D.ci(Z.cx.length(blen)), D.cb(Z.cx.length(blen)), D.ce(Z.cx.length(blen))}, _) == Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)} : Encode.Token}
  {==}

# The copy token for a match at I, with the fields copy_s checked.
def copy_tok(+s: Tree.Tree<U32>, +I: Nat, +blen: U32, +bdist: U32, +r: L.And(X.CopyS(X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)), L.And({L.LEN(X.lsym(blen), X.lval(blen)) == blen : U32}, {L.DIST(X.dsym(bdist), X.dval(bdist)) == bdist : U32})), +hk0: MNat.lt(0n, U32.to_nat(blen)), +hd0: MNat.lt(0n, U32.to_nat(bdist)), +hdI: MNat.le(U32.to_nat(bdist), I), +ecp: {O.cpy(U32.to_nat(blen), U32.to_nat(bdist), P.pre(s, I)) == P.pre(s, Nat.add(I, U32.to_nat(blen))) : String}) -> TokAt(Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)}, I, s):
  match r:
    case Tuple{+cs, Tuple{+el, +ed}}:
      +K = L.LEN(X.lsym(blen), X.lval(blen))
      +D = L.DIST(X.dsym(bdist), X.dval(bdist))
      +h0 : MNat.lt(0n, U32.to_nat(D)) = (%Equal.sym(U32, D, bdist, ed) : MNat.lt(0n, U32.to_nat(_)); hd0)
      +h1 : MNat.le(U32.to_nat(D), I) = (%Equal.sym(U32, D, bdist, ed) : MNat.le(U32.to_nat(_), I); hdI)
      +e2 : {O.cpy(U32.to_nat(K), U32.to_nat(D), P.pre(s, I)) == P.pre(s, Nat.add(I, U32.to_nat(K))) : String} = (
        %Equal.sym(U32, K, blen, el) : {O.cpy(U32.to_nat(_), U32.to_nat(D), P.pre(s, I)) == P.pre(s, Nat.add(I, U32.to_nat(_))) : String}
        %Equal.sym(U32, D, bdist, ed) : {O.cpy(U32.to_nat(blen), U32.to_nat(_), P.pre(s, I)) == P.pre(s, Nat.add(I, U32.to_nat(blen))) : String}
        ecp)
      +hk : MNat.lt(0n, U32.to_nat(K)) = (%Equal.sym(U32, K, blen, el) : MNat.lt(0n, U32.to_nat(_)); hk0)
      (cs, (hk, (h0, (h1, e2))))

def copy_len(+I: Nat, +j: U32, +blen: U32, +bdist: U32, +r: L.And(X.CopyS(X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)), L.And({L.LEN(X.lsym(blen), X.lval(blen)) == blen : U32}, {L.DIST(X.dsym(bdist), X.dval(bdist)) == bdist : U32})), +ej: {U32.to_nat(j) == Nat.add(I, U32.to_nat(blen)) : Nat}) -> {U32.to_nat(j) == Nat.add(I, L.tlen(Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)})) : Nat}:
  match r:
    case Tuple{+cs, Tuple{+el, +ed}}:
      (%Equal.sym(U32, L.LEN(X.lsym(blen), X.lval(blen)), blen, el) : {U32.to_nat(j) == Nat.add(I, U32.to_nat(_)) : Nat}; ej)

# A match at i, then the state is past it.
def copy_ok(+s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +blen: U32, +bdist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hR: Rev(tokens, start, U32.to_nat(i), s), +h3: MNat.le(U32.to_nat(3), U32.to_nat(blen)), +hm: P.MatchAt(s, i, blen, bdist, N)) -> EsOk(M.m.emit(True{}, s, x, tokens, i, N, blen, bdist), s, start, N, 1n+U32.to_nat(i)):
  match hm:
    case Tuple{+h258, Tuple{+hfit, Tuple{+hd0, Tuple{+hd32, Tuple{+hdI, +ecp}}}}}:
      +I = U32.to_nat(i)
      +K = U32.to_nat(blen)
      +NN = U32.to_nat(N)
      +j = (i + blen : U32)
      +Pw = Lemmas.pow2(n32)
      +ej : {U32.to_nat(j) == Nat.add(I, K) : Nat} = P.add32(i, blen, Pw, MNat.lt_of_le_of_lt(Nat.add(I, K), NN, Pw, hfit, P.nat32(N, n32, e32)), n32, e32, MNat.le_refl(Pw))
      +hjN : MNat.le(U32.to_nat(j), NN) = (%Equal.sym(Nat, U32.to_nat(j), Nat.add(I, K), ej) : MNat.le(_, NN); hfit)
      +hK0 : MNat.lt(0n, K) = MNat.lt_of_lt_of_le(0n, U32.to_nat(3), K, {==}, h3)
      +hlo : MNat.le(1n+I, U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(j), Nat.add(I, K), ej) : MNat.le(1n+I, _); succ_add(I, K, hK0))
      +r = X.copy_s(blen, bdist, h3, h258, hd0, P.ule(bdist, 32768, hd32))
      +t : Encode.Token = Encode.Copy{X.lsym(blen), X.lext(blen), X.lval(blen), X.dsym(bdist), X.dext(bdist), X.dval(bdist)}
      %Equal.sym(Encode.Token, M.tok(blen, bdist), t, tok_eq(blen, bdist)) : EsOk(M.EsM{M.m.ins.go(Z.bits((blen - 1 : U32)), s, x, (i + 1 : U32), N), Con{_, tokens}, j, N, U32.is_lt(j, N), 0, 0}, s, start, N, 1n+I)
      ({==}, ((I, (hR, (copy_tok(s, I, blen, bdist, r, hK0, hd0, hdI, ecp), copy_len(I, j, blen, bdist, r, ej)))), (hjN, ({==}, (Unit{}, hlo)))))

# ---- the match chosen

def rem_best(c: Bool, +s: Tree.Tree<U32>, +i: U32, +len: U32, +d: U32, +N: U32, +ec: {U32.is_le(3, len) == c : Bool}, +hb: P.Best(U32.is_eq(len, 0), s, i, len, d, N)) -> Rem(c, s, i, len, d, N):
  match c:
    case True{}:
      best_of(s, i, len, d, N, nz3(len, ge3(len, ec)), hb)
    case False{}:
      Unit{}

def emit_ok(hit: Bool, +s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +blen: U32, +bdist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +eh: {U32.is_le(3, blen) == hit : Bool}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hb: P.Best(U32.is_eq(blen, 0), s, i, blen, bdist, N)) -> EsOk(M.m.emit(hit, s, x, tokens, i, N, blen, bdist), s, start, N, 1n+U32.to_nat(i)):
  match hit:
    case True{}:
      copy_ok(s, x, tokens, i, N, start, blen, bdist, n32, e32, hR, ge3(blen, eh), best_of(s, i, blen, bdist, N, nz3(blen, ge3(blen, eh)), hb))
    case False{}:
      lit_ok(s, x, tokens, i, N, start, hR, hiN)

def lazy_emit_ok(keep: Bool, +s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +blen: U32, +bdist: U32, +next: U32, +d: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +h3: MNat.le(U32.to_nat(3), U32.to_nat(blen)), +hm: P.MatchAt(s, i, blen, bdist, N), +hbn: P.Best(U32.is_eq(next, 0), s, (i + 1 : U32), next, d, N)) -> EsOk(M.m.lazy.emit(keep, s, x, tokens, i, N, blen, bdist, next, d), s, start, N, 1n+U32.to_nat(i)):
  match keep:
    case True{}:
      copy_ok(s, x, tokens, i, N, start, blen, bdist, n32, e32, hR, h3, hm)
    case False{}:
      lit_with(s, x, tokens, i, N, start, next, d, hR, hiN, rem_best(U32.is_le(3, next), s, (i + 1 : U32), next, d, N, {==}, hbn))

def lazy_pick_ok(st: M.ChM, +s: Tree.Tree<U32>, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +blen: U32, +bdist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +h3: MNat.le(U32.to_nat(3), U32.to_nat(blen)), +hm: P.MatchAt(s, i, blen, bdist, N), +hc: P.ChRun(s, (i + 1 : U32), N, st)) -> EsOk(M.m.lazy.pick(st, s, tokens, i, N, blen, bdist), s, start, N, 1n+U32.to_nat(i)):
  match st hc:
    case M.ChM{+x, +j, +c, +max, +next, +d, +go} Tuple{+ej, Tuple{+a1, Tuple{+a2, Tuple{+a3, +hb}}}}:
      +hbn : P.Best(U32.is_eq(next, 0), s, (i + 1 : U32), next, d, N) = (%ej : P.Best(U32.is_eq(next, 0), s, _, next, d, N); hb)
      lazy_emit_ok(U32.is_le(next, blen), s, x, tokens, i, N, start, blen, bdist, next, d, n32, e32, hR, hiN, h3, hm, hbn)

def lazy_ok(ok: Bool, +s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +blen: U32, +bdist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +eok: {M.gate(i, N, blen) == ok : Bool}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hb: P.Best(U32.is_eq(blen, 0), s, i, blen, bdist, N)) -> EsOk(M.m.lazy(ok, s, x, tokens, i, N, blen, bdist), s, start, N, 1n+U32.to_nat(i)):
  match ok x:
    case True{} M.Hp{+h, +p}:
      +e3 : {U32.is_le(3, blen) == True{} : Bool} = BM.and_left(U32.is_le(3, blen), Bool.and(U32.is_lt(blen, 258), U32.is_le((i + 4 : U32), N)), eok)
      +h3 = ge3(blen, e3)
      +hm = best_of(s, i, blen, bdist, N, nz3(blen, h3), hb)
      +j = (i + 1 : U32)
      +c = Tree.read(U32, h, M.mh(s, j))
      +max = M.room(N, j)
      +hj : MNat.le(U32.to_nat(j), U32.to_nat(N)) = (%Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(i), H.succ_u32(i, N, hiN)) : MNat.le(_, U32.to_nat(N)); MNat.succ_le_of_lt(U32.to_nat(i), U32.to_nat(N), hiN))
      +hc = P.ch_run(32n, s, M.Hp{h, p}, j, c, max, 0, 0, Z.ch.ok(j, c, max, 0), N, 32768, {==}, n32, e32, room_le(N, j), room_fit(N, j, hj), {==}, Unit{})
      lazy_pick_ok(M.mch(32n, s, M.ChM{M.Hp{h, p}, j, c, max, 0, 0, Z.ch.ok(j, c, max, 0)}), s, tokens, i, N, start, blen, bdist, n32, e32, hR, hiN, h3, hm, hc)
    case False{} _:
      emit_ok(U32.is_le(3, blen), s, x, tokens, i, N, start, blen, bdist, n32, e32, {==}, hR, hiN, hb)

def pick_ok(st: M.ChM, +s: Tree.Tree<U32>, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hc: P.ChRun(s, i, N, st)) -> EsOk(M.m.pick(st, s, tokens, N), s, start, N, 1n+U32.to_nat(i)):
  match st hc:
    case M.ChM{+x, +j, +c, +max, +blen, +bdist, +go} Tuple{+ej, Tuple{+a1, Tuple{+a2, Tuple{+a3, +hb}}}}:
      +hb2 : P.Best(U32.is_eq(blen, 0), s, i, blen, bdist, N) = (%ej : P.Best(U32.is_eq(blen, 0), s, _, blen, bdist, N); hb)
      %Equal.sym(U32, j, i, ej) : EsOk(M.m.lazy(M.gate(_, N, blen), s, x, tokens, _, N, blen, bdist), s, start, N, 1n+U32.to_nat(i))
      lazy_ok(M.gate(i, N, blen), s, x, tokens, i, N, start, blen, bdist, n32, e32, {==}, hR, hiN, hb2)

def cached_ok(hit: Bool, +s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +len: U32, +dist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +eh: {U32.is_le(3, len) == hit : Bool}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hrem: Rem(U32.is_le(3, len), s, i, len, dist, N)) -> EsOk(M.m.cached(hit, s, x, tokens, i, N, len, dist), s, start, N, 1n+U32.to_nat(i)):
  match hit:
    case True{}:
      +I = U32.to_nat(i)
      +hm = match_of_rem(s, i, len, dist, N, eh, hrem)
      +hb = match_best(s, i, len, dist, N, nz3(len, ge3(len, eh)), hm)
      +x1 = M.m.ins.one(True{}, s, x, i)
      +hfit : MNat.le(Nat.add(I, U32.to_nat(0)), U32.to_nat(N)) = (%Equal.sym(Nat, Nat.add(I, 0n), I, MNat.add_zero(I)) : MNat.le(_, U32.to_nat(N)); MNat.le_of_lt(I, U32.to_nat(N), hiN))
      pick_ok(M.ChM{x1, i, 0, 0, len, dist, False{}}, s, tokens, i, N, start, n32, e32, hR, hiN, ({==}, (MNat.zero_le(U32.to_nat(258)), (hfit, ({==}, hb)))))
    case False{}:
      +x1 = M.m.ins.one(True{}, s, x, i)
      +c = M.mold.x(s, x, i)
      +max = M.room(N, i)
      +hc = P.ch_run(32n, s, x1, i, c, max, 0, 0, Z.ch.ok(i, c, max, 0), N, 32768, {==}, n32, e32, room_le(N, i), room_fit(N, i, MNat.le_of_lt(U32.to_nat(i), U32.to_nat(N), hiN)), {==}, Unit{})
      pick_ok(M.mch(32n, s, M.ch0(x1, i, c, N)), s, tokens, i, N, start, n32, e32, hR, hiN, hc)

def find_ok(short: Bool, +s: Tree.Tree<U32>, +x: M.Hp, +tokens: List<&2, Encode.Token>, +i: U32, +N: U32, +start: Nat, +len: U32, +dist: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hR: Rev(tokens, start, U32.to_nat(i), s), +hiN: MNat.lt(U32.to_nat(i), U32.to_nat(N)), +hrem: Rem(U32.is_le(3, len), s, i, len, dist, N)) -> EsOk(M.m.find(short, s, x, tokens, i, N, len, dist), s, start, N, 1n+U32.to_nat(i)):
  match short:
    case True{}:
      lit_ok(s, x, tokens, i, N, start, hR, hiN)
    case False{}:
      cached_ok(U32.is_le(3, len), s, x, tokens, i, N, start, len, dist, n32, e32, {==}, hR, hiN, hrem)

# ---- the loop

def ok_n(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> {es_n(st) == N : U32}:
  match h:
    case Tuple{+a, r}:
      a

def ok_rev(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> Rev(es_tok(st), start, U32.to_nat(es_i(st)), s):
  match h:
    case Tuple{a, Tuple{+b, r}}:
      b

def ok_le(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> MNat.le(U32.to_nat(es_i(st)), U32.to_nat(N)):
  match h:
    case Tuple{a, Tuple{b, Tuple{+c, r}}}:
      c

def ok_more(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> {es_more(st) == U32.is_lt(es_i(st), N) : Bool}:
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{+e, r}}}}:
      e

def ok_rem(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> Rem(U32.is_le(3, es_len(st)), s, es_i(st), es_len(st), es_dist(st), N):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{e, Tuple{+m, r}}}}}:
      m

def ok_lo(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +h: EsOk(st, s, start, N, lo)) -> MNat.le(lo, U32.to_nat(es_i(st))):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{e, Tuple{m, +l}}}}}:
      l

# Fuel: one step forward leaves one less to go.
def sub_succ_le(+NN: Nat, +I: Nat, +I1: Nat, +f: Nat, +h1: MNat.le(1n+I, I1), +h2: MNat.le(Nat.sub(NN, I), 1n+f)) -> MNat.le(Nat.sub(NN, I1), f):
  +X = Nat.sub(NN, I)
  +a : MNat.le(Nat.sub(NN, I1), Nat.sub(NN, 1n+I)) = MNat.sub_le_sub_left(1n+I, I1, h1, NN)
  +b : MNat.le(Nat.sub(X, 1n), Nat.sub(1n+f, 1n)) = MNat.sub_le_sub_right(X, 1n+f, h2, 1n)
  +e : {Nat.sub(X, 1n) == Nat.sub(NN, 1n+I) : Nat} = (%Equal.sym(Nat, Nat.add(1n, I), Nat.add(I, 1n), MNat.add_comm(1n, I)) : {Nat.sub(X, 1n) == Nat.sub(NN, _) : Nat}; MNat.sub_sub(NN, I, 1n))
  +b2 : MNat.le(Nat.sub(NN, 1n+I), Nat.sub(1n+f, 1n)) = (%e : MNat.le(_, Nat.sub(1n+f, 1n)); b)
  +b3 : MNat.le(Nat.sub(NN, 1n+I), f) = (%MNat.sub_zero(f) : MNat.le(Nat.sub(NN, 1n+I), _); b2)
  MNat.le_trans(Nat.sub(NN, I1), Nat.sub(NN, 1n+I), f, a, b3)

# The loop's end: every byte of the block covered.
def EsEnd(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32) -> Data:
  L.And({es_i(st) == N : U32}, Rev(es_tok(st), start, U32.to_nat(N), s))

def end_ok(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +lo: Nat, +hok: EsOk(st, s, start, N, lo), +emc: {es_more(st) == False{} : Bool}) -> EsEnd(st, s, start, N):
  +i = es_i(st)
  +I = U32.to_nat(i)
  +NN = U32.to_nat(N)
  +elt : {U32.is_lt(i, N) == False{} : Bool} = Equal.trans(Bool, U32.is_lt(i, N), es_more(st), False{}, Equal.sym(Bool, es_more(st), U32.is_lt(i, N), ok_more(st, s, start, N, lo, hok)), emc)
  +hge : MNat.le(NN, I) = MNat.le_of_not_lt(I, NN, (%Lemmas.u32_is_lt_nat(i, N) : {_ == False{} : Bool}; elt))
  +eI : {I == NN : Nat} = MNat.le_antisymm(I, NN, ok_le(st, s, start, N, lo, hok), hge)
  +ei : {i == N : U32} = Lemmas.u32_to_nat_inj(i, N, eI)
  (ei, (%eI : Rev(es_tok(st), start, _, s); ok_rev(st, s, start, N, lo, hok)))

def no_fuel(+I: Nat, +NN: Nat, +h: MNat.lt(I, NN), +hf: MNat.le(Nat.sub(NN, I), 0n)) -> Empty:
  MNat.lt_zero(0n)(MNat.lt_of_lt_of_le(0n, Nat.sub(NN, I), 0n, MNat.sub_pos_of_lt(I, NN, h), hf))

# es.go, given fuel for every byte left, ends with every byte of the block covered.
def go_ok(fuel: Nat, mc: Bool, +s: Tree.Tree<U32>, +st: M.EsM, +start: Nat, +N: U32, +lo: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +emc: {es_more(st) == mc : Bool}, +hok: EsOk(st, s, start, N, lo), +hf: MNat.le(Nat.sub(U32.to_nat(N), U32.to_nat(es_i(st))), fuel)) -> EsEnd(M.m.go(fuel, s, st), s, start, N):
  match fuel mc:
    case 0n True{}:
      +i = es_i(st)
      +elt : {U32.is_lt(i, N) == True{} : Bool} = Equal.trans(Bool, U32.is_lt(i, N), es_more(st), True{}, Equal.sym(Bool, es_more(st), U32.is_lt(i, N), ok_more(st, s, start, N, lo, hok)), emc)
      Empty.absurd(EsEnd(st, s, start, N), no_fuel(U32.to_nat(i), U32.to_nat(N), P.ult(i, N, elt), hf))
    case 0n False{}:
      end_ok(st, s, start, N, lo, hok, emc)
    case 1n+ +f False{}:
      %es_eta(st) : EsEnd(M.m.go(1n+f, s, _), s, start, N)
      %Equal.sym(Bool, es_more(st), False{}, emc) : EsEnd(M.m.go(1n+f, s, M.EsM{es_x(st), es_tok(st), es_i(st), es_n(st), _, es_len(st), es_dist(st)}), s, start, N)
      end_ok(st, s, start, N, lo, hok, emc)
    case 1n+ +f True{}:
      +x = es_x(st)
      +tokens = es_tok(st)
      +i = es_i(st)
      +len = es_len(st)
      +dist = es_dist(st)
      +elt : {U32.is_lt(i, N) == True{} : Bool} = Equal.trans(Bool, U32.is_lt(i, N), es_more(st), True{}, Equal.sym(Bool, es_more(st), U32.is_lt(i, N), ok_more(st, s, start, N, lo, hok)), emc)
      +hiN = P.ult(i, N, elt)
      +sh = U32.is_lt((N - i : U32), 3)
      +st1 = M.m.find(sh, s, x, tokens, i, N, len, dist)
      +hok1 = find_ok(sh, s, x, tokens, i, N, start, len, dist, n32, e32, ok_rev(st, s, start, N, lo, hok), hiN, ok_rem(st, s, start, N, lo, hok))
      +hf1 = sub_succ_le(U32.to_nat(N), U32.to_nat(i), U32.to_nat(es_i(st1)), f, ok_lo(st1, s, start, N, 1n+U32.to_nat(i), hok1), hf)
      %es_eta(st) : EsEnd(M.m.go(1n+f, s, _), s, start, N)
      %Equal.sym(Bool, es_more(st), True{}, emc) : EsEnd(M.m.go(1n+f, s, M.EsM{x, tokens, i, es_n(st), _, len, dist}), s, start, N)
      %Equal.sym(U32, es_n(st), N, ok_n(st, s, start, N, lo, hok)) : EsEnd(M.m.go(f, s, M.m.find(U32.is_lt((_ - i : U32), 3), s, x, tokens, i, _, len, dist)), s, start, N)
      go_ok(f, es_more(st1), s, st1, start, N, 1n+U32.to_nat(i), n32, e32, {==}, hok1, hf1)

# ---- the tokens in order

# The tokens, oldest first, cover the input from j to N.
def Fwd(xs: List<&2, Encode.Token>, +j: Nat, +N: Nat, +s: Tree.Tree<U32>) -> Data:
  match xs:
    case Nil{}:
      {j == N : Nat}
    case Con{+t, r}:
      L.And(TokAt(t, j, s), Fwd(r, Nat.add(j, L.tlen(t)), N, s))

def rev_fwd(acc: List<&2, Encode.Token>, +ys: List<&2, Encode.Token>, +start: Nat, +i: Nat, +N: Nat, +s: Tree.Tree<U32>, +hR: Rev(acc, start, i, s), +hF: Fwd(ys, i, N, s)) -> Fwd(List.reverse.go(&2, Encode.Token, acc, ys), start, N, s):
  match acc hR:
    case Nil{} +e:
      (%e : Fwd(ys, _, N, s); hF)
    case Con{+t, +r} Tuple{+j, Tuple{+hr, Tuple{+ht, +ei}}}:
      rev_fwd(r, Con{t, ys}, start, j, N, s, hr, (ht, (%ei : Fwd(ys, _, N, s); hF)))

# A byte of the input is below 256 and is its own low byte.
def byte_b8(+s: Tree.Tree<U32>, +j: Nat) -> {Bytes.b8(P.byte(s, j)) == P.byte(s, j) : U32}:
  +k = U32.from_nat(j)
  Lane.b8_idem(U32.shrn(Tree.read(U32, s, U32.shrn(k, 2n)), Bytes.shift(k)))

def b8_lt(+x: U32) -> {U32.is_lt(Bytes.b8(x), 256) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(Bytes.b8(x), 256), Nat.is_lt(U32.to_nat(Bytes.b8(x)), U32.to_nat(256)), Lemmas.u32_is_lt_nat(Bytes.b8(x), 256)) : {_ == True{} : Bool}
  Field.mask_lt(x, 8)

def byte_lt(+s: Tree.Tree<U32>, +j: Nat) -> {U32.is_lt(P.byte(s, j), 256) == True{} : Bool}:
  +k = U32.from_nat(j)
  b8_lt(U32.shrn(Tree.read(U32, s, U32.shrn(k, 2n)), Bytes.shift(k)))

# The tokens' expansion after the input's first j bytes is its first N bytes.
def fwd_expand(xs: List<&2, Encode.Token>, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +hF: Fwd(xs, j, N, s)) -> {L.expand(xs, P.pre(s, j)) == P.pre(s, N) : String}:
  match xs hF:
    case Nil{} +e:
      (%e : {P.pre(s, j) == P.pre(s, _) : String}; {==})
    case Con{Encode.Lit{+c}, +t} Tuple{+ec, +hr}:
      +b = P.byte(s, j)
      +hr1 : Fwd(t, 1n+j, N, s) = (%MNat.add_comm(j, 1n) : Fwd(t, _, N, s); hr)
      %Equal.sym(U32, c, b, ec) : {L.expand(t, O.snoc(P.pre(s, j), Bytes.b8(_))) == P.pre(s, N) : String}
      %Equal.sym(U32, Bytes.b8(b), b, byte_b8(s, j)) : {L.expand(t, O.snoc(P.pre(s, j), _)) == P.pre(s, N) : String}
      fwd_expand(t, 1n+j, N, s, hr1)
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{+cs, Tuple{+hk0, Tuple{+hd0, Tuple{+hdj, +ecp}}}}, +hr}:
      +K = U32.to_nat(L.LEN(ls, lv))
      +D = U32.to_nat(L.DIST(ds, dv))
      %Equal.sym(String, O.cpy(K, D, P.pre(s, j)), P.pre(s, Nat.add(j, K)), ecp) : {L.expand(t, _) == P.pre(s, N) : String}
      fwd_expand(t, Nat.add(j, K), N, s, hr)
