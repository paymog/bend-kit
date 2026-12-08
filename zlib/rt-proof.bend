# The round trip: deflate's block loop writes blocks whose bits decode back to the input.
import Base
import ./bit-proof.bend as B
import ./writer-proof.bend as W
import ./loop-proof.bend as L
import ./stream-proof.bend as S
import ./match-proof.bend as P
import ./lz-proof.bend as M
import ./es-proof.bend as Es
import ./bw-proof.bend as BW
import ./len-proof.bend as LP
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the block loop, unaligned

def szf(+i: U32, +n: U32) -> U32:
  Bool.pick(U32, U32.is_lt((n - i : U32), 32768), (n - i : U32), 32768)

def endf(+i: U32, +n: U32) -> U32:
  (i + szf(i, n) : U32)

def ss0(+x: M.Hp, +i: U32, +n: U32) -> M.EsM:
  M.EsM{x, Nil{}, i, endf(i, n), U32.is_lt(i, endf(i, n)), 0, 0}

def mgo(+s: Tree.Tree<U32>, +x: M.Hp, +i: U32, +n: U32) -> M.EsM:
  M.m.go(Z.bits(szf(i, n)), s, ss0(x, i, n))

def bgw(fuel: Nat, st: Z.Blocks) -> Bits.Writer:
  match fuel:
    case 0n:
      Z.Blocks{z, w, i, n, more} = st
      w
    case 1n+p:
      Z.Blocks{z, w, +i, +n, more} = st
      match more:
        case False{}:
          w
        case True{}:
          bgw(p, Z.block.out(Z.es.go(Z.bits(szf(i, n)), Z.Es{z, Nil{}, i, endf(i, n), U32.is_lt(i, endf(i, n)), 0, 0}), w, i, n))

def bgw_eq(fuel: Nat, st: Z.Blocks) -> {Z.blocks.go(fuel, st) == Bits.Writer.align(bgw(fuel, st)) : Bits.Writer}:
  match fuel:
    case 0n:
      match st:
        case Z.Blocks{z, w, i, n, more}:
          {==}
    case 1n+p:
      match st:
        case Z.Blocks{z, w, +i, +n, more}:
          match more:
            case False{}:
              {==}
            case True{}:
              bgw_eq(p, Z.block.out(Z.es.go(Z.bits(szf(i, n)), Z.Es{z, Nil{}, i, endf(i, n), U32.is_lt(i, endf(i, n)), 0, 0}), w, i, n))

def bgw_false(fuel: Nat, -z: Z.Lz, -w: Bits.Writer, +i: U32, +n: U32) -> {bgw(fuel, Z.Blocks{z, w, i, n, False{}}) == w : Bits.Writer}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      {==}

# One trip round the loop: es.go covers the block, then block.out writes it.
def bgw_step(+p: Nat, +s: Tree.Tree<U32>, +x: M.Hp, -w: Bits.Writer, +i: U32, +n: U32, +ei: {Es.es_i(mgo(s, x, i, n)) == endf(i, n) : U32}) -> {bgw(1n+p, Z.Blocks{M.lzh(s, x), w, i, n, True{}}) == bgw(p, Z.Blocks{M.lzh(s, Es.es_x(mgo(s, x, i, n))), Z.block.emit(U32.is_le((endf(i, n) - i : U32), 128), List.reverse(&2, Encode.Token, Es.es_tok(mgo(s, x, i, n))), w, S.lu(U32.is_eq(endf(i, n), n))), endf(i, n), n, Bool.not(U32.is_eq(endf(i, n), n))}) : Bits.Writer}:
  +MG = mgo(s, x, i, n)
  -RHS : Bits.Writer = bgw(p, Z.Blocks{M.lzh(s, Es.es_x(MG)), Z.block.emit(U32.is_le((endf(i, n) - i : U32), 128), List.reverse(&2, Encode.Token, Es.es_tok(MG)), w, S.lu(U32.is_eq(endf(i, n), n))), endf(i, n), n, Bool.not(U32.is_eq(endf(i, n), n))})
  %Equal.sym(Z.Es, Z.es.go(Z.bits(szf(i, n)), M.esr(s, ss0(x, i, n))), M.esr(s, MG), M.go_eq(Z.bits(szf(i, n)), s, ss0(x, i, n))) : {bgw(p, Z.block.out(_, w, i, n)) == RHS : Bits.Writer}
  %Es.es_eta(MG) : {bgw(p, Z.block.out(M.esr(s, _), w, i, n)) == RHS : Bits.Writer}
  %Equal.sym(U32, Es.es_i(MG), endf(i, n), ei) : {bgw(p, Z.Blocks{M.lzh(s, Es.es_x(MG)), Z.block.emit(U32.is_le((_ - i : U32), 128), List.reverse(&2, Encode.Token, Es.es_tok(MG)), w, Bool.pick(U32, U32.is_eq(_, n), 1, 0)), _, n, Bool.not(U32.is_eq(_, n))}) == RHS : Bits.Writer}
  {==}

# ---- blocks as a list

def lbits(bs: List<&2, S.Blk>, +r: List<&2, Bool>) -> List<&2, Bool>:
  match bs:
    case Nil{}:
      r
    case Con{+b, t}:
      S.bbits(b, lbits(t, r))

def lexp(bs: List<&2, S.Blk>, +o: String) -> String:
  match bs:
    case Nil{}:
      o
    case Con{+b, t}:
      lexp(t, L.expand(S.bxs(b), o))

def lfuel(bs: List<&2, S.Blk>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, t}:
      Nat.add(1n+L.nsteps(S.bxs(b)), lfuel(t))

def isnil(bs: List<&2, S.Blk>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, t}:
      False{}

# Each block passed its checks after the bytes before it; only the last is final.
def LOk(bs: List<&2, S.Blk>, +o: String) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, t}:
      L.And(S.BlkOk(b, String.length(o)), L.And({S.blb(b) == isnil(t) : Bool}, LOk(t, L.expand(S.bxs(b), o))))

def bsel(more: Bool, +C: Nat) -> Nat:
  match more:
    case True{}:
      0n
    case False{}:
      C

def bone(more: Bool) -> Nat:
  match more:
    case True{}:
      1n
    case False{}:
      0n

def CC(+q: Nat) -> Nat:
  128n+Lemmas.pow2(q)

# The blocks the loop writes from byte i, and what they give the decoder.
type Rt<-fuel: Nat, -more: Bool, -s: Tree.Tree<U32>, -x: M.Hp, -w: Bits.Writer, -D: List<&2, Bool>, -i: U32, -n: U32, -C: Nat, -K: Nat> is Type:
  Rt{bs: List<&2, S.Blk>, ws: W.WS(bgw(fuel, Z.Blocks{M.lzh(s, x), w, i, n, more}), B.app(D, lbits(bs, Nil{}))), en: {isnil(bs) == Bool.not(more) : Bool}, ok: LOk(bs, P.pre(s, U32.to_nat(i))), ex: {lexp(bs, P.pre(s, U32.to_nat(i))) == P.pre(s, U32.to_nat(n)) : String}, st: MNat.le(lfuel(bs), B.len(lbits(bs, Nil{}))), bd: MNat.le(B.len(B.app(D, lbits(bs, Nil{}))), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C)))}

def rt_done(+fuel: Nat, +s: Tree.Tree<U32>, +x: M.Hp, -w: Bits.Writer, +D: List<&2, Bool>, +i: U32, +n: U32, +C: Nat, +K: Nat, h: W.WS(w, D), +ein: {i == n : U32}, +hD: MNat.le(B.len(D), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(i)), C)))) -> Rt<fuel, False{}, s, x, w, D, i, n, C, K>:
  ws : W.WS(bgw(fuel, Z.Blocks{M.lzh(s, x), w, i, n, False{}}), B.app(D, Nil{})) = (
    %Equal.sym(Bits.Writer, bgw(fuel, Z.Blocks{M.lzh(s, x), w, i, n, False{}}), w, bgw_false(fuel, M.lzh(s, x), w, i, n)) : W.WS(_, B.app(D, Nil{}))
    %Equal.sym(List<&2, Bool>, B.app(D, Nil{}), D, B.app_nil(D)) : W.WS(w, _)
    h)
  +ex : {P.pre(s, U32.to_nat(i)) == P.pre(s, U32.to_nat(n)) : String} = (%ein : {P.pre(s, U32.to_nat(i)) == P.pre(s, U32.to_nat(_)) : String}; {==})
  +bd : MNat.le(B.len(B.app(D, Nil{})), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C))) = (
    %Equal.sym(List<&2, Bool>, B.app(D, Nil{}), D, B.app_nil(D)) : MNat.le(B.len(_), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C)))
    %ein : MNat.le(B.len(D), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(_)), C)))
    hD)
  Rt{Nil{}, ws, {==}, Unit{}, ex, MNat.zero_le(0n), bd}

def not_not(c: Bool) -> {Bool.not(Bool.not(c)) == c : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def rt_cons(+p: Nat, +s: Tree.Tree<U32>, +x: M.Hp, +x1: M.Hp, -w: Bits.Writer, -w1: Bits.Writer, +D: List<&2, Bool>, +i: U32, +n: U32, +e: U32, +lb: Bool, +C: Nat, +K: Nat, +b: S.Blk, +ebg: {bgw(1n+p, Z.Blocks{M.lzh(s, x), w, i, n, True{}}) == bgw(p, Z.Blocks{M.lzh(s, x1), w1, e, n, Bool.not(lb)}) : Bits.Writer}, +el: {S.blb(b) == lb : Bool}, +ok: S.BlkOk(b, U32.to_nat(i)), +eexp: {L.expand(S.bxs(b), P.pre(s, U32.to_nat(i))) == P.pre(s, U32.to_nat(e)) : String}, rest: Rt<p, Bool.not(lb), s, x1, w1, B.app(D, S.bbits(b, Nil{})), e, n, C, K>) -> Rt<1n+p, True{}, s, x, w, D, i, n, C, K>:
  match rest:
    case Rt{+bs, ws, +en, +ok2, +ex2, +st2, +bd2}:
      +I = U32.to_nat(i)
      +L0 = lbits(bs, Nil{})
      +bb = S.bbits(b, Nil{})
      ws1 : W.WS(bgw(1n+p, Z.Blocks{M.lzh(s, x), w, i, n, True{}}), B.app(D, S.bbits(b, L0))) = (
        %Equal.sym(Bits.Writer, bgw(1n+p, Z.Blocks{M.lzh(s, x), w, i, n, True{}}), bgw(p, Z.Blocks{M.lzh(s, x1), w1, e, n, Bool.not(lb)}), ebg) : W.WS(_, B.app(D, S.bbits(b, L0)))
        %Equal.sym(List<&2, Bool>, S.bbits(b, L0), B.app(bb, L0), LP.bbits_app(b, L0)) : W.WS(bgw(p, Z.Blocks{M.lzh(s, x1), w1, e, n, Bool.not(lb)}), B.app(D, _))
        %B.app_assoc(D, bb, L0) : W.WS(bgw(p, Z.Blocks{M.lzh(s, x1), w1, e, n, Bool.not(lb)}), _)
        ws)
      +okb : S.BlkOk(b, String.length(P.pre(s, I))) = (%Equal.sym(Nat, String.length(P.pre(s, I)), I, P.len_pre(s, I)) : S.BlkOk(b, _); ok)
      +flag : {S.blb(b) == isnil(bs) : Bool} = Equal.trans(Bool, S.blb(b), lb, isnil(bs), el, Equal.sym(Bool, isnil(bs), lb, Equal.trans(Bool, isnil(bs), Bool.not(Bool.not(lb)), lb, en, not_not(lb))))
      +okr : LOk(bs, L.expand(S.bxs(b), P.pre(s, I))) = (%Equal.sym(String, L.expand(S.bxs(b), P.pre(s, I)), P.pre(s, U32.to_nat(e)), eexp) : LOk(bs, _); ok2)
      +ex : {lexp(bs, L.expand(S.bxs(b), P.pre(s, I))) == P.pre(s, U32.to_nat(n)) : String} = (%Equal.sym(String, L.expand(S.bxs(b), P.pre(s, I)), P.pre(s, U32.to_nat(e)), eexp) : {lexp(bs, _) == P.pre(s, U32.to_nat(n)) : String}; ex2)
      +st : MNat.le(Nat.add(1n+L.nsteps(S.bxs(b)), lfuel(bs)), B.len(S.bbits(b, L0))) = (
        %Equal.sym(List<&2, Bool>, S.bbits(b, L0), B.app(bb, L0), LP.bbits_app(b, L0)) : MNat.le(Nat.add(1n+L.nsteps(S.bxs(b)), lfuel(bs)), B.len(_))
        %LP.lapp(bb, L0) : MNat.le(Nat.add(1n+L.nsteps(S.bxs(b)), lfuel(bs)), _)
        MNat.add_le_add(1n+L.nsteps(S.bxs(b)), lfuel(bs), B.len(bb), B.len(L0), LP.blk_steps(b, I, ok), st2))
      +bd : MNat.le(B.len(B.app(D, S.bbits(b, L0))), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C))) = (
        %Equal.sym(List<&2, Bool>, S.bbits(b, L0), B.app(bb, L0), LP.bbits_app(b, L0)) : MNat.le(B.len(B.app(D, _)), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C)))
        %B.app_assoc(D, bb, L0) : MNat.le(B.len(_), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), C)))
        bd2)
      Rt{Con{b, bs}, ws1, {==}, (okb, (flag, okr)), ex, st, bd}

# ---- the block's size and end

def sz_le_m(c: Bool, +i: U32, +n: U32, +m: U32, +ec: {U32.is_lt((n - i : U32), m) == c : Bool}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n))) -> MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(Bool.pick(U32, c, (n - i : U32), m))), U32.to_nat(n)):
  match c:
    case True{}:
      +I = U32.to_nat(i)
      +N = U32.to_nat(n)
      %Equal.sym(Nat, U32.to_nat((n - i : U32)), Nat.sub(N, I), Lemmas.u32_sub_nat(n, i, hin)) : MNat.le(Nat.add(I, _), N)
      %Equal.sym(Nat, Nat.add(I, Nat.sub(N, I)), N, MNat.add_sub_of_le(I, N, hin)) : MNat.le(_, N)
      MNat.le_refl(N)
    case False{}:
      +I = U32.to_nat(i)
      +N = U32.to_nat(n)
      +M = U32.to_nat(m)
      +h : MNat.le(M, Nat.sub(N, I)) = (%Lemmas.u32_sub_nat(n, i, hin) : MNat.le(M, _); MNat.le_of_not_lt(U32.to_nat((n - i : U32)), M, (%Lemmas.u32_is_lt_nat((n - i : U32), m) : {_ == False{} : Bool}; ec)))
      (%MNat.add_sub_of_le(I, N, hin) : MNat.le(Nat.add(I, M), _); MNat.add_le_add_left(M, Nat.sub(N, I), I, h))

def sz_le(c: Bool, +i: U32, +n: U32, +ec: {U32.is_lt((n - i : U32), 32768) == c : Bool}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n))) -> MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(Bool.pick(U32, c, (n - i : U32), 32768))), U32.to_nat(n)):
  sz_le_m(c, i, n, 32768, ec, hin)

def end_nat(+i: U32, +n: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n))) -> {U32.to_nat(endf(i, n)) == Nat.add(U32.to_nat(i), U32.to_nat(szf(i, n))) : Nat}:
  +S0 = Nat.add(U32.to_nat(i), U32.to_nat(szf(i, n)))
  +Pw = Lemmas.pow2(n32)
  P.add32(i, szf(i, n), Pw, MNat.lt_of_le_of_lt(S0, U32.to_nat(n), Pw, sz_le(U32.is_lt((n - i : U32), 32768), i, n, {==}, hin), P.nat32(n, n32, e32)), n32, e32, MNat.le_refl(Pw))

# A block short of the end is a whole m bytes.
def full_m(c: Bool, +i: U32, +n: U32, +m: U32, +ec: {U32.is_lt((n - i : U32), m) == c : Bool}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n)), +n32: Nat, +e32: {n32 == 32n : Nat}, +enot: {U32.is_eq((i + Bool.pick(U32, c, (n - i : U32), m) : U32), n) == False{} : Bool}) -> {Bool.pick(U32, c, (n - i : U32), m) == m : U32}:
  match c:
    case True{}:
      +I = U32.to_nat(i)
      +N = U32.to_nat(n)
      +e = (i + (n - i : U32) : U32)
      +hle : MNat.le(Nat.add(I, U32.to_nat((n - i : U32))), N) = sz_le_m(True{}, i, n, m, ec, hin)
      +ea : {U32.to_nat(e) == Nat.add(I, U32.to_nat((n - i : U32))) : Nat} = P.add32(i, (n - i : U32), Lemmas.pow2(n32), MNat.lt_of_le_of_lt(Nat.add(I, U32.to_nat((n - i : U32))), N, Lemmas.pow2(n32), hle, P.nat32(n, n32, e32)), n32, e32, MNat.le_refl(Lemmas.pow2(n32)))
      +eN : {U32.to_nat(e) == N : Nat} = (
        %Equal.sym(Nat, U32.to_nat(e), Nat.add(I, U32.to_nat((n - i : U32))), ea) : {_ == N : Nat}
        %Equal.sym(Nat, U32.to_nat((n - i : U32)), Nat.sub(N, I), Lemmas.u32_sub_nat(n, i, hin)) : {Nat.add(I, _) == N : Nat}
        MNat.add_sub_of_le(I, N, hin))
      +ee : {e == n : U32} = Lemmas.u32_to_nat_inj(e, n, eN)
      +t : {U32.is_eq(e, n) == True{} : Bool} = (%Equal.sym(U32, e, n, ee) : {U32.is_eq(_, n) == True{} : Bool}; Equal.trans(Bool, U32.is_eq(n, n), Nat.is_eq(N, N), True{}, Lemmas.u32_is_eq_nat(n, n), MNat.is_eq_refl(N)))
      Empty.absurd({(n - i : U32) == m : U32}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(e, n), True{}, Equal.sym(Bool, U32.is_eq(e, n), False{}, enot), t)))
    case False{}:
      {==}

def ew_m(+i: U32, +n: U32, +m: U32, +W: Nat, +eW: {U32.to_nat(m) == W : Nat}, +hs: {szf(i, n) == m : U32}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n)), +n32: Nat, +e32: {n32 == 32n : Nat}) -> {Nat.is_eq(U32.to_nat(endf(i, n)), Nat.add(U32.to_nat(i), W)) == True{} : Bool}:
  +I = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(endf(i, n)), Nat.add(I, U32.to_nat(szf(i, n))), end_nat(i, n, n32, e32, hin)) : {Nat.is_eq(_, Nat.add(I, W)) == True{} : Bool}
  %Equal.sym(U32, szf(i, n), m, hs) : {Nat.is_eq(Nat.add(I, U32.to_nat(_)), Nat.add(I, W)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(m), W, eW) : {Nat.is_eq(Nat.add(I, _), Nat.add(I, W)) == True{} : Bool}
  MNat.is_eq_refl(Nat.add(I, W))

def ew(c: Bool, +i: U32, +n: U32, +W: Nat, +eW: {U32.to_nat(32768) == W : Nat}, +hin: MNat.le(U32.to_nat(i), U32.to_nat(n)), +n32: Nat, +e32: {n32 == 32n : Nat}, +ec: {U32.is_eq(endf(i, n), n) == c : Bool}) -> {Bool.or(c, Nat.is_eq(U32.to_nat(endf(i, n)), Nat.add(U32.to_nat(i), W))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      ew_m(i, n, 32768, W, eW, full_m(U32.is_lt((n - i : U32), 32768), i, n, 32768, {==}, hin, n32, e32, ec), hin, n32, e32)

def enn(c: Bool, +i: U32, +n: U32, +ec: {U32.is_eq(endf(i, n), n) == c : Bool}) -> {Bool.or(Bool.not(c), Nat.is_eq(U32.to_nat(endf(i, n)), U32.to_nat(n))) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(U32, endf(i, n), n, P.u32eq(endf(i, n), n, ec)) : {Nat.is_eq(U32.to_nat(_), U32.to_nat(n)) == True{} : Bool}
      MNat.is_eq_refl(U32.to_nat(n))
    case False{}:
      {==}

def next_m(c: Bool) -> {Bool.or(Bool.not(c), c) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# ---- the bit-count bounds through the loop

def step_bd(+lD: Nat, +lbb: Nat, +I: Nat, +E: Nat, +N: Nat, +C: Nat, +hD: MNat.le(lD, Nat.add(LP.sh(8n, I), 0n)), +hb: MNat.le(Nat.add(LP.sh(7n, I), lbb), Nat.add(LP.sh(7n, E), C)), +hIN: MNat.le(I, N), +hEN: MNat.le(E, N)) -> MNat.le(Nat.add(lD, lbb), Nat.add(LP.sh(8n, N), C)):
  +A = LP.sh(7n, I)
  +EE = LP.sh(7n, E)
  +NN = LP.sh(7n, N)
  +h1 : MNat.le(lD, Nat.add(A, A)) = (%MNat.double_eq_add(A) : MNat.le(lD, _); %MNat.add_zero(Nat.double(A)) : MNat.le(lD, _); hD)
  +h2 : MNat.le(Nat.add(lD, lbb), Nat.add(Nat.add(A, A), lbb)) = MNat.add_le_add_right(lD, Nat.add(A, A), lbb, h1)
  +h3 : MNat.le(Nat.add(Nat.add(A, A), lbb), Nat.add(A, Nat.add(EE, C))) = (%Equal.sym(Nat, Nat.add(Nat.add(A, A), lbb), Nat.add(A, Nat.add(A, lbb)), MNat.add_assoc(A, A, lbb)) : MNat.le(_, Nat.add(A, Nat.add(EE, C))); MNat.add_le_add_left(Nat.add(A, lbb), Nat.add(EE, C), A, hb))
  +h4 : MNat.le(Nat.add(A, Nat.add(EE, C)), Nat.add(NN, Nat.add(NN, C))) = MNat.add_le_add(A, Nat.add(EE, C), NN, Nat.add(NN, C), LP.sh_le(7n, I, N, hIN), MNat.add_le_add_right(EE, NN, C, LP.sh_le(7n, E, N, hEN)))
  +h5 : MNat.le(Nat.add(A, Nat.add(EE, C)), Nat.add(LP.sh(8n, N), C)) = (
    %Equal.sym(Nat, Nat.double(NN), Nat.add(NN, NN), MNat.double_eq_add(NN)) : MNat.le(Nat.add(A, Nat.add(EE, C)), Nat.add(_, C))
    %Equal.sym(Nat, Nat.add(Nat.add(NN, NN), C), Nat.add(NN, Nat.add(NN, C)), MNat.add_assoc(NN, NN, C)) : MNat.le(Nat.add(A, Nat.add(EE, C)), _)
    h4)
  MNat.le_trans(Nat.add(lD, lbb), Nat.add(Nat.add(A, A), lbb), Nat.add(LP.sh(8n, N), C), h2, MNat.le_trans(Nat.add(Nat.add(A, A), lbb), Nat.add(A, Nat.add(EE, C)), Nat.add(LP.sh(8n, N), C), h3, h5))

def le_cancel(+k: Nat, +a: Nat, +b: Nat, +h: MNat.le(Nat.add(k, a), Nat.add(k, b))) -> MNat.le(a, b):
  (%Equal.sym(Bool, Nat.is_le(a, b), Nat.is_le(Nat.add(k, a), Nat.add(k, b)), MNat.add_le_add_iff_left(k, a, b)) : {_ == True{} : Bool}; h)

def next_bd(lb: Bool, +lD: Nat, +lbb: Nat, +I: Nat, +E: Nat, +N: Nat, +C: Nat, +W: Nat, +hD: MNat.le(lD, Nat.add(LP.sh(8n, I), 0n)), +hb: MNat.le(Nat.add(LP.sh(7n, I), lbb), Nat.add(LP.sh(7n, E), C)), +hIN: MNat.le(I, N), +hEN: MNat.le(E, N), +hW: MNat.le(C, LP.sh(7n, W)), +eEW: {Bool.or(lb, Nat.is_eq(E, Nat.add(I, W))) == True{} : Bool}, +eEN: {Bool.or(Bool.not(lb), Nat.is_eq(E, N)) == True{} : Bool}) -> MNat.le(Nat.add(lD, lbb), Nat.add(LP.sh(8n, E), bsel(Bool.not(lb), C))):
  match lb:
    case True{}:
      +eq : {E == N : Nat} = MNat.eq_of_is_eq(E, N, eEN)
      (%Equal.sym(Nat, E, N, eq) : MNat.le(Nat.add(lD, lbb), Nat.add(LP.sh(8n, _), C)); step_bd(lD, lbb, I, N, N, C, hD, (%eq : MNat.le(Nat.add(LP.sh(7n, I), lbb), Nat.add(LP.sh(7n, _), C)); hb), hIN, MNat.le_refl(N)))
    case False{}:
      +eq : {E == Nat.add(I, W) : Nat} = MNat.eq_of_is_eq(E, Nat.add(I, W), eEW)
      +A = LP.sh(7n, I)
      +SW = LP.sh(7n, W)
      +hb2 : MNat.le(Nat.add(A, lbb), Nat.add(A, Nat.add(SW, C))) = (
        %MNat.add_assoc(A, SW, C) : MNat.le(Nat.add(A, lbb), _)
        %LP.sh_add(7n, I, W) : MNat.le(Nat.add(A, lbb), Nat.add(_, C))
        %eq : MNat.le(Nat.add(A, lbb), Nat.add(LP.sh(7n, _), C))
        hb)
      +hbb : MNat.le(lbb, Nat.add(SW, SW)) = MNat.le_trans(lbb, Nat.add(SW, C), Nat.add(SW, SW), le_cancel(A, lbb, Nat.add(SW, C), hb2), MNat.add_le_add_left(C, SW, SW, hW))
      +hD2 : MNat.le(lD, LP.sh(8n, I)) = (%MNat.add_zero(LP.sh(8n, I)) : MNat.le(lD, _); hD)
      %Equal.sym(Nat, E, Nat.add(I, W), eq) : MNat.le(Nat.add(lD, lbb), Nat.add(LP.sh(8n, _), 0n))
      %Equal.sym(Nat, Nat.add(LP.sh(8n, Nat.add(I, W)), 0n), LP.sh(8n, Nat.add(I, W)), MNat.add_zero(LP.sh(8n, Nat.add(I, W)))) : MNat.le(Nat.add(lD, lbb), _)
      %Equal.sym(Nat, LP.sh(8n, Nat.add(I, W)), Nat.add(LP.sh(8n, I), LP.sh(8n, W)), LP.sh_add(8n, I, W)) : MNat.le(Nat.add(lD, lbb), _)
      %Equal.sym(Nat, Nat.double(SW), Nat.add(SW, SW), MNat.double_eq_add(SW)) : MNat.le(Nat.add(lD, lbb), Nat.add(LP.sh(8n, I), _))
      MNat.add_le_add(lD, lbb, LP.sh(8n, I), Nat.add(SW, SW), hD2, hbb)

def next_fuel(lb: Bool, +N: Nat, +I: Nat, +E: Nat, +W: Nat, +p: Nat, +hf: MNat.le(Nat.add(N, 1n), Nat.add(I, Nat.mul(1n+p, W))), +eEW: {Bool.or(lb, Nat.is_eq(E, Nat.add(I, W))) == True{} : Bool}, +eEN: {Bool.or(Bool.not(lb), Nat.is_eq(E, N)) == True{} : Bool}) -> MNat.le(Nat.add(N, bone(Bool.not(lb))), Nat.add(E, Nat.mul(p, W))):
  match lb:
    case True{}:
      +eq : {E == N : Nat} = MNat.eq_of_is_eq(E, N, eEN)
      %Equal.sym(Nat, E, N, eq) : MNat.le(Nat.add(N, 0n), Nat.add(_, Nat.mul(p, W)))
      %Equal.sym(Nat, Nat.add(N, 0n), N, MNat.add_zero(N)) : MNat.le(_, Nat.add(N, Nat.mul(p, W)))
      MNat.le_add_right(N, Nat.mul(p, W))
    case False{}:
      +eq : {E == Nat.add(I, W) : Nat} = MNat.eq_of_is_eq(E, Nat.add(I, W), eEW)
      %Equal.sym(Nat, E, Nat.add(I, W), eq) : MNat.le(Nat.add(N, 1n), Nat.add(_, Nat.mul(p, W)))
      %Equal.sym(Nat, Nat.add(Nat.add(I, W), Nat.mul(p, W)), Nat.add(I, Nat.add(W, Nat.mul(p, W))), MNat.add_assoc(I, W, Nat.mul(p, W))) : MNat.le(Nat.add(N, 1n), _)
      hf

def no_fuel(+N: Nat, +I: Nat, +W: Nat, +hf: MNat.le(Nat.add(N, 1n), Nat.add(I, Nat.mul(0n, W))), +hin: MNat.le(I, N)) -> Empty:
  +h1 : MNat.le(1n+N, I) = (%MNat.add_comm(N, 1n) : MNat.le(_, I); %MNat.add_zero(I) : MNat.le(Nat.add(N, 1n), _); hf)
  MNat.lt_irrefl(N)(MNat.lt_of_lt_of_le(N, 1n+N, N, MNat.lt_succ_self(N), MNat.le_trans(1n+N, I, N, h1, hin)))

def end_i(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +h: Es.EsEnd(st, s, start, N)) -> {Es.es_i(st) == N : U32}:
  match h:
    case Tuple{+a, r}:
      a

def end_rev(+st: M.EsM, +s: Tree.Tree<U32>, +start: Nat, +N: U32, +h: Es.EsEnd(st, s, start, N)) -> Es.Rev(Es.es_tok(st), start, U32.to_nat(N), s):
  match h:
    case Tuple{a, +r}:
      r

def with_prefix(+K: Nat, +D: Nat, +l: Nat, +a: Nat, +b: Nat, +hD: MNat.le(D, Nat.add(K, a)), +h: MNat.le(Nat.add(a, l), b)) -> MNat.le(Nat.add(D, l), Nat.add(K, b)):
  +mid = Nat.add(Nat.add(K, a), l)
  +hm : MNat.le(mid, Nat.add(K, b)) = (%Equal.sym(Nat, mid, Nat.add(K, Nat.add(a, l)), MNat.add_assoc(K, a, l)) : MNat.le(_, Nat.add(K, b)); MNat.add_le_add_left(Nat.add(a, l), b, K, h))
  MNat.le_trans(Nat.add(D, l), mid, Nat.add(K, b), MNat.add_le_add_right(D, Nat.add(K, a), l, hD), hm)

# ---- one block, then the rest

def step_rt(+p: Nat, +s: Tree.Tree<U32>, +x: M.Hp, +x1: M.Hp, -w: Bits.Writer, +D: List<&2, Bool>, +i: U32, +n: U32, +e: U32, +lb: Bool, +sm: Bool, +xs: List<&2, Encode.Token>, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +W: Nat, +K: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +ebg: {bgw(1n+p, Z.Blocks{M.lzh(s, x), w, i, n, True{}}) == bgw(p, Z.Blocks{M.lzh(s, x1), Z.block.emit(sm, xs, w, S.lu(lb)), e, n, Bool.not(lb)}) : Bits.Writer}, +hF: Es.Fwd(xs, U32.to_nat(i), U32.to_nat(e), s), +hin: MNat.le(U32.to_nat(i), U32.to_nat(n)), +hEN: MNat.le(U32.to_nat(e), U32.to_nat(n)), +hD: MNat.le(B.len(D), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(i)), 0n))), +hR: MNat.lt(Nat.add(Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), CC(q))), 31n), Lemmas.pow2(n35)), +hW: MNat.le(CC(q), LP.sh(7n, W)), +eEW: {Bool.or(lb, Nat.is_eq(U32.to_nat(e), Nat.add(U32.to_nat(i), W))) == True{} : Bool}, +eEN: {Bool.or(Bool.not(lb), Nat.is_eq(U32.to_nat(e), U32.to_nat(n))) == True{} : Bool}, bw: BW.BlkW<xs, Z.block.emit(sm, xs, w, S.lu(lb)), D, lb, U32.to_nat(i), n35>, k: @b: S.Blk -> W.WS(Z.block.emit(sm, xs, w, S.lu(lb)), B.app(D, S.bbits(b, Nil{}))) -> MNat.le(B.len(B.app(D, S.bbits(b, Nil{}))), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(e)), bsel(Bool.not(lb), CC(q))))) -> Rt<p, Bool.not(lb), s, x1, Z.block.emit(sm, xs, w, S.lu(lb)), B.app(D, S.bbits(b, Nil{})), e, n, CC(q), K>) -> Rt<1n+p, True{}, s, x, w, D, i, n, CC(q), K>:
  match bw:
    case BW.BlkW{+b, +ex, +el, +ok, ws}:
      +I = U32.to_nat(i)
      +E = U32.to_nat(e)
      +N = U32.to_nat(n)
      +bb = S.bbits(b, Nil{})
      +hFb : Es.Fwd(S.bxs(b), I, E, s) = (%Equal.sym(List<&2, Encode.Token>, S.bxs(b), xs, ex) : Es.Fwd(_, I, E, s); hF)
      +hb = LP.blk_le(b, I, E, s, n32, e32, q, eq, hFb, ok)
      +A = Nat.add(LP.sh(8n, I), 0n)
      +lD = B.len(D)
      +lbb = B.len(bb)
      +Bn = Nat.add(LP.sh(8n, N), CC(q))
      +Be = Nat.add(LP.sh(8n, E), bsel(Bool.not(lb), CC(q)))
      +hbd = with_prefix(K, lD, lbb, A, Bn, hD, step_bd(A, lbb, I, E, N, CC(q), MNat.le_refl(A), hb, hin, hEN))
      +room : MNat.lt(Nat.add(B.len(B.app(D, bb)), 31n), Lemmas.pow2(n35)) = (%LP.lapp(D, bb) : MNat.lt(Nat.add(_, 31n), Lemmas.pow2(n35)); MNat.lt_of_le_of_lt(Nat.add(Nat.add(lD, lbb), 31n), Nat.add(Nat.add(K, Bn), 31n), Lemmas.pow2(n35), MNat.add_le_add_right(Nat.add(lD, lbb), Nat.add(K, Bn), 31n, hbd), hR))
      +hd1 : MNat.le(B.len(B.app(D, bb)), Nat.add(K, Be)) = (%LP.lapp(D, bb) : MNat.le(_, Nat.add(K, Be)); with_prefix(K, lD, lbb, A, Be, hD, next_bd(lb, A, lbb, I, E, N, CC(q), W, MNat.le_refl(A), hb, hin, hEN, hW, eEW, eEN)))
      rt_cons(p, s, x, x1, w, Z.block.emit(sm, xs, w, S.lu(lb)), D, i, n, e, lb, CC(q), K, b, ebg, el, ok, Es.fwd_expand(S.bxs(b), I, E, s, hFb), k(b, ws(room), hd1))

# es.go's fuel covers the block.
def fuel0(+I: Nat, +z: U32, +E: Nat, +eE: {E == Nat.add(I, U32.to_nat(z)) : Nat}) -> MNat.le(Nat.sub(E, I), Z.bits(z)):
  %Equal.sym(Nat, E, Nat.add(I, U32.to_nat(z)), eE) : MNat.le(Nat.sub(_, I), Z.bits(z))
  %Equal.sym(Nat, Nat.sub(Nat.add(I, U32.to_nat(z)), I), U32.to_nat(z), MNat.add_sub_cancel_left(I, U32.to_nat(z))) : MNat.le(_, Z.bits(z))
  MNat.le_refl(U32.to_nat(z))

# The loop, from byte i, with fuel enough for the blocks left, writes blocks that cover the input.
def go_rt(fuel: Nat, more: Bool, +s: Tree.Tree<U32>, +x: M.Hp, -w: Bits.Writer, +D: List<&2, Bool>, +i: U32, +n: U32, +q: Nat, +K: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +W: Nat, +eW: {U32.to_nat(32768) == W : Nat}, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, h: W.WS(w, D), +hD: MNat.le(B.len(D), Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(i)), bsel(more, CC(q))))), +hf: MNat.le(Nat.add(U32.to_nat(n), bone(more)), Nat.add(U32.to_nat(i), Nat.mul(fuel, W))), +hin: MNat.le(U32.to_nat(i), U32.to_nat(n)), +hm: {Bool.or(more, U32.is_eq(i, n)) == True{} : Bool}, +hR: MNat.lt(Nat.add(Nat.add(K, Nat.add(LP.sh(8n, U32.to_nat(n)), CC(q))), 31n), Lemmas.pow2(n35)), +hW: MNat.le(CC(q), LP.sh(7n, W))) -> Rt<fuel, more, s, x, w, D, i, n, CC(q), K>:
  match fuel more:
    case 0n False{}:
      rt_done(0n, s, x, w, D, i, n, CC(q), K, h, P.u32eq(i, n, hm), hD)
    case 1n+ +p False{}:
      rt_done(1n+p, s, x, w, D, i, n, CC(q), K, h, P.u32eq(i, n, hm), hD)
    case 0n True{}:
      Empty.absurd(Rt<0n, True{}, s, x, w, D, i, n, CC(q), K>, no_fuel(U32.to_nat(n), U32.to_nat(i), W, hf, hin))
    case 1n+ +p True{}:
      +I = U32.to_nat(i)
      +N = U32.to_nat(n)
      +e = endf(i, n)
      +E = U32.to_nat(e)
      +eE : {E == Nat.add(I, U32.to_nat(szf(i, n))) : Nat} = end_nat(i, n, n32, e32, hin)
      +hEN : MNat.le(E, N) = (%Equal.sym(Nat, E, Nat.add(I, U32.to_nat(szf(i, n))), eE) : MNat.le(_, N); sz_le(U32.is_lt((n - i : U32), 32768), i, n, {==}, hin))
      +hIE : MNat.le(I, E) = (%Equal.sym(Nat, E, Nat.add(I, U32.to_nat(szf(i, n))), eE) : MNat.le(I, _); MNat.le_add_right(I, U32.to_nat(szf(i, n))))
      +st0 = ss0(x, i, n)
      +F = Z.bits(szf(i, n))
      +hok0 : Es.EsOk(st0, s, I, e, I) = ({==}, ({==}, (hIE, ({==}, (Unit{}, MNat.le_refl(I))))))
      +hf0 : MNat.le(Nat.sub(E, I), F) = fuel0(I, szf(i, n), E, eE)
      +hend = Es.go_ok(F, U32.is_lt(i, e), s, st0, I, e, I, n32, e32, {==}, hok0, hf0)
      +mg = mgo(s, x, i, n)
      +ei : {Es.es_i(mg) == e : U32} = end_i(mg, s, I, e, hend)
      +hF : Es.Fwd(List.reverse(&2, Encode.Token, Es.es_tok(mg)), I, E, s) = Es.rev_fwd(Es.es_tok(mg), Nil{}, I, E, E, s, end_rev(mg, s, I, e, hend), {==})
      +xs = List.reverse(&2, Encode.Token, Es.es_tok(mg))
      +lb = U32.is_eq(e, n)
      +sm = U32.is_le((e - i : U32), 128)
      +x1 = Es.es_x(mg)
      +eEW = ew(lb, i, n, W, eW, hin, n32, e32, {==})
      +eEN = enn(lb, i, n, {==})
      +hf1 = next_fuel(lb, N, I, E, W, p, hf, eEW, eEN)
      -w1 : Bits.Writer = Z.block.emit(sm, xs, w, S.lu(lb))
      step_rt(p, s, x, x1, w, D, i, n, e, lb, sm, xs, q, eq, W, K, n32, e32, n35, e35, bgw_step(p, s, x, w, i, n, ei), hF, hin, hEN, hD, hR, hW, eEW, eEN, BW.emit_bw(sm, xs, w, D, lb, I, E, s, n35, e35, hF, h), b => ws1 => hd1 => go_rt(p, Bool.not(lb), s, x1, w1, B.app(D, S.bbits(b, Nil{})), e, n, q, K, eq, W, eW, n32, e32, n35, e35, ws1, hd1, hf1, hEN, next_m(lb), hR, hW))
