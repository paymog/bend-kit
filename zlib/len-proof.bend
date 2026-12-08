# Bit counts: a block's bits grow at most 128 per byte plus a fixed header, and each decoder step reads a bit.
import Base
import ./bit-proof.bend as B
import ./huff-proof.bend as H
import ./sym-proof.bend as SY
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./header-proof.bend as Hd
import ./block-proof.bend as BP
import ./stream-proof.bend as S
import ./es-proof.bend as Es
import ./match-proof.bend as P
import ./bw-proof.bend as BW
import ../bits/field-proof.bend as Field
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- k doublings

def sh(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+p:
      Nat.double(sh(p, x))

def sh_add(k: Nat, +a: Nat, +b: Nat) -> {sh(k, Nat.add(a, b)) == Nat.add(sh(k, a), sh(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(Nat, sh(p, Nat.add(a, b)), Nat.add(sh(p, a), sh(p, b)), sh_add(p, a, b)) : {Nat.double(_) == Nat.add(Nat.double(sh(p, a)), Nat.double(sh(p, b))) : Nat}
      MNat.double_add(sh(p, a), sh(p, b))

def sh_le(k: Nat, +a: Nat, +b: Nat, +h: MNat.le(a, b)) -> MNat.le(sh(k, a), sh(k, b)):
  match k:
    case 0n:
      h
    case 1n+ +p:
      MNat.double_le_double(sh(p, a), sh(p, b), sh_le(p, a, b, h))

def sh_lt(k: Nat, +a: Nat, +b: Nat, +h: MNat.lt(a, b)) -> MNat.lt(sh(k, a), sh(k, b)):
  match k:
    case 0n:
      h
    case 1n+ +p:
      MNat.double_lt_double(sh(p, a), sh(p, b), sh_lt(p, a, b, h))

def sh_ge(k: Nat, +a: Nat) -> MNat.le(a, sh(k, a)):
  match k:
    case 0n:
      MNat.le_refl(a)
    case 1n+ +p:
      MNat.le_trans(a, sh(p, a), Nat.double(sh(p, a)), sh_ge(p, a), MNat.le_double(sh(p, a)))

def sh_pow2(k: Nat, +m: Nat) -> {sh(k, Lemmas.pow2(m)) == Lemmas.pow2(Nat.add(k, m)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(Nat, sh(p, Lemmas.pow2(m)), Lemmas.pow2(Nat.add(p, m)), sh_pow2(p, m)) : {Nat.double(_) == Lemmas.pow2(Nat.add(1n+p, m)) : Nat}
      {==}

# ---- code lengths

def lapp(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {Nat.add(B.len(a), B.len(b)) == B.len(B.app(a, b)) : Nat}:
  Equal.sym(Nat, B.len(B.app(a, b)), Nat.add(B.len(a), B.len(b)), B.len_app(a, b))

def lfield(+n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {U32.to_nat(n) == B.len(T.field(n, v)) : Nat}:
  Equal.sym(Nat, B.len(T.field(n, v)), U32.to_nat(n), T.len_field(n, v, hn))

def code_le(+ta: Tree.Tree<U32>, +s: U32) -> MNat.le(B.len(T.code(ta, s)), 32n):
  +v = Tree.read(U32, ta, s)
  (%lfield(H.code_l(v), H.code_c(v), SY.code_l_le(v)) : MNat.le(_, 32n); SY.code_l_le(v))

def field_le(+n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> MNat.le(B.len(T.field(n, v)), 32n):
  (%lfield(n, v, hn) : MNat.le(_, 32n); hn)

def pos_nat(X: Nat, +x: U32, +eX: {U32.to_nat(x) == X : Nat}, +e: {U32.is_ne(x, 0) == True{} : Bool}) -> MNat.lt(0n, X):
  match X:
    case 0n:
      +ex : {x == 0 : U32} = Lemmas.u32_to_nat_inj(x, 0, eX)
      Empty.absurd(MNat.lt(0n, 0n), H.false_true((%ex : {U32.is_ne(_, 0) == True{} : Bool}; e)))
    case 1n+p:
      {==}

def code_ge(+ta: Tree.Tree<U32>, +s: U32, +e: {U32.is_ne(H.code_l(Tree.read(U32, ta, s)), 0) == True{} : Bool}) -> MNat.le(1n, B.len(T.code(ta, s))):
  +v = Tree.read(U32, ta, s)
  %lfield(H.code_l(v), H.code_c(v), SY.code_l_le(v)) : MNat.le(1n, _)
  MNat.succ_le_of_lt(0n, U32.to_nat(H.code_l(v)), pos_nat(U32.to_nat(H.code_l(v)), H.code_l(v), {==}, e))

def len_app_ge(+a: List<&2, Bool>, +b: List<&2, Bool>) -> MNat.le(B.len(b), B.len(B.app(a, b))):
  (%lapp(a, b) : MNat.le(B.len(b), _); MNat.le_add_left(B.len(b), B.len(a)))

# ---- the tokens' bits

# One step through a piece of at most 128 bits.
def tbs_step(+J: Nat, +lc: Nat, +lT: Nat, +R: Nat, +hc: MNat.le(lc, 128n), +ih: MNat.le(128n+Nat.add(J, lT), R)) -> MNat.le(Nat.add(J, Nat.add(lc, lT)), R):
  %Equal.sym(Nat, Nat.add(J, Nat.add(lc, lT)), Nat.add(lc, Nat.add(J, lT)), MNat.add_left_comm(J, lc, lT)) : MNat.le(_, R)
  MNat.le_trans(Nat.add(lc, Nat.add(J, lT)), Nat.add(128n, Nat.add(J, lT)), R, MNat.add_le_add_right(lc, 128n, Nat.add(J, lT), hc), ih)

def cb_le(+c1: List<&2, Bool>, +f1: List<&2, Bool>, +c2: List<&2, Bool>, +f2: List<&2, Bool>, +X: List<&2, Bool>, +h1: MNat.le(B.len(c1), 32n), +h2: MNat.le(B.len(f1), 32n), +h3: MNat.le(B.len(c2), 32n), +h4: MNat.le(B.len(f2), 32n)) -> MNat.le(B.len(B.app(c1, B.app(f1, B.app(c2, B.app(f2, X))))), Nat.add(128n, B.len(X))):
  %lapp(c1, B.app(f1, B.app(c2, B.app(f2, X)))) : MNat.le(_, Nat.add(128n, B.len(X)))
  %lapp(f1, B.app(c2, B.app(f2, X))) : MNat.le(Nat.add(B.len(c1), _), Nat.add(128n, B.len(X)))
  %lapp(c2, B.app(f2, X)) : MNat.le(Nat.add(B.len(c1), Nat.add(B.len(f1), _)), Nat.add(128n, B.len(X)))
  %lapp(f2, X) : MNat.le(Nat.add(B.len(c1), Nat.add(B.len(f1), Nat.add(B.len(c2), _))), Nat.add(128n, B.len(X)))
  MNat.add_le_add(B.len(c1), Nat.add(B.len(f1), Nat.add(B.len(c2), Nat.add(B.len(f2), B.len(X)))), 32n, 96n+B.len(X), h1, MNat.add_le_add(B.len(f1), Nat.add(B.len(c2), Nat.add(B.len(f2), B.len(X))), 32n, 64n+B.len(X), h2, MNat.add_le_add(B.len(c2), Nat.add(B.len(f2), B.len(X)), 32n, 32n+B.len(X), h3, MNat.add_le_add(B.len(f2), B.len(X), 32n, B.len(X), h4, MNat.le_refl(B.len(X))))))

def sh7_pos(K: Nat, +h: MNat.lt(0n, K)) -> MNat.le(128n, sh(7n, K)):
  match K:
    case 0n:
      Empty.absurd(MNat.le(128n, sh(7n, 0n)), MNat.lt_irrefl(0n)(h))
    case 1n+k:
      MNat.le_add_right(128n, sh(7n, k))

# The tokens' bits, after j and up to N, fit 128 per byte and 32 for end-of-block.
def tbs_le(xs: List<&2, Encode.Token>, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +hF: Es.Fwd(xs, j, N, s)) -> MNat.le(Nat.add(sh(7n, j), B.len(L.tbs(xs, taL, taD, Nil{}))), Nat.add(sh(7n, N), 32n)):
  match xs hF:
    case Nil{} +e:
      +c = T.code(taL, 256)
      %e : MNat.le(Nat.add(sh(7n, j), B.len(B.app(c, Nil{}))), Nat.add(sh(7n, _), 32n))
      %Equal.sym(List<&2, Bool>, B.app(c, Nil{}), c, B.app_nil(c)) : MNat.le(Nat.add(sh(7n, j), B.len(_)), Nat.add(sh(7n, j), 32n))
      MNat.add_le_add_left(B.len(c), 32n, sh(7n, j), code_le(taL, 256))
    case Con{Encode.Lit{+c}, +t} Tuple{+ec, +hr}:
      +lc = B.len(T.code(taL, c))
      +X = L.tbs(t, taL, taD, Nil{})
      +ih : MNat.le(Nat.add(sh(7n, 1n+j), B.len(X)), Nat.add(sh(7n, N), 32n)) = (%MNat.add_comm(j, 1n) : MNat.le(Nat.add(sh(7n, _), B.len(X)), Nat.add(sh(7n, N), 32n)); tbs_le(t, Nat.add(j, 1n), N, s, taL, taD, hr))
      %lapp(T.code(taL, c), X) : MNat.le(Nat.add(sh(7n, j), _), Nat.add(sh(7n, N), 32n))
      tbs_step(sh(7n, j), lc, B.len(X), Nat.add(sh(7n, N), 32n), MNat.le_trans(lc, 32n, 128n, code_le(taL, c), {==}), ih)
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, +hls}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, +hds}, Tuple{+ede, Tuple{+hde, +edv}}}}}, Tuple{+hk0, Tuple{+hd0, Tuple{+hdj, +ecp}}}}, +hr}:
      +K = U32.to_nat(L.LEN(ls, lv))
      +X = L.tbs(t, taL, taD, Nil{})
      +J = sh(7n, j)
      +R = Nat.add(sh(7n, N), 32n)
      +ih : MNat.le(Nat.add(Nat.add(J, sh(7n, K)), B.len(X)), R) = (%sh_add(7n, j, K) : MNat.le(Nat.add(_, B.len(X)), R); tbs_le(t, Nat.add(j, K), N, s, taL, taD, hr))
      +ih2 : MNat.le(Nat.add(J, Nat.add(sh(7n, K), B.len(X))), R) = (%MNat.add_assoc(J, sh(7n, K), B.len(X)) : MNat.le(_, R); ih)
      +hcb = cb_le(T.code(taL, ls), T.field(le, lv), T.code(taD, ds), T.field(de, dv), X, code_le(taL, ls), field_le(le, lv, hle), code_le(taD, ds), field_le(de, dv, hde))
      +h128 : MNat.le(Nat.add(128n, B.len(X)), Nat.add(sh(7n, K), B.len(X))) = MNat.add_le_add_right(128n, sh(7n, K), B.len(X), sh7_pos(K, hk0))
      MNat.le_trans(Nat.add(J, B.len(T.cbits(taL, taD, ls, le, lv, ds, de, dv, X))), Nat.add(J, Nat.add(sh(7n, K), B.len(X))), R, MNat.add_le_add_left(B.len(T.cbits(taL, taD, ls, le, lv, ds, de, dv, X)), Nat.add(sh(7n, K), B.len(X)), J, MNat.le_trans(B.len(T.cbits(taL, taD, ls, le, lv, ds, de, dv, X)), Nat.add(128n, B.len(X)), Nat.add(sh(7n, K), B.len(X)), hcb, h128)), ih2)

# Each token and end-of-block takes at least one bit.
def tbs_ge(xs: List<&2, Encode.Token>, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +hok: L.ToksOk(xs, olen, taL, taD)) -> MNat.le(L.nsteps(xs), B.len(L.tbs(xs, taL, taD, Nil{}))):
  match xs hok:
    case Nil{} +nz:
      +c = T.code(taL, 256)
      (%Equal.sym(List<&2, Bool>, B.app(c, Nil{}), c, B.app_nil(c)) : MNat.le(1n, B.len(_)); code_ge(taL, 256, nz))
    case Con{Encode.Lit{+s}, +t} Tuple{Tuple{+elit, Tuple{+hs, +hnz}}, +hr}:
      +c = T.code(taL, s)
      +X = L.tbs(t, taL, taD, Nil{})
      %lapp(c, X) : MNat.le(1n+L.nsteps(t), _)
      MNat.add_le_add(1n, L.nsteps(t), B.len(c), B.len(X), code_ge(taL, s, hnz), tbs_ge(t, Nat.add(olen, 1n), taL, taD, hr))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+hls, +hnzL}}}}, hrest}, +hr}:
      +c = T.code(taL, ls)
      +X = L.tbs(t, taL, taD, Nil{})
      +Y = B.app(T.field(le, lv), B.app(T.code(taD, ds), B.app(T.field(de, dv), X)))
      +hY : MNat.le(B.len(X), B.len(Y)) = MNat.le_trans(B.len(X), B.len(B.app(T.code(taD, ds), B.app(T.field(de, dv), X))), B.len(Y), MNat.le_trans(B.len(X), B.len(B.app(T.field(de, dv), X)), B.len(B.app(T.code(taD, ds), B.app(T.field(de, dv), X))), len_app_ge(T.field(de, dv), X), len_app_ge(T.code(taD, ds), B.app(T.field(de, dv), X))), len_app_ge(T.field(le, lv), B.app(T.code(taD, ds), B.app(T.field(de, dv), X))))
      %lapp(c, Y) : MNat.le(1n+L.nsteps(t), _)
      MNat.add_le_add(1n, L.nsteps(t), B.len(c), B.len(Y), code_ge(taL, ls, hnzL), MNat.le_trans(L.nsteps(t), B.len(X), B.len(Y), tbs_ge(t, Nat.add(olen, U32.to_nat(L.LEN(ls, lv))), taL, taD, hr), hY))

# ---- powers of two

def p2_mono(k: Nat, +a: Nat) -> MNat.le(Lemmas.pow2(a), Lemmas.pow2(Nat.add(k, a))):
  match k:
    case 0n:
      MNat.le_refl(Lemmas.pow2(a))
    case 1n+ +p:
      MNat.le_trans(Lemmas.pow2(a), Lemmas.pow2(Nat.add(p, a)), Nat.double(Lemmas.pow2(Nat.add(p, a))), p2_mono(p, a), MNat.le_double(Lemmas.pow2(Nat.add(p, a))))

def le_pow(+a: Nat, +b: Nat, +k: Nat, +ek: {Nat.add(k, a) == b : Nat}) -> MNat.le(Lemmas.pow2(a), Lemmas.pow2(b)):
  (%ek : MNat.le(Lemmas.pow2(a), Lemmas.pow2(_)); p2_mono(k, a))

def big(+n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.le(512n, Lemmas.pow2(n32)):
  le_pow(9n, n32, 23n, Equal.sym(Nat, n32, 32n, e32))

def add_small(+a: U32, +b: U32, +N: Nat, +h: MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), N), +hN: MNat.le(N, 512n), +n32: Nat, +e32: {n32 == 32n : Nat}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  P.add32(a, b, N, h, n32, e32, MNat.le_trans(N, 512n, Lemmas.pow2(n32), hN, big(n32, e32)))

# ---- the dynamic header's size

def hlit_lt(+nl: U32, +n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.lt(U32.to_nat(Hd.HLIT(nl)), 289n):
  +x = U32.and((nl - 257 : U32), Bits.mask(5))
  +X = U32.to_nat(x)
  +h : MNat.lt(Nat.add(X, U32.to_nat(257)), 289n) = MNat.add_lt_add_right(X, 32n, 257n, Field.mask_lt((nl - 257 : U32), 5))
  (%Equal.sym(Nat, U32.to_nat((x + 257 : U32)), Nat.add(X, U32.to_nat(257)), add_small(x, 257, 289n, h, {==}, n32, e32)) : MNat.lt(_, 289n); h)

def hdist_lt(+nd: U32, +n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.lt(U32.to_nat(Hd.HDIST(nd)), 33n):
  +x = U32.and((nd - 1 : U32), Bits.mask(5))
  +X = U32.to_nat(x)
  +h : MNat.lt(Nat.add(X, U32.to_nat(1)), 33n) = MNat.add_lt_add_right(X, 32n, 1n, Field.mask_lt((nd - 1 : U32), 5))
  (%Equal.sym(Nat, U32.to_nat((x + 1 : U32)), Nat.add(X, U32.to_nat(1)), add_small(x, 1, 33n, h, {==}, n32, e32)) : MNat.lt(_, 33n); h)

def tot_lt(+nl: U32, +nd: U32, +n32: Nat, +e32: {n32 == 32n : Nat}) -> MNat.lt(U32.to_nat(BP.TOT(nl, nd)), 512n):
  +a = Hd.HLIT(nl)
  +b = Hd.HDIST(nd)
  +h : MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), 322n) = MNat.add_lt_add(U32.to_nat(a), U32.to_nat(b), 289n, 33n, hlit_lt(nl, n32, e32), hdist_lt(nd, n32, e32))
  %Equal.sym(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), add_small(a, b, 322n, h, {==}, n32, e32)) : MNat.lt(_, 512n)
  MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), 322n, 512n, h, {==})

def hclen_le(+order: List<&2, U32>, +n32: Nat, +e32: {n32 == 32n : Nat}, +f1: {Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order)) == True{} : Bool}) -> MNat.le(List.length(&2, U32, order), 19n):
  +x = U32.and((U32.from_nat(List.length(&2, U32, order)) - 4 : U32), Bits.mask(4))
  +X = U32.to_nat(x)
  +h : MNat.lt(Nat.add(X, U32.to_nat(4)), 20n) = MNat.add_lt_add_right(X, 16n, 4n, Field.mask_lt((U32.from_nat(List.length(&2, U32, order)) - 4 : U32), 4))
  +h20 : MNat.lt(U32.to_nat(Hd.HCLEN(order)), 20n) = (%Equal.sym(Nat, U32.to_nat((x + 4 : U32)), Nat.add(X, U32.to_nat(4)), add_small(x, 4, 20n, h, {==}, n32, e32)) : MNat.lt(_, 20n); h)
  +eq : {Z.bits(Hd.HCLEN(order)) == List.length(&2, U32, order) : Nat} = MNat.eq_of_is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order), f1)
  (%eq : MNat.le(_, 19n); MNat.le_of_lt_succ(U32.to_nat(Hd.HCLEN(order)), 19n, h20))

def rbits_le(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +hrs: Hd.RunsOk(rs, taC)) -> MNat.le(B.len(Hd.rbits(rs, taC, Nil{})), sh(6n, List.length(&2, Encode.Run, rs))):
  match rs hrs:
    case Nil{} _:
      MNat.zero_le(0n)
    case Con{Encode.Run{+s, +b, +v}, +t} Tuple{+e19, Tuple{+e32, Tuple{+hnz, +hrt}}}:
      +c = T.code(taC, s)
      +f = T.field(b, v)
      +R = Hd.rbits(t, taC, Nil{})
      %lapp(c, B.app(f, R)) : MNat.le(_, sh(6n, 1n+List.length(&2, Encode.Run, t)))
      %lapp(f, R) : MNat.le(Nat.add(B.len(c), _), sh(6n, 1n+List.length(&2, Encode.Run, t)))
      MNat.add_le_add(B.len(c), Nat.add(B.len(f), B.len(R)), 32n, 32n+sh(6n, List.length(&2, Encode.Run, t)), code_le(taC, s), MNat.add_le_add(B.len(f), B.len(R), 32n, sh(6n, List.length(&2, Encode.Run, t)), field_le(b, v, Hd.le_u(b, 32, e32)), rbits_le(t, taC, hrt)))

def obits_le(order: List<&2, U32>) -> MNat.le(B.len(Hd.obits(order, Nil{})), sh(2n, List.length(&2, U32, order))):
  match order:
    case Nil{}:
      MNat.zero_le(0n)
    case Con{+o, +t}:
      +f = T.field(3, o)
      +O = Hd.obits(t, Nil{})
      %lapp(f, O) : MNat.le(_, sh(2n, 1n+List.length(&2, U32, t)))
      MNat.add_le_add(B.len(f), B.len(O), 4n, sh(2n, List.length(&2, U32, t)), (%lfield(3, o, {==}) : MNat.le(_, 4n); {==}), obits_le(t))

def lfa(+n: U32, +v: U32, +X: List<&2, Bool>, +hn: MNat.le(U32.to_nat(n), 32n)) -> {Nat.add(U32.to_nat(n), B.len(X)) == B.len(B.app(T.field(n, v), X)) : Nat}:
  %lapp(T.field(n, v), X) : {Nat.add(U32.to_nat(n), B.len(X)) == _ : Nat}
  %lfield(n, v, hn) : {Nat.add(U32.to_nat(n), B.len(X)) == Nat.add(_, B.len(X)) : Nat}
  {==}

# A checked dynamic header takes at most 2^15 + 90 bits (q = 15, kept abstract: bendlang/bend#1071).
def header_le(+nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +n32: Nat, +e32: {n32 == 32n : Nat}, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +f1: {Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order)) == True{} : Bool}, +f4: {Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits(BP.TOT(nl, nd))) == True{} : Bool}, +hrs: Hd.RunsOk(rs, taC)) -> MNat.le(B.len(Hd.hbits(nl, nd, order, rs, taC, Nil{})), 90n+Lemmas.pow2(q)):
  +R = Hd.rbits(rs, taC, Nil{})
  +O = Hd.obits(order, Nil{})
  +OR = Hd.obits(order, R)
  +vl = (nl - 257 : U32)
  +vd = (nd - 1 : U32)
  +vc = (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)
  +nr = List.length(&2, Encode.Run, rs)
  +hO : MNat.le(B.len(O), 76n) = MNat.le_trans(B.len(O), sh(2n, List.length(&2, U32, order)), sh(2n, 19n), obits_le(order), sh_le(2n, List.length(&2, U32, order), 19n, hclen_le(order, n32, e32, f1)))
  +hnr : MNat.lt(nr, Lemmas.pow2(9n)) = MNat.lt_of_le_of_lt(nr, U32.to_nat(BP.TOT(nl, nd)), 512n, f4, tot_lt(nl, nd, n32, e32))
  +h6 : MNat.lt(sh(6n, nr), Lemmas.pow2(q)) = (%eq : MNat.lt(sh(6n, nr), Lemmas.pow2(_)); %sh_pow2(6n, 9n) : MNat.lt(sh(6n, nr), _); sh_lt(6n, nr, Lemmas.pow2(9n), hnr))
  +hR : MNat.le(B.len(R), Lemmas.pow2(q)) = MNat.le_trans(B.len(R), sh(6n, nr), Lemmas.pow2(q), rbits_le(rs, taC, hrs), MNat.le_of_lt(sh(6n, nr), Lemmas.pow2(q), h6))
  %lfa(5, vl, B.app(T.field(5, vd), B.app(T.field(4, vc), OR)), {==}) : MNat.le(_, 90n+Lemmas.pow2(q))
  %lfa(5, vd, B.app(T.field(4, vc), OR), {==}) : MNat.le(5n+_, 90n+Lemmas.pow2(q))
  %lfa(4, vc, OR, {==}) : MNat.le(10n+_, 90n+Lemmas.pow2(q))
  %Equal.sym(List<&2, Bool>, OR, B.app(O, R), BP.obits_app(order, R)) : MNat.le(14n+B.len(_), 90n+Lemmas.pow2(q))
  %lapp(O, R) : MNat.le(14n+_, 90n+Lemmas.pow2(q))
  MNat.add_le_add_left(Nat.add(B.len(O), B.len(R)), 76n+Lemmas.pow2(q), 14n, MNat.add_le_add(B.len(O), B.len(R), 76n, Lemmas.pow2(q), hO, hR))

# ---- a block's bits

def hbits_app(+nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +X: List<&2, Bool>) -> {Hd.hbits(nl, nd, order, rs, taC, X) == B.app(Hd.hbits(nl, nd, order, rs, taC, Nil{}), X) : List<&2, Bool>}:
  +f1 = T.field(5, (nl - 257 : U32))
  +f2 = T.field(5, (nd - 1 : U32))
  +f3 = T.field(4, (U32.from_nat(List.length(&2, U32, order)) - 4 : U32))
  +R0 = Hd.rbits(rs, taC, Nil{})
  +O = Hd.obits(order, Nil{})
  +RHS = B.app(B.app(f1, B.app(f2, B.app(f3, Hd.obits(order, R0)))), X)
  %Equal.sym(List<&2, Bool>, Hd.rbits(rs, taC, X), B.app(R0, X), BP.rbits_app(rs, taC, X)) : {B.app(f1, B.app(f2, B.app(f3, Hd.obits(order, _)))) == RHS : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, Hd.obits(order, B.app(R0, X)), B.app(O, B.app(R0, X)), BP.obits_app(order, B.app(R0, X))) : {B.app(f1, B.app(f2, B.app(f3, _))) == RHS : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, Hd.obits(order, R0), B.app(O, R0), BP.obits_app(order, R0)) : {B.app(f1, B.app(f2, B.app(f3, B.app(O, B.app(R0, X))))) == B.app(B.app(f1, B.app(f2, B.app(f3, _))), X) : List<&2, Bool>}
  +L4 = B.app(f1, B.app(f2, B.app(f3, B.app(O, B.app(R0, X)))))
  %Equal.sym(List<&2, Bool>, B.app(B.app(f1, B.app(f2, B.app(f3, B.app(O, R0)))), X), B.app(f1, B.app(B.app(f2, B.app(f3, B.app(O, R0))), X)), B.app_assoc(f1, B.app(f2, B.app(f3, B.app(O, R0))), X)) : {L4 == _ : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(B.app(f2, B.app(f3, B.app(O, R0))), X), B.app(f2, B.app(B.app(f3, B.app(O, R0)), X)), B.app_assoc(f2, B.app(f3, B.app(O, R0)), X)) : {L4 == B.app(f1, _) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(B.app(f3, B.app(O, R0)), X), B.app(f3, B.app(B.app(O, R0), X)), B.app_assoc(f3, B.app(O, R0), X)) : {L4 == B.app(f1, B.app(f2, _)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(B.app(O, R0), X), B.app(O, B.app(R0, X)), B.app_assoc(O, R0, X)) : {L4 == B.app(f1, B.app(f2, B.app(f3, _))) : List<&2, Bool>}
  {==}

def bbits_app(b: S.Blk, +r: List<&2, Bool>) -> {S.bbits(b, r) == B.app(S.bbits(b, Nil{}), r) : List<&2, Bool>}:
  match b:
    case S.BFix{+xs, +lb}:
      +f = T.field(3, (2 + S.lu(lb) : U32))
      +X = L.tbs(xs, S.fxT(), S.fdT(), Nil{})
      %Equal.sym(List<&2, Bool>, B.app(B.app(f, X), r), B.app(f, B.app(X, r)), B.app_assoc(f, X, r)) : {B.app(f, L.tbs(xs, S.fxT(), S.fdT(), r)) == _ : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, L.tbs(xs, S.fxT(), S.fdT(), r), B.app(X, r), BW.tbs_app(xs, S.fxT(), S.fdT(), r)) : {B.app(f, _) == B.app(f, B.app(X, r)) : List<&2, Bool>}
      {==}
    case S.BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD}:
      +f = T.field(3, (4 + S.lu(lb) : U32))
      +X = L.tbs(xs, taL, taD, Nil{})
      +H0 = Hd.hbits(nl, nd, order, rs, taC, Nil{})
      %Equal.sym(List<&2, Bool>, Hd.hbits(nl, nd, order, rs, taC, L.tbs(xs, taL, taD, r)), B.app(H0, L.tbs(xs, taL, taD, r)), hbits_app(nl, nd, order, rs, taC, L.tbs(xs, taL, taD, r))) : {B.app(f, _) == B.app(B.app(f, Hd.hbits(nl, nd, order, rs, taC, X)), r) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, Hd.hbits(nl, nd, order, rs, taC, X), B.app(H0, X), hbits_app(nl, nd, order, rs, taC, X)) : {B.app(f, B.app(H0, L.tbs(xs, taL, taD, r))) == B.app(B.app(f, _), r) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, L.tbs(xs, taL, taD, r), B.app(X, r), BW.tbs_app(xs, taL, taD, r)) : {B.app(f, B.app(H0, _)) == B.app(B.app(f, B.app(H0, X)), r) : List<&2, Bool>}
      Equal.sym(List<&2, Bool>, B.app(B.app(f, B.app(H0, X)), r), B.app(f, B.app(H0, B.app(X, r))), BP.assoc_r(f, H0, X, r))

def le35(+H: Nat) -> MNat.le(35n, 128n+H):
  MNat.le_trans(35n, 128n, 128n+H, {==}, MNat.le_add_right(128n, H))

def alc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(a, Nat.add(b, c)) : Nat}:
  Equal.sym(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(b, Nat.add(a, c)), MNat.add_left_comm(a, b, c))

# A block covering bytes j to N takes at most 128 bits a byte plus 2^15 + 128.
def blk_le(b: S.Blk, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n32: Nat, +e32: {n32 == 32n : Nat}, +q: Nat, +eq: {Nat.add(6n, 9n) == q : Nat}, +hF: Es.Fwd(S.bxs(b), j, N, s), +hok: S.BlkOk(b, j)) -> MNat.le(Nat.add(sh(7n, j), B.len(S.bbits(b, Nil{}))), Nat.add(sh(7n, N), 128n+Lemmas.pow2(q))):
  match b hok:
    case S.BFix{+xs, +lb} _:
      +J = sh(7n, j)
      +M = sh(7n, N)
      +lT = B.len(L.tbs(xs, S.fxT(), S.fdT(), Nil{}))
      %lfa(3, (2 + S.lu(lb) : U32), L.tbs(xs, S.fxT(), S.fdT(), Nil{}), {==}) : MNat.le(Nat.add(J, _), Nat.add(M, 128n+Lemmas.pow2(q)))
      %alc(J, 3n, lT) : MNat.le(_, Nat.add(M, 128n+Lemmas.pow2(q)))
      +h1 : MNat.le(3n+Nat.add(J, lT), Nat.add(M, 35n)) = (%MNat.add_left_comm(3n, M, 32n) : MNat.le(3n+Nat.add(J, lT), _); MNat.add_le_add_left(Nat.add(J, lT), Nat.add(M, 32n), 3n, tbs_le(xs, j, N, s, S.fxT(), S.fdT(), hF)))
      MNat.le_trans(3n+Nat.add(J, lT), Nat.add(M, 35n), Nat.add(M, 128n+Lemmas.pow2(q)), h1, MNat.add_le_add_left(35n, 128n+Lemmas.pow2(q), M, le35(Lemmas.pow2(q))))
    case S.BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD} Tuple{BP.DynW{+maxC, +ttC, +tsC, +maxL, +ttL, +tsL, +maxD, +ttD, +tsD, +accF, +nF, +prevF, +f1, +f2e, +f2t, +f3, +f4, +f5, +f5n, +f6l, +f6d, +htl, +htd, +nz}, +tok}:
      +J = sh(7n, j)
      +M = sh(7n, N)
      +P15 = Lemmas.pow2(q)
      +X = L.tbs(xs, taL, taD, Nil{})
      +H0 = Hd.hbits(nl, nd, order, rs, taC, Nil{})
      +lT = B.len(X)
      +lH = B.len(H0)
      +RHS = Nat.add(M, 128n+P15)
      %lfa(3, (4 + S.lu(lb) : U32), Hd.hbits(nl, nd, order, rs, taC, X), {==}) : MNat.le(Nat.add(J, _), RHS)
      %Equal.sym(List<&2, Bool>, Hd.hbits(nl, nd, order, rs, taC, X), B.app(H0, X), hbits_app(nl, nd, order, rs, taC, X)) : MNat.le(Nat.add(J, 3n+B.len(_)), RHS)
      %lapp(H0, X) : MNat.le(Nat.add(J, 3n+_), RHS)
      %alc(J, 3n, Nat.add(lH, lT)) : MNat.le(_, RHS)
      %alc(J, lH, lT) : MNat.le(3n+_, RHS)
      +hH : MNat.le(lH, 90n+P15) = header_le(nl, nd, order, rs, taC, n32, e32, q, eq, f1, f4, f3)
      +hT : MNat.le(Nat.add(J, lT), Nat.add(M, 32n)) = tbs_le(xs, j, N, s, taL, taD, hF)
      +h2 : MNat.le(Nat.add(lH, Nat.add(J, lT)), Nat.add(90n+P15, Nat.add(M, 32n))) = MNat.add_le_add(lH, Nat.add(J, lT), 90n+P15, Nat.add(M, 32n), hH, hT)
      +e3 : {Nat.add(90n+P15, Nat.add(M, 32n)) == Nat.add(M, 122n+P15) : Nat} = (
        %alc(90n+P15, M, 32n) : {_ == Nat.add(M, 122n+P15) : Nat}
        %Equal.sym(Nat, Nat.add(90n+P15, 32n), Nat.add(32n, 90n+P15), MNat.add_comm(90n+P15, 32n)) : {Nat.add(M, _) == Nat.add(M, 122n+P15) : Nat}
        {==})
      +h3 : MNat.le(3n+Nat.add(lH, Nat.add(J, lT)), Nat.add(M, 125n+P15)) = (%MNat.add_left_comm(3n, M, 122n+P15) : MNat.le(3n+Nat.add(lH, Nat.add(J, lT)), _); MNat.add_le_add_left(Nat.add(lH, Nat.add(J, lT)), Nat.add(M, 122n+P15), 3n, (%e3 : MNat.le(Nat.add(lH, Nat.add(J, lT)), _); h2)))
      MNat.le_trans(3n+Nat.add(lH, Nat.add(J, lT)), Nat.add(M, 125n+P15), RHS, h3, MNat.add_le_add_left(125n+P15, 128n+P15, M, MNat.add_le_add_right(125n, 128n, P15, {==})))

# A block takes a head step and one step per token and end-of-block; each reads a bit.
def blk_steps(b: S.Blk, +j: Nat, +hok: S.BlkOk(b, j)) -> MNat.le(1n+L.nsteps(S.bxs(b)), B.len(S.bbits(b, Nil{}))):
  match b hok:
    case S.BFix{+xs, +lb} +tok:
      +X = L.tbs(xs, S.fxT(), S.fdT(), Nil{})
      %lfa(3, (2 + S.lu(lb) : U32), X, {==}) : MNat.le(1n+L.nsteps(xs), _)
      MNat.succ_le_succ(L.nsteps(xs), 2n+B.len(X), MNat.le_trans(L.nsteps(xs), B.len(X), 2n+B.len(X), tbs_ge(xs, j, S.fxT(), S.fdT(), tok), MNat.le_add_left(B.len(X), 2n)))
    case S.BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD} Tuple{+dw, +tok}:
      +X = L.tbs(xs, taL, taD, Nil{})
      +HX = Hd.hbits(nl, nd, order, rs, taC, X)
      +hX : MNat.le(B.len(X), B.len(HX)) = (%Equal.sym(List<&2, Bool>, HX, B.app(Hd.hbits(nl, nd, order, rs, taC, Nil{}), X), hbits_app(nl, nd, order, rs, taC, X)) : MNat.le(B.len(X), B.len(_)); len_app_ge(Hd.hbits(nl, nd, order, rs, taC, Nil{}), X))
      %lfa(3, (4 + S.lu(lb) : U32), HX, {==}) : MNat.le(1n+L.nsteps(xs), _)
      MNat.succ_le_succ(L.nsteps(xs), 2n+B.len(HX), MNat.le_trans(L.nsteps(xs), B.len(HX), 2n+B.len(HX), MNat.le_trans(L.nsteps(xs), B.len(X), B.len(HX), tbs_ge(xs, j, taL, taD, tok), hX), MNat.le_add_left(B.len(HX), 2n)))
