import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./omap.bend as O
import ./LAWS.bend as L

def below(+n: Nat, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, ok: N.lt(n, limit)) -> N.lt(n, Lemmas.pow2(32n)):
  %Equal.sym(Nat, Lemmas.pow2(32n), limit, width) : N.lt(n, _)
  ok

def add(+a: U32, +b: U32, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, ok: N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Lemmas.u32_add_nat(a, b, below(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit, width, ok))

def mul(+a: U32, +b: U32, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, ok: N.lt(Nat.mul(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat(U32.mul(a, b)) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Lemmas.u32_mul_nat(a, b, below(Nat.mul(U32.to_nat(a), U32.to_nat(b)), limit, width, ok))

def cache_root(-K: Data, -V: Data, +t: O.OMap<K, V>, p: L.omap_cached(K, V, t)) ->
    {1n+U32.to_nat(O.OMap.size(K, V, t)) == L.omap_weight(K, V, t) : Nat}:
  match t:
    case O.OTip{}:
      {==}
    case O.OBin{s, k, v, l, r}:
      L.OCacheParts{root, lo, hi} = p
      root

def inc_weight(+s: U32, +w: Nat, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, e: {1n+U32.to_nat(s) == w : Nat}, ok: N.lt(w, limit)) ->
    {U32.to_nat(U32.add(s, 1)) == w : Nat}:
  +n = U32.to_nat(s)
  +ew = Equal.trans(Nat, Nat.add(n, 1n), 1n+n, w, N.add_comm(n, 1n), e)
  proof : N.lt(Nat.add(n, 1n), limit) = (
    %Equal.sym(Nat, Nat.add(n, 1n), w, ew) : N.lt(_, limit)
    ok)
  %ew : {U32.to_nat(U32.add(s, 1)) == _ : Nat}
  add(s, 1, limit, width, proof)

def mul_by(+coef: U32, +v: U32, +nat: Nat, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, +e: {U32.to_nat(v) == nat : Nat}, ok: N.lt(Nat.mul(U32.to_nat(coef), nat), limit)) ->
    {U32.to_nat(U32.mul(coef, v)) == Nat.mul(U32.to_nat(coef), nat) : Nat}:
  %e : {U32.to_nat(U32.mul(coef, v)) == Nat.mul(U32.to_nat(coef), _) : Nat}
  mul(coef, v, limit, width, (%Equal.sym(Nat, U32.to_nat(v), nat, e) : N.lt(Nat.mul(U32.to_nat(coef), _), limit); ok))

def cmp_weights(+a: U32, +b: U32, +coef: U32, +aw: Nat, +bw: Nat, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat},
    ea: {1n+U32.to_nat(a) == aw : Nat}, eb: {1n+U32.to_nat(b) == bw : Nat}, fa: N.lt(aw, limit), fb: N.lt(bw, limit), fm: N.lt(Nat.mul(U32.to_nat(coef), bw), limit)) ->
    {U32.cmp(U32.add(a, 1), U32.mul(coef, U32.add(b, 1))) == Nat.cmp(aw, Nat.mul(U32.to_nat(coef), bw)) : Cmp}:
  +x = U32.add(a, 1)
  +y = U32.add(b, 1)
  %inc_weight(a, aw, limit, width, ea, fa) : {U32.cmp(x, U32.mul(coef, y)) == Nat.cmp(_, Nat.mul(U32.to_nat(coef), bw)) : Cmp}
  %mul_by(coef, y, bw, limit, width, inc_weight(b, bw, limit, width, eb, fb), fm) :
    {U32.cmp(x, U32.mul(coef, y)) == Nat.cmp(U32.to_nat(x), _) : Cmp}
  Lemmas.u32_cmp_nat(x, U32.mul(coef, y))

def result_bin(+a: U32, +b: U32, +left: Nat, +right: Nat, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat},
    +el: {1n+U32.to_nat(a) == left : Nat}, +er: {1n+U32.to_nat(b) == right : Nat}, fit: N.lt(Nat.add(left, right), limit)) ->
    {1n+U32.to_nat(U32.add(U32.add(1, a), b)) == Nat.add(left, right) : Nat}:
  +x: Nat = 1n+U32.to_nat(a)
  +y = U32.to_nat(b)
  +ttl = Nat.add(x, y)
  +cut : N.lt(1n+ttl, limit) = (
    %N.add_succ(x, y) : N.lt(_, limit)
    %Equal.sym(Nat, x, left, el) : N.lt(Nat.add(_, 1n+y), limit)
    %Equal.sym(Nat, 1n+y, right, er) : N.lt(Nat.add(left, _), limit)
    fit)
  +fit_sum = N.lt_trans(ttl, 1n+ttl, limit, N.lt_succ_self(ttl), cut)
  +first = add(1, a, limit, width, N.lt_of_le_of_lt(x, ttl, limit, N.le_add_right(x, y), fit_sum))
  +sum = add(U32.add(1, a), b, limit, width, (%Equal.sym(Nat, U32.to_nat(U32.add(1, a)), x, first) : N.lt(Nat.add(_, y), limit); fit_sum))
  %Equal.sym(Nat, U32.to_nat(U32.add(U32.add(1, a), b)), Nat.add(U32.to_nat(U32.add(1, a)), y), sum) : {1n+_ == Nat.add(left, right) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.add(1, a)), x, first) : {1n+Nat.add(_, y) == Nat.add(left, right) : Nat}
  %el : {1n+ttl == Nat.add(_, right) : Nat}
  %er : {1n+ttl == Nat.add(x, _) : Nat}
  Equal.sym(Nat, Nat.add(x, 1n+y), 1n+ttl, N.add_succ(x, y))

def bin_cached(-K: Data, -V: Data, +k: K, +v: V, +lo: O.OMap<K, V>, +hi: O.OMap<K, V>, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    +el: L.omap_cached(K, V, lo), +er: L.omap_cached(K, V, hi), fit: N.lt(Nat.add(L.omap_weight(K, V, lo), L.omap_weight(K, V, hi)), limit)) ->
    L.omap_cached(K, V, O.OMap.bin(K, V, k, v, lo, hi)):
  L.OCacheParts{result_bin(O.OMap.size(K, V, lo), O.OMap.size(K, V, hi), L.omap_weight(K, V, lo), L.omap_weight(K, V, hi), limit, width,
    cache_root(K, V, lo, el), cache_root(K, V, hi, er), fit), el, er}
