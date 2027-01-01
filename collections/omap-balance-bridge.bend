import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./omap.bend as O
import ./LAWS.bend as L
import ./omap-weight-words.bend as Words

def W(-K: Data, -V: Data, m: O.OMap<K, V>) -> Nat:
  L.omap_weight(K, V, m)

def Fits(+w: Nat, +limit: Nat) -> Data:
  N.lt(Nat.mul(3n, w), limit)

def fit_below(+w: Nat, +other: Nat, +limit: Nat, h: N.le(w, other), fit: Fits(other, limit)) -> Fits(w, limit):
  N.lt_of_le_of_lt(Nat.mul(3n, w), Nat.mul(3n, other), limit, N.mul_le_mul_left(w, other, 3n, h), fit)

def fits_left(+a: Nat, +b: Nat, +limit: Nat, h: Fits(Nat.add(a, b), limit)) -> Fits(a, limit):
  fit_below(a, Nat.add(a, b), limit, N.le_add_right(a, b), h)

def fits_right(+a: Nat, +b: Nat, +limit: Nat, h: Fits(Nat.add(a, b), limit)) -> Fits(b, limit):
  fit_below(b, Nat.add(a, b), limit, N.le_add_left(b, a), h)

def scale_fits(+c: Nat, +w: Nat, +limit: Nat, e: N.le(c, 3n), h: Fits(w, limit)) -> N.lt(Nat.mul(c, w), limit):
  N.lt_of_le_of_lt(Nat.mul(c, w), Nat.mul(3n, w), limit, N.mul_le_mul_right(c, 3n, w, e), h)

def fits_plain(+w: Nat, +limit: Nat, h: Fits(w, limit)) -> N.lt(w, limit):
  %Equal.sym(Nat, w, Nat.add(w, 0n), Equal.sym(Nat, Nat.add(w, 0n), w, N.add_zero(w))) : N.lt(_, limit)
  scale_fits(1n, w, limit, {==}, h)

def weight_word(-K: Data, -V: Data, t: O.OMap<K, V>) -> U32:
  U32.add(O.OMap.size(K, V, t), 1)

def compare(-K: Data, -V: Data, +a: O.OMap<K, V>, +b: O.OMap<K, V>, +coef: U32, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    ea: L.omap_cached(K, V, a), eb: L.omap_cached(K, V, b), c: N.le(U32.to_nat(coef), 3n), fa: Fits(W(K, V, a), limit), +fb: Fits(W(K, V, b), limit)) ->
    {U32.cmp(weight_word(K, V, a), U32.mul(coef, weight_word(K, V, b))) == Nat.cmp(W(K, V, a), Nat.mul(U32.to_nat(coef), W(K, V, b))) : Cmp}:
  Words.cmp_weights(O.OMap.size(K, V, a), O.OMap.size(K, V, b), coef, W(K, V, a), W(K, V, b), limit, width,
    Words.cache_root(K, V, a, ea), Words.cache_root(K, V, b, eb), fits_plain(W(K, V, a), limit, fa),
    fits_plain(W(K, V, b), limit, fb), scale_fits(U32.to_nat(coef), W(K, V, b), limit, c, fb))

def cmp_bool(pred: Cmp -> Bool, +x: Cmp, +y: Cmp, e: {x == y : Cmp}) -> {pred(x) == pred(y) : Bool}:
  Equal.cong(Cmp, Bool, pred, x, y, e)

def lt2(-K: Data, -V: Data, +a: O.OMap<K, V>, +b: O.OMap<K, V>, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    ea: L.omap_cached(K, V, a), eb: L.omap_cached(K, V, b), fa: Fits(W(K, V, a), limit), fb: Fits(W(K, V, b), limit)) ->
    {U32.is_lt(weight_word(K, V, a), U32.mul(2, weight_word(K, V, b))) == Nat.is_lt(W(K, V, a), Nat.mul(2n, W(K, V, b))) : Bool}:
  cmp_bool(Cmp.is_lt, U32.cmp(weight_word(K, V, a), U32.mul(2, weight_word(K, V, b))), Nat.cmp(W(K, V, a), Nat.mul(2n, W(K, V, b))),
    compare(K, V, a, b, 2, limit, width, ea, eb, {==}, fa, fb))

def gt3(-K: Data, -V: Data, +a: O.OMap<K, V>, +b: O.OMap<K, V>, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    ea: L.omap_cached(K, V, a), eb: L.omap_cached(K, V, b), fa: Fits(W(K, V, a), limit), fb: Fits(W(K, V, b), limit)) ->
    {U32.is_gt(weight_word(K, V, a), U32.mul(3, weight_word(K, V, b))) == Nat.is_gt(W(K, V, a), Nat.mul(3n, W(K, V, b))) : Bool}:
  cmp_bool(Cmp.is_gt, U32.cmp(weight_word(K, V, a), U32.mul(3, weight_word(K, V, b))), Nat.cmp(W(K, V, a), Nat.mul(3n, W(K, V, b))),
    compare(K, V, a, b, 3, limit, width, ea, eb, {==}, fa, fb))

def rot_lo(-K: Data, -V: Data, hi: O.OMap<K, V>, +lo: O.OMap<K, V>, +k: K, +v: V, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    e: L.omap_cached(K, V, hi), +fit: Fits(W(K, V, hi), limit)) -> {O.OMap.rot_lo(K, V, k, v, lo, hi) == L.g_rot_lo(K, V, k, v, lo, hi) : O.OMap<K, V>}:
  match hi:
    case O.OTip{}:
      {==}
    case O.OBin{s, +hk, +hv, +hl, +hh}:
      L.OCacheParts{root, el, er} = e
      +a = W(K, V, hl)
      +b = W(K, V, hh)
      Equal.cong(Bool, O.OMap<K, V>, flag => O.OMap.rot_lo.pick(K, V, flag, k, v, lo, hk, hv, hl, hh),
        U32.is_lt(weight_word(K, V, hl), U32.mul(2, weight_word(K, V, hh))), Nat.is_lt(a, Nat.mul(2n, b)),
        lt2(K, V, hl, hh, limit, width, el, er, fits_left(a, b, limit, fit), fits_right(a, b, limit, fit)))

def rot_hi(-K: Data, -V: Data, lo: O.OMap<K, V>, +hi: O.OMap<K, V>, +k: K, +v: V, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    e: L.omap_cached(K, V, lo), +fit: Fits(W(K, V, lo), limit)) -> {O.OMap.rot_hi(K, V, k, v, lo, hi) == L.g_rot_hi(K, V, k, v, lo, hi) : O.OMap<K, V>}:
  match lo:
    case O.OTip{}:
      {==}
    case O.OBin{s, +lk, +lv, +ll, +lh}:
      L.OCacheParts{root, el, er} = e
      +a = W(K, V, ll)
      +b = W(K, V, lh)
      Equal.cong(Bool, O.OMap<K, V>, flag => O.OMap.rot_hi.pick(K, V, flag, k, v, lk, lv, ll, lh, hi),
        U32.is_lt(weight_word(K, V, lh), U32.mul(2, weight_word(K, V, ll))), Nat.is_lt(b, Nat.mul(2n, a)),
        lt2(K, V, lh, ll, limit, width, er, el, fits_right(a, b, limit, fit), fits_left(a, b, limit, fit)))

def balance_if(-K: Data, -V: Data, high: Bool, low: Bool, +k: K, +v: V, +l: O.OMap<K, V>, +r: O.OMap<K, V>,
    lh: {O.OMap.rot_lo(K, V, k, v, l, r) == L.g_rot_lo(K, V, k, v, l, r) : O.OMap<K, V>},
    rh: {O.OMap.rot_hi(K, V, k, v, l, r) == L.g_rot_hi(K, V, k, v, l, r) : O.OMap<K, V>}) ->
    {O.OMap.balance.if(K, V, high, low, k, v, l, r) == L.g_balance.if(K, V, high, low, k, v, l, r) : O.OMap<K, V>}:
  match high low:
    case True{} _:
      lh
    case False{} True{}:
      rh
    case False{} False{}:
      {==}

def balance(-K: Data, -V: Data, +k: K, +v: V, +l: O.OMap<K, V>, +r: O.OMap<K, V>, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat},
    +lc: L.omap_cached(K, V, l), +rc: L.omap_cached(K, V, r), +fit: Fits(Nat.add(W(K, V, l), W(K, V, r)), limit)) ->
    {O.OMap.balance(K, V, k, v, l, r) == L.g_balance(K, V, k, v, l, r) : O.OMap<K, V>}:
  +a = W(K, V, l)
  +b = W(K, V, r)
  +fa = fits_left(a, b, limit, fit)
  +fb = fits_right(a, b, limit, fit)
  +hi = L.g_heavy_hi(K, V, l, r)
  +lo = L.g_heavy_lo(K, V, l, r)
  +wh = U32.is_gt(weight_word(K, V, r), U32.mul(3, weight_word(K, V, l)))
  +wl = U32.is_gt(weight_word(K, V, l), U32.mul(3, weight_word(K, V, r)))
  %Equal.sym(Bool, wh, hi, gt3(K, V, r, l, limit, width, rc, lc, fb, fa)) :
    {O.OMap.balance.if(K, V, _, wl, k, v, l, r) == L.g_balance(K, V, k, v, l, r) : O.OMap<K, V>}
  %Equal.sym(Bool, wl, lo, gt3(K, V, l, r, limit, width, lc, rc, fa, fb)) :
    {O.OMap.balance.if(K, V, hi, _, k, v, l, r) == L.g_balance(K, V, k, v, l, r) : O.OMap<K, V>}
  balance_if(K, V, hi, lo, k, v, l, r, rot_lo(K, V, r, l, k, v, limit, width, rc, fb), rot_hi(K, V, l, r, k, v, limit, width, lc, fa))

def Rebuild(-K: Data, -V: Data, +t: O.OMap<K, V>, +limit: Nat) -> Type:
  N.lt(W(K, V, t), limit) -> L.omap_cached(K, V, t)

def rebuild(-K: Data, -V: Data, +k: K, +v: V, +l: O.OMap<K, V>, +r: O.OMap<K, V>, +limit: Nat,
    width: {Lemmas.pow2(32n) == limit : Nat}, left: Rebuild(K, V, l, limit), right: Rebuild(K, V, r, limit),
    +fit: N.lt(W(K, V, O.OMap.bin(K, V, k, v, l, r)), limit)) -> L.omap_cached(K, V, O.OMap.bin(K, V, k, v, l, r)):
  +a = W(K, V, l)
  +b = W(K, V, r)
  Words.bin_cached(K, V, k, v, l, r, limit, width,
    left(N.lt_of_le_of_lt(a, Nat.add(a, b), limit, N.le_add_right(a, b), fit)),
    right(N.lt_of_le_of_lt(b, Nat.add(a, b), limit, N.le_add_left(b, a), fit)), fit)

def cached_lo_pick(-K: Data, -V: Data, one: Bool, hl: O.OMap<K, V>, +hh: O.OMap<K, V>, +l: O.OMap<K, V>,
    +k: K, +v: V, +hk: K, +hv: V, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat},
    el: L.omap_cached(K, V, l), ell: L.omap_cached(K, V, hl), elr: L.omap_cached(K, V, hh),
    fit: N.lt(W(K, V, O.OMap.rot_lo.pick(K, V, one, k, v, l, hk, hv, hl, hh)), limit)) ->
    L.omap_cached(K, V, O.OMap.rot_lo.pick(K, V, one, k, v, l, hk, hv, hl, hh)):
  match one hl:
    case True{} +hl:
      rebuild(K, V, hk, hv, O.OMap.bin(K, V, k, v, l, hl), hh, limit, width,
        h => rebuild(K, V, k, v, l, hl, limit, width, z => el, z => ell, h), z => elr, fit)
    case False{} O.OTip{}:
      rebuild(K, V, hk, hv, O.OMap.bin(K, V, k, v, l, O.OTip{}), hh, limit, width,
        h => rebuild(K, V, k, v, l, O.OTip{}, limit, width, z => el, z => Unit{}, h), z => elr, fit)
    case False{} O.OBin{s, mk, mv, +ml, +mh}:
      L.OCacheParts{root, eml, emh} = ell
      rebuild(K, V, mk, mv, O.OMap.bin(K, V, k, v, l, ml), O.OMap.bin(K, V, hk, hv, mh, hh), limit, width,
        h => rebuild(K, V, k, v, l, ml, limit, width, z => el, z => eml, h),
        h => rebuild(K, V, hk, hv, mh, hh, limit, width, z => emh, z => elr, h), fit)

def cached_hi_pick(-K: Data, -V: Data, one: Bool, lh: O.OMap<K, V>, +ll: O.OMap<K, V>, +r: O.OMap<K, V>,
    +k: K, +v: V, +lk: K, +lv: V, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat},
    er: L.omap_cached(K, V, r), ell: L.omap_cached(K, V, ll), elr: L.omap_cached(K, V, lh),
    fit: N.lt(W(K, V, O.OMap.rot_hi.pick(K, V, one, k, v, lk, lv, ll, lh, r)), limit)) ->
    L.omap_cached(K, V, O.OMap.rot_hi.pick(K, V, one, k, v, lk, lv, ll, lh, r)):
  match one lh:
    case True{} +lh:
      rebuild(K, V, lk, lv, ll, O.OMap.bin(K, V, k, v, lh, r), limit, width,
        z => ell, h => rebuild(K, V, k, v, lh, r, limit, width, z => elr, z => er, h), fit)
    case False{} O.OTip{}:
      rebuild(K, V, lk, lv, ll, O.OMap.bin(K, V, k, v, O.OTip{}, r), limit, width,
        z => ell, h => rebuild(K, V, k, v, O.OTip{}, r, limit, width, z => Unit{}, z => er, h), fit)
    case False{} O.OBin{s, mk, mv, +ml, +mh}:
      L.OCacheParts{root, eml, emh} = elr
      rebuild(K, V, mk, mv, O.OMap.bin(K, V, lk, lv, ll, ml), O.OMap.bin(K, V, k, v, mh, r), limit, width,
        h => rebuild(K, V, lk, lv, ll, ml, limit, width, z => ell, z => eml, h),
        h => rebuild(K, V, k, v, mh, r, limit, width, z => emh, z => er, h), fit)

def cached_lo(-K: Data, -V: Data, r: O.OMap<K, V>, +l: O.OMap<K, V>, +k: K, +v: V, +limit: Nat,
    width: {Lemmas.pow2(32n) == limit : Nat}, el: L.omap_cached(K, V, l), er: L.omap_cached(K, V, r),
    fit: N.lt(W(K, V, L.g_rot_lo(K, V, k, v, l, r)), limit)) -> L.omap_cached(K, V, L.g_rot_lo(K, V, k, v, l, r)):
  match r:
    case O.OTip{}:
      Words.bin_cached(K, V, k, v, l, O.OTip{}, limit, width, el, Unit{}, fit)
    case O.OBin{s, hk, hv, +hl, +hh}:
      L.OCacheParts{root, ehl, ehh} = er
      cached_lo_pick(K, V, Nat.is_lt(W(K, V, hl), Nat.mul(2n, W(K, V, hh))), hl, hh, l, k, v, hk, hv, limit, width,
        el, ehl, ehh, fit)

def cached_hi(-K: Data, -V: Data, l: O.OMap<K, V>, +r: O.OMap<K, V>, +k: K, +v: V, +limit: Nat,
    width: {Lemmas.pow2(32n) == limit : Nat}, el: L.omap_cached(K, V, l), er: L.omap_cached(K, V, r),
    fit: N.lt(W(K, V, L.g_rot_hi(K, V, k, v, l, r)), limit)) -> L.omap_cached(K, V, L.g_rot_hi(K, V, k, v, l, r)):
  match l:
    case O.OTip{}:
      Words.bin_cached(K, V, k, v, O.OTip{}, r, limit, width, Unit{}, er, fit)
    case O.OBin{s, lk, lv, +ll, +lh}:
      L.OCacheParts{root, ell, elh} = el
      cached_hi_pick(K, V, Nat.is_lt(W(K, V, lh), Nat.mul(2n, W(K, V, ll))), lh, ll, r, k, v, lk, lv, limit, width,
        er, ell, elh, fit)

def cached_if(-K: Data, -V: Data, high: Bool, low: Bool, +k: K, +v: V, +l: O.OMap<K, V>, +r: O.OMap<K, V>,
    +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, el: L.omap_cached(K, V, l), er: L.omap_cached(K, V, r),
    fit: N.lt(W(K, V, L.g_balance.if(K, V, high, low, k, v, l, r)), limit)) -> L.omap_cached(K, V, L.g_balance.if(K, V, high, low, k, v, l, r)):
  match high low:
    case True{} _:
      cached_lo(K, V, r, l, k, v, limit, width, el, er, fit)
    case False{} True{}:
      cached_hi(K, V, l, r, k, v, limit, width, el, er, fit)
    case False{} False{}:
      Words.bin_cached(K, V, k, v, l, r, limit, width, el, er, fit)

def cached(-K: Data, -V: Data, +k: K, +v: V, +l: O.OMap<K, V>, +r: O.OMap<K, V>, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat},
    el: L.omap_cached(K, V, l), er: L.omap_cached(K, V, r), fit: N.lt(W(K, V, L.g_balance(K, V, k, v, l, r)), limit)) ->
    L.omap_cached(K, V, L.g_balance(K, V, k, v, l, r)):
  cached_if(K, V, L.g_heavy_hi(K, V, l, r), L.g_heavy_lo(K, V, l, r), k, v, l, r, limit, width, el, er, fit)
