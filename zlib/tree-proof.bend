# A packed word tree as a bit list: each word's bits, lowest first, in index order.
import Base
import ./bit-proof.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as BM
import ../bits/array-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def tb(t: Tree.Tree<U32>) -> List<&2, Bool>:
  match t:
    case Tree.Leaf{w}:
      B.ub(w)
    case Tree.Node{x, y}:
      B.app(tb(x), tb(y))

def Sh(+d: Nat, +t: Tree.Tree<U32>) -> Type:
  Bound.shape(d, Packed.as_bits(t))

def cap(+d: Nat) -> Nat:
  Nat.mul(Lemmas.pow2(d), 32n)

def len_tb(d: Nat, +t: Tree.Tree<U32>, sh: Sh(d, t)) -> {B.len(tb(t)) == cap(d) : Nat}:
  match d t:
    case 0n Tree.Leaf{+w}:
      B.len_ub(w)
    case 0n Tree.Node{x, y}:
      match sh:
    case 1n+p Tree.Leaf{w}:
      match sh:
    case 1n++p Tree.Node{+x, +y}:
      (hx, hy) = sh
      +c = cap(p)
      %MNat.double_mul(Lemmas.pow2(p), 32n) : {B.len(B.app(tb(x), tb(y))) == _ : Nat}
      %Equal.sym(Nat, Nat.double(c), Nat.add(c, c), MNat.double_eq_add(c)) : {B.len(B.app(tb(x), tb(y))) == _ : Nat}
      %len_tb(p, x, hx) : {B.len(B.app(tb(x), tb(y))) == Nat.add(_, c) : Nat}
      %len_tb(p, y, hy) : {B.len(B.app(tb(x), tb(y))) == Nat.add(B.len(tb(x)), _) : Nat}
      B.len_app(tb(x), tb(y))

def dp_add_app(+xs: List<&2, Bool>, n: Nat, +ys: List<&2, Bool>) -> {B.dp(Nat.add(B.len(xs), n), B.app(xs, ys)) == B.dp(n, ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      dp_add_app(t, n, ys)

def dp_full(+xs: List<&2, Bool>) -> {B.dp(B.len(xs), xs) == Nil{} : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      dp_full(t)

def dp_app_r(k: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, h: MNat.le(k, B.len(xs))) -> {B.app(B.dp(k, xs), ys) == B.dp(k, B.app(xs, ys)) : List<&2, Bool>}:
  Equal.sym(List<&2, Bool>, B.dp(k, B.app(xs, ys)), B.app(B.dp(k, xs), ys), B.dp_app(k, xs, ys, h))

def lt_le_succ(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> MNat.le(1n+a, b):
  %MNat.is_lt_eq_succ_le(a, b) : {_ == True{} : Bool}
  h

def le_of_lt(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> MNat.le(a, b):
  MNat.le_of_lt(a, b, h)

def half(d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+p:
      Lemmas.pow2(p)

# Word k of a balanced tree heads the bits from 32 k. c: whether k is in the left half.
def read_tb.go(d: Nat, +t: Tree.Tree<U32>, +k: U32, c: Bool, +ec: {Nat.is_lt(U32.to_nat(k), half(d)) == c : Bool}, sh: BM.Shape3(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {B.dp(Nat.mul(U32.to_nat(k), 32n), tb(t)) == B.app(B.ub(Tree.read(U32, t, k)), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(t))) : List<&2, Bool>}:
  match d t c:
    case 0n Tree.Leaf{+w} _:
      +l = B.ub(w)
      %Equal.sym(Nat, U32.to_nat(k), 0n, Bound.lt_one_zero(U32.to_nat(k), hk)) : {B.dp(Nat.mul(_, 32n), l) == B.app(l, B.dp(Nat.mul(1n+_, 32n), l)) : List<&2, Bool>}
      %B.app_nil(l) : {_ == B.app(l, B.dp(32n, l)) : List<&2, Bool>}
      %dp_full(l) : {B.app(l, _) == B.app(l, B.dp(32n, l)) : List<&2, Bool>}
      %B.len_ub(w) : {B.app(l, B.dp(B.len(l), l)) == B.app(l, B.dp(_, l)) : List<&2, Bool>}
      {==}
    case 0n Tree.Node{x, y} _:
      (s1, sr) = sh
      match s1:
    case 1n+p Tree.Leaf{w} _:
      (s1, sr) = sh
      match s1:
    case 1n++p Tree.Node{+x, +y} True{}:
      (sb, sr) = sh
      (s2, s3) = sr
      (hx, hy) = s2
      (hxl, hyl) = s3
      +xx = tb(x)
      +yy = tb(y)
      +kk = U32.to_nat(k)
      +pp = Lemmas.pow2(p)
      +hK : MNat.lt(kk, pp) = ec
      +hd32 : MNat.lt(1n+p, 32n) = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp : MNat.lt(p, 31n) = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +elen = Equal.sym(Nat, B.len(xx), cap(p), len_tb(p, x, hxl))
      +h1 : MNat.le(Nat.mul(kk, 32n), B.len(xx)) = (
        %elen : MNat.le(Nat.mul(kk, 32n), _)
        MNat.mul_le_mul_right(kk, pp, 32n, le_of_lt(kk, pp, hK)))
      +h2 : MNat.le(Nat.mul(1n+kk, 32n), B.len(xx)) = (
        %elen : MNat.le(Nat.mul(1n+kk, 32n), _)
        MNat.mul_le_mul_right(1n+kk, pp, 32n, lt_le_succ(kk, pp, hK)))
      +r = Tree.read(U32, x, k)
      +ih = read_tb.go(p, x, k, Nat.is_lt(kk, half(p)), {==}, BM.triple(p, x, hx), hdp, hK)
      %dp_app_r(Nat.mul(kk, 32n), xx, yy, h1) : {_ == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.mul(1n+kk, 32n), B.app(xx, yy))) : List<&2, Bool>}
      %dp_app_r(Nat.mul(1n+kk, 32n), xx, yy, h2) : {B.app(B.dp(Nat.mul(kk, 32n), xx), yy) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), _) : List<&2, Bool>}
      %Equal.sym(U32, Tree.read(U32, Tree.Node{x, y}, k), r, BM.read_left(p, x, y, k, sb, hd32, hK)) : {B.app(B.dp(Nat.mul(kk, 32n), xx), yy) == B.app(B.ub(_), B.app(B.dp(Nat.mul(1n+kk, 32n), xx), yy)) : List<&2, Bool>}
      %B.app_assoc(B.ub(r), B.dp(Nat.mul(1n+kk, 32n), xx), yy) : {B.app(B.dp(Nat.mul(kk, 32n), xx), yy) == _ : List<&2, Bool>}
      %ih : {B.app(B.dp(Nat.mul(kk, 32n), xx), yy) == B.app(_, yy) : List<&2, Bool>}
      {==}
    case 1n++p Tree.Node{+x, +y} False{}:
      (sb, sr) = sh
      (s2, s3) = sr
      (hxs, hy) = s2
      (hx, hyl) = s3
      +xx = tb(x)
      +yy = tb(y)
      +kk = U32.to_nat(k)
      +pp = Lemmas.pow2(p)
      +hge : MNat.le(pp, kk) = MNat.le_of_not_lt(kk, pp, ec)
      +hd32 : MNat.lt(1n+p, 32n) = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp : MNat.lt(p, 31n) = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +hdp32 : MNat.lt(p, 32n) = MNat.lt_trans(p, 31n, 32n, hdp, {==})
      +exl = len_tb(p, x, hx)
      +big = Bound.size(Bound.zeros(p))
      +ebig : {U32.to_nat(big) == pp : Nat} = Bound.zeros_size_nat(p, hdp32)
      +j = U32.sub(k, big)
      +jj = U32.to_nat(j)
      +ej : {jj == Nat.sub(kk, pp) : Nat} = (
        %ebig : {jj == Nat.sub(kk, _) : Nat}
        Lemmas.u32_sub_nat(k, big, (%Equal.sym(Nat, U32.to_nat(big), pp, ebig) : MNat.le(_, kk); hge)))
      +ek : {Nat.add(pp, jj) == kk : Nat} = (
        %Equal.sym(Nat, jj, Nat.sub(kk, pp), ej) : {Nat.add(pp, _) == kk : Nat}
        MNat.add_sub_of_le(pp, kk, hge))
      +upper : MNat.lt(kk, Nat.double(pp)) = hk
      +hj : MNat.lt(jj, pp) = (
        %Equal.sym(Nat, jj, Nat.sub(kk, pp), ej) : MNat.lt(_, pp)
        Bound.high_lt_half(kk, pp, hge, upper))
      +r = Tree.read(U32, y, j)
      +ih = read_tb.go(p, y, j, Nat.is_lt(jj, half(p)), {==}, BM.triple(p, y, hy), hdp, hj)
      +m0 = Nat.mul(jj, 32n)
      +m1 = Nat.mul(1n+jj, 32n)
      %ek : {B.dp(Nat.mul(_, 32n), B.app(xx, yy)) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.mul(1n+_, 32n), B.app(xx, yy))) : List<&2, Bool>}
      %MNat.add_succ(pp, jj) : {B.dp(Nat.mul(Nat.add(pp, jj), 32n), B.app(xx, yy)) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.mul(_, 32n), B.app(xx, yy))) : List<&2, Bool>}
      %Equal.sym(Nat, Nat.mul(Nat.add(pp, jj), 32n), Nat.add(Nat.mul(pp, 32n), m0), MNat.add_mul(pp, jj, 32n)) : {B.dp(_, B.app(xx, yy)) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.mul(Nat.add(pp, 1n+jj), 32n), B.app(xx, yy))) : List<&2, Bool>}
      %Equal.sym(Nat, Nat.mul(Nat.add(pp, 1n+jj), 32n), Nat.add(Nat.mul(pp, 32n), m1), MNat.add_mul(pp, 1n+jj, 32n)) : {B.dp(Nat.add(Nat.mul(pp, 32n), m0), B.app(xx, yy)) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(_, B.app(xx, yy))) : List<&2, Bool>}
      %exl : {B.dp(Nat.add(_, m0), B.app(xx, yy)) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.add(_, m1), B.app(xx, yy))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(Nat.add(B.len(xx), m0), B.app(xx, yy)), B.dp(m0, yy), dp_add_app(xx, m0, yy)) : {_ == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), B.dp(Nat.add(B.len(xx), m1), B.app(xx, yy))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(Nat.add(B.len(xx), m1), B.app(xx, yy)), B.dp(m1, yy), dp_add_app(xx, m1, yy)) : {B.dp(m0, yy) == B.app(B.ub(Tree.read(U32, Tree.Node{x, y}, k)), _) : List<&2, Bool>}
      %Equal.sym(U32, Tree.read(U32, Tree.Node{x, y}, k), r, BM.read_right(p, x, y, k, sb, hd32, hk, hge)) : {B.dp(m0, yy) == B.app(B.ub(_), B.dp(m1, yy)) : List<&2, Bool>}
      ih

def read_tb(+d: Nat, +t: Tree.Tree<U32>, +k: U32, sh: Sh(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {B.dp(Nat.mul(U32.to_nat(k), 32n), tb(t)) == B.app(B.ub(Tree.read(U32, t, k)), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(t))) : List<&2, Bool>}:
  read_tb.go(d, t, k, Nat.is_lt(U32.to_nat(k), half(d)), {==}, BM.triple(d, t, sh), hd, hk)

# A copyable balance fact: every leaf at depth d.
def bal(d: Nat, t: Tree.Tree<U32>) -> Bool:
  match d t:
    case 0n Tree.Leaf{w}:
      True{}
    case 0n Tree.Node{x, y}:
      False{}
    case 1n+p Tree.Leaf{w}:
      False{}
    case 1n++p Tree.Node{x, y}:
      Bool.and(bal(p, x), bal(p, y))

def Bal(+d: Nat, +t: Tree.Tree<U32>) -> Data:
  {bal(d, t) == True{} : Bool}

def bal_sh(d: Nat, +t: Tree.Tree<U32>, +h: Bal(d, t)) -> Sh(d, t):
  match d t:
    case 0n Tree.Leaf{w}:
      Unit{}
    case 0n Tree.Node{x, y}:
      Empty.absurd(Sh(0n, Tree.Node{x, y}), MNat.internal_false_ne_true(h))
    case 1n+p Tree.Leaf{w}:
      Empty.absurd(Sh(1n+p, Tree.Leaf{w}), MNat.internal_false_ne_true(h))
    case 1n++p Tree.Node{+x, +y}:
      (bal_sh(p, x, BM.and_left(bal(p, x), bal(p, y), h)), bal_sh(p, y, BM.and_right(bal(p, x), bal(p, y), h)))

def sh_bal(d: Nat, +t: Tree.Tree<U32>, s: Sh(d, t)) -> Bal(d, t):
  match d t:
    case 0n Tree.Leaf{w}:
      {==}
    case 0n Tree.Node{x, y}:
      match s:
    case 1n+p Tree.Leaf{w}:
      match s:
    case 1n++p Tree.Node{+x, +y}:
      (hx, hy) = s
      BM.and_true(bal(p, x), bal(p, y), sh_bal(p, x, hx), sh_bal(p, y, hy))

def tk_app_le(k: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, h: MNat.le(k, B.len(xs))) -> {B.tk(k, B.app(xs, ys)) == B.tk(k, xs) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      match xs:
        case Nil{}:
          Empty.absurd({B.tk(1n+i, B.app(Nil{}, ys)) == B.tk(1n+i, Nil{}) : List<&2, Bool>}, B.absurd_le(i, h))
        case Con{+x, +t}:
          %tk_app_le(i, t, ys, h) : {Con{x, B.tk(i, B.app(t, ys))} == Con{x, _} : List<&2, Bool>}
          {==}

def tk_add_app(+xs: List<&2, Bool>, n: Nat, +ys: List<&2, Bool>) -> {B.tk(Nat.add(B.len(xs), n), B.app(xs, ys)) == B.app(xs, B.tk(n, ys)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %tk_add_app(t, n, ys) : {Con{x, B.tk(Nat.add(B.len(t), n), B.app(t, ys))} == Con{x, _} : List<&2, Bool>}
      {==}

# Writing word k replaces the 32 bits from 32 k.
def set_tb.go(d: Nat, +t: Tree.Tree<U32>, +k: U32, +v: U32, c: Bool, +ec: {Nat.is_lt(U32.to_nat(k), half(d)) == c : Bool}, +hb: Bal(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {tb(Packed.set(t, k, v)) == B.app(B.tk(Nat.mul(U32.to_nat(k), 32n), tb(t)), B.app(B.ub(v), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(t)))) : List<&2, Bool>}:
  match d t c:
    case 0n Tree.Leaf{+w} _:
      +l = B.ub(w)
      %Equal.sym(Nat, U32.to_nat(k), 0n, Bound.lt_one_zero(U32.to_nat(k), hk)) : {B.ub(v) == B.app(B.tk(Nat.mul(_, 32n), l), B.app(B.ub(v), B.dp(Nat.mul(1n+_, 32n), l))) : List<&2, Bool>}
      %B.app_nil(B.ub(v)) : {_ == B.app(B.ub(v), B.dp(32n, l)) : List<&2, Bool>}
      %dp_full(l) : {B.app(B.ub(v), _) == B.app(B.ub(v), B.dp(32n, l)) : List<&2, Bool>}
      %B.len_ub(w) : {B.app(B.ub(v), B.dp(B.len(l), l)) == B.app(B.ub(v), B.dp(_, l)) : List<&2, Bool>}
      {==}
    case 0n Tree.Node{x, y} _:
      Empty.absurd({tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(Nat.mul(U32.to_nat(k), 32n), tb(Tree.Node{x, y})), B.app(B.ub(v), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(Tree.Node{x, y})))) : List<&2, Bool>}, MNat.internal_false_ne_true(hb))
    case 1n+p Tree.Leaf{w} _:
      Empty.absurd({tb(Packed.set(Tree.Leaf{w}, k, v)) == B.app(B.tk(Nat.mul(U32.to_nat(k), 32n), tb(Tree.Leaf{w})), B.app(B.ub(v), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(Tree.Leaf{w})))) : List<&2, Bool>}, MNat.internal_false_ne_true(hb))
    case 1n++p Tree.Node{+x, +y} True{}:
      +hx : Bal(p, x) = BM.and_left(bal(p, x), bal(p, y), hb)
      +xx = tb(x)
      +yy = tb(y)
      +kk = U32.to_nat(k)
      +pp = Lemmas.pow2(p)
      +hK : MNat.lt(kk, pp) = ec
      +hd32 : MNat.lt(1n+p, 32n) = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp : MNat.lt(p, 31n) = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +elen = Equal.sym(Nat, B.len(xx), cap(p), len_tb(p, x, bal_sh(p, x, hx)))
      +h1 : MNat.le(Nat.mul(kk, 32n), B.len(xx)) = (
        %elen : MNat.le(Nat.mul(kk, 32n), _)
        MNat.mul_le_mul_right(kk, pp, 32n, le_of_lt(kk, pp, hK)))
      +h2 : MNat.le(Nat.mul(1n+kk, 32n), B.len(xx)) = (
        %elen : MNat.le(Nat.mul(1n+kk, 32n), _)
        MNat.mul_le_mul_right(1n+kk, pp, 32n, lt_le_succ(kk, pp, hK)))
      sp = bal_sh(1n+p, Tree.Node{x, y}, hb)
      sq = bal_sh(1n+p, Tree.Node{x, y}, hb)
      +ih = set_tb.go(p, x, k, v, Nat.is_lt(kk, half(p)), {==}, hx, hdp, hK)
      +a = B.tk(Nat.mul(kk, 32n), xx)
      +m = B.dp(Nat.mul(1n+kk, 32n), xx)
      %Equal.sym(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, v), Tree.Node{Packed.set(x, k, v), y}, BM.set_left(p, x, y, k, v, (sp, sq), hd32, hK)) : {tb(_) == B.app(B.tk(Nat.mul(kk, 32n), B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.mul(1n+kk, 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, tb(Packed.set(x, k, v)), B.app(a, B.app(B.ub(v), m)), ih) : {B.app(_, yy) == B.app(B.tk(Nat.mul(kk, 32n), B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.mul(1n+kk, 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.tk(Nat.mul(kk, 32n), B.app(xx, yy)), a, tk_app_le(Nat.mul(kk, 32n), xx, yy, h1)) : {B.app(B.app(a, B.app(B.ub(v), m)), yy) == B.app(_, B.app(B.ub(v), B.dp(Nat.mul(1n+kk, 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %dp_app_r(Nat.mul(1n+kk, 32n), xx, yy, h2) : {B.app(B.app(a, B.app(B.ub(v), m)), yy) == B.app(a, B.app(B.ub(v), _)) : List<&2, Bool>}
      %B.app_assoc(B.ub(v), m, yy) : {B.app(B.app(a, B.app(B.ub(v), m)), yy) == B.app(a, _) : List<&2, Bool>}
      B.app_assoc(a, B.app(B.ub(v), m), yy)
    case 1n++p Tree.Node{+x, +y} False{}:
      +hy : Bal(p, y) = BM.and_right(bal(p, x), bal(p, y), hb)
      +hx : Bal(p, x) = BM.and_left(bal(p, x), bal(p, y), hb)
      +xx = tb(x)
      +yy = tb(y)
      +kk = U32.to_nat(k)
      +pp = Lemmas.pow2(p)
      +hge : MNat.le(pp, kk) = MNat.le_of_not_lt(kk, pp, ec)
      +hd32 : MNat.lt(1n+p, 32n) = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp : MNat.lt(p, 31n) = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +hdp32 : MNat.lt(p, 32n) = MNat.lt_trans(p, 31n, 32n, hdp, {==})
      +exl = len_tb(p, x, bal_sh(p, x, hx))
      +big = Bound.size(Bound.zeros(p))
      +ebig : {U32.to_nat(big) == pp : Nat} = Bound.zeros_size_nat(p, hdp32)
      +j = U32.sub(k, big)
      +jj = U32.to_nat(j)
      +ej : {jj == Nat.sub(kk, pp) : Nat} = (
        %ebig : {jj == Nat.sub(kk, _) : Nat}
        Lemmas.u32_sub_nat(k, big, (%Equal.sym(Nat, U32.to_nat(big), pp, ebig) : MNat.le(_, kk); hge)))
      +ek : {Nat.add(pp, jj) == kk : Nat} = (
        %Equal.sym(Nat, jj, Nat.sub(kk, pp), ej) : {Nat.add(pp, _) == kk : Nat}
        MNat.add_sub_of_le(pp, kk, hge))
      +upper : MNat.lt(kk, Nat.double(pp)) = hk
      +hj : MNat.lt(jj, pp) = (
        %Equal.sym(Nat, jj, Nat.sub(kk, pp), ej) : MNat.lt(_, pp)
        Bound.high_lt_half(kk, pp, hge, upper))
      sp = bal_sh(1n+p, Tree.Node{x, y}, hb)
      sq = bal_sh(1n+p, Tree.Node{x, y}, hb)
      +ih = set_tb.go(p, y, j, v, Nat.is_lt(jj, half(p)), {==}, hy, hdp, hj)
      +m0 = Nat.mul(jj, 32n)
      +m1 = Nat.mul(1n+jj, 32n)
      %ek : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(Nat.mul(_, 32n), B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.mul(1n+_, 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %MNat.add_succ(pp, jj) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(Nat.mul(Nat.add(pp, jj), 32n), B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.mul(_, 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(Nat, Nat.mul(Nat.add(pp, jj), 32n), Nat.add(Nat.mul(pp, 32n), m0), MNat.add_mul(pp, jj, 32n)) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(_, B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.mul(Nat.add(pp, 1n+jj), 32n), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(Nat, Nat.mul(Nat.add(pp, 1n+jj), 32n), Nat.add(Nat.mul(pp, 32n), m1), MNat.add_mul(pp, 1n+jj, 32n)) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(Nat.add(Nat.mul(pp, 32n), m0), B.app(xx, yy)), B.app(B.ub(v), B.dp(_, B.app(xx, yy)))) : List<&2, Bool>}
      %exl : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.tk(Nat.add(_, m0), B.app(xx, yy)), B.app(B.ub(v), B.dp(Nat.add(_, m1), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.tk(Nat.add(B.len(xx), m0), B.app(xx, yy)), B.app(xx, B.tk(m0, yy)), tk_add_app(xx, m0, yy)) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(_, B.app(B.ub(v), B.dp(Nat.add(B.len(xx), m1), B.app(xx, yy)))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(Nat.add(B.len(xx), m1), B.app(xx, yy)), B.dp(m1, yy), dp_add_app(xx, m1, yy)) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(B.app(xx, B.tk(m0, yy)), B.app(B.ub(v), _)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(xx, B.tk(m0, yy)), B.app(B.ub(v), B.dp(m1, yy))), B.app(xx, B.app(B.tk(m0, yy), B.app(B.ub(v), B.dp(m1, yy)))), B.app_assoc(xx, B.tk(m0, yy), B.app(B.ub(v), B.dp(m1, yy)))) : {tb(Packed.set(Tree.Node{x, y}, k, v)) == _ : List<&2, Bool>}
      %ih : {tb(Packed.set(Tree.Node{x, y}, k, v)) == B.app(xx, _) : List<&2, Bool>}
      %Equal.sym(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, v), Tree.Node{x, Packed.set(y, j, v)}, BM.set_right(p, x, y, k, v, (sp, sq), hd32, hk, hge)) : {tb(_) == B.app(xx, tb(Packed.set(y, j, v))) : List<&2, Bool>}
      {==}

def set_tb(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +v: U32, +hb: Bal(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {tb(Packed.set(t, k, v)) == B.app(B.tk(Nat.mul(U32.to_nat(k), 32n), tb(t)), B.app(B.ub(v), B.dp(Nat.mul(1n+U32.to_nat(k), 32n), tb(t)))) : List<&2, Bool>}:
  set_tb.go(d, t, k, v, Nat.is_lt(U32.to_nat(k), half(d)), {==}, hb, hd, hk)

def bal_set(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +v: U32, +hb: Bal(d, t)) -> Bal(d, Packed.set(t, k, v)):
  sh_bal(d, Packed.set(t, k, v), Packed.set_shape(d, t, k, v, bal_sh(d, t, hb)))

def bal_fresh(d: Nat) -> Bal(d, Packed.fresh(d)):
  match d:
    case 0n:
      {==}
    case 1n++p:
      BM.and_true(bal(p, Packed.fresh(p)), bal(p, Packed.fresh(p)), bal_fresh(p), bal_fresh(p))

def cap_succ(+p: Nat) -> {Nat.add(cap(p), cap(p)) == cap(1n+p) : Nat}:
  %MNat.double_mul(Lemmas.pow2(p), 32n) : {Nat.add(cap(p), cap(p)) == _ : Nat}
  Equal.sym(Nat, Nat.double(cap(p)), Nat.add(cap(p), cap(p)), MNat.double_eq_add(cap(p)))

def tb_fresh(d: Nat) -> {tb(Packed.fresh(d)) == B.pad(cap(d), Nil{}) : List<&2, Bool>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %cap_succ(p) : {B.app(tb(Packed.fresh(p)), tb(Packed.fresh(p))) == B.pad(_, Nil{}) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.pad(Nat.add(cap(p), cap(p)), Nil{}), B.app(B.pad(cap(p), Nil{}), B.pad(cap(p), B.dp(cap(p), Nil{}))), B.pad_add(cap(p), cap(p), Nil{})) : {B.app(tb(Packed.fresh(p)), tb(Packed.fresh(p))) == _ : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(cap(p), Nil{}), Nil{}, B.dp_nil(cap(p))) : {B.app(tb(Packed.fresh(p)), tb(Packed.fresh(p))) == B.app(B.pad(cap(p), Nil{}), B.pad(cap(p), _)) : List<&2, Bool>}
      %tb_fresh(p) : {B.app(tb(Packed.fresh(p)), tb(Packed.fresh(p))) == B.app(_, _) : List<&2, Bool>}
      {==}
