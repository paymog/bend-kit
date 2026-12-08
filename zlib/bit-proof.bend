# Bit lists: the bits of a word, lowest first, and the word a bit list spells.
import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import ../bits/bits.bend as LocalBits
import ../bits/field-proof.bend as Field

def len(xs: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, xs)

def app(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  List.append(&2, Bool, xs, ys)

def zs(n: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{False{}, zs(p)}

def tk(n: Nat, xs: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Nil{}
        case Con{h, t}:
          Con{h, tk(p, t)}

def dp(n: Nat, xs: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      xs
    case 1n+p:
      match xs:
        case Nil{}:
          Nil{}
        case Con{h, t}:
          dp(p, t)

# The first n bits of xs, 0 past its end.
def pad(n: Nat, xs: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Con{False{}, pad(p, Nil{})}
        case Con{h, t}:
          Con{h, pad(p, t)}

def wl(n: Nat, w: Word(n)) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Con{b, wl(p, t)}

def ub(v: U32) -> List<&2, Bool>:
  match v:
    case U32{w}:
      wl(32n, w)

# The first n bits of xs as a word, 0 past its end.
def wof(n: Nat, xs: List<&2, Bool>) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Word.zero(1n+p)
        case Con{h, t}:
          WCon{h, wof(p, t)}

def u32of(xs: List<&2, Bool>) -> U32:
  U32{wof(32n, xs)}

def wl_zero(n: Nat) -> {wl(n, Word.zero(n)) == zs(n) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %wl_zero(p) : {Con{False{}, wl(p, Word.zero(p))} == Con{False{}, _} : List<&2, Bool>}
      {==}

def pad_nil(n: Nat) -> {pad(n, Nil{}) == zs(n) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %pad_nil(p) : {Con{False{}, pad(p, Nil{})} == Con{False{}, _} : List<&2, Bool>}
      {==}

def len_wl(n: Nat, w: Word(n)) -> {len(wl(n, w)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %len_wl(p, t) : {1n+len(wl(p, t)) == 1n+_ : Nat}
          {==}

# Reading back a word from its bits, whatever follows.
def wof_wl(n: Nat, +w: Word(n), +ys: List<&2, Bool>) -> {wof(n, app(wl(n, w), ys)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+ +p:
      match w:
        case WCon{+b, +t}:
          %wof_wl(p, t, ys) : {WCon{b, wof(p, app(wl(p, t), ys))} == WCon{b, _} : Word(1n+p)}
          {==}

def wl_wof(n: Nat, +xs: List<&2, Bool>) -> {wl(n, wof(n, xs)) == pad(n, xs) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      match xs:
        case Nil{}:
          %Equal.sym(List<&2, Bool>, wl(p, Word.zero(p)), zs(p), wl_zero(p)) : {Con{False{}, _} == Con{False{}, pad(p, Nil{})} : List<&2, Bool>}
          %Equal.sym(List<&2, Bool>, pad(p, Nil{}), zs(p), pad_nil(p)) : {Con{False{}, zs(p)} == Con{False{}, _} : List<&2, Bool>}
          {==}
        case Con{+h, +t}:
          %wl_wof(p, t) : {Con{h, wl(p, wof(p, t))} == Con{h, _} : List<&2, Bool>}
          {==}

def one(b: Bool) -> List<&2, Bool>:
  Con{b, Nil{}}

def lor(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} _:
      ys
    case Con{x, s} Nil{}:
      Con{x, s}
    case Con{x, s} Con{y, t}:
      Con{Bool.or(x, y), lor(s, t)}

def land(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} _:
      Nil{}
    case Con{x, s} Nil{}:
      Nil{}
    case Con{x, s} Con{y, t}:
      Con{Bool.and(x, y), land(s, t)}

def absurd_le(-i: Nat, h: MNat.le(1n+i, 0n)) -> Empty:
  MNat.internal_false_ne_true(h)

def app_nil(+xs: List<&2, Bool>) -> {app(xs, Nil{}) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %app_nil(t) : {Con{h, app(t, Nil{})} == Con{h, _} : List<&2, Bool>}
      {==}

def app_assoc(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +zz: List<&2, Bool>) -> {app(app(xs, ys), zz) == app(xs, app(ys, zz)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %app_assoc(t, ys, zz) : {Con{h, app(app(t, ys), zz)} == Con{h, _} : List<&2, Bool>}
      {==}

def len_app(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {len(app(xs, ys)) == Nat.add(len(xs), len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %len_app(t, ys) : {1n+len(app(t, ys)) == 1n+_ : Nat}
      {==}

def len_zs(n: Nat) -> {len(zs(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %len_zs(p) : {1n+len(zs(p)) == 1n+_ : Nat}
      {==}

def zs_snoc(n: Nat) -> {app(zs(n), one(False{})) == zs(1n+n) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %zs_snoc(p) : {Con{False{}, app(zs(p), one(False{}))} == Con{False{}, _} : List<&2, Bool>}
      {==}

def zs_add(a: Nat, +b: Nat) -> {app(zs(a), zs(b)) == zs(Nat.add(a, b)) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %zs_add(p, b) : {Con{False{}, app(zs(p), zs(b))} == Con{False{}, _} : List<&2, Bool>}
      {==}

# dp past a prefix it does not exhaust.
def dp_app(k: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, h: MNat.le(k, len(xs))) -> {dp(k, app(xs, ys)) == app(dp(k, xs), ys) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      match xs:
        case Nil{}:
          Empty.absurd({dp(1n+i, app(Nil{}, ys)) == app(dp(1n+i, Nil{}), ys) : List<&2, Bool>}, absurd_le(i, h))
        case Con{x, t}:
          dp_app(i, t, ys, h)

def dp_len(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {dp(len(xs), app(xs, ys)) == ys : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      dp_len(t, ys)

def tk_len(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {tk(len(xs), app(xs, ys)) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %tk_len(t, ys) : {Con{x, tk(len(t), app(t, ys))} == Con{x, _} : List<&2, Bool>}
      {==}

def dp_succ(k: Nat, +xs: List<&2, Bool>) -> {dp(1n, dp(k, xs)) == dp(1n+k, xs) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      match xs:
        case Nil{}:
          {==}
        case Con{x, t}:
          dp_succ(i, t)

def len_dp(k: Nat, +xs: List<&2, Bool>) -> {len(dp(k, xs)) == Nat.sub(len(xs), k) : Nat}:
  match k:
    case 0n:
      match xs:
        case Nil{}:
          {==}
        case Con{x, t}:
          {==}
    case 1n+i:
      match xs:
        case Nil{}:
          {==}
        case Con{x, t}:
          len_dp(i, t)

def wl_or(n: Nat, +a: Word(n), +b: Word(n)) -> {wl(n, Word.or(n, a, b)) == lor(wl(n, a), wl(n, b)) : List<&2, Bool>}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+ +p:
      match a b:
        case WCon{+x, +s} WCon{+y, +t}:
          %wl_or(p, s, t) : {Con{Bool.or(x, y), wl(p, Word.or(p, s, t))} == Con{Bool.or(x, y), _} : List<&2, Bool>}
          {==}

def wl_and(n: Nat, +a: Word(n), +b: Word(n)) -> {wl(n, Word.and(n, a, b)) == land(wl(n, a), wl(n, b)) : List<&2, Bool>}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+ +p:
      match a b:
        case WCon{+x, +s} WCon{+y, +t}:
          %wl_and(p, s, t) : {Con{Bool.and(x, y), wl(p, Word.and(p, s, t))} == Con{Bool.and(x, y), _} : List<&2, Bool>}
          {==}

def wl_pad(p: Nat, +t: Word(p)) -> {wl(1n+p, Word.shr.pad(p, t)) == app(wl(p, t), one(False{})) : List<&2, Bool>}:
  match p:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+ +q:
      match t:
        case WCon{+b, +u}:
          %wl_pad(q, u) : {Con{b, wl(1n+q, Word.shr.pad(q, u))} == Con{b, _} : List<&2, Bool>}
          {==}

def wl_shr(p: Nat, +w: Word(1n+p)) -> {wl(1n+p, Word.shr(1n+p, w)) == app(dp(1n, wl(1n+p, w)), one(False{})) : List<&2, Bool>}:
  match w:
    case WCon{b, +t}:
      wl_pad(p, t)

def wl_shl_put(p: Nat, +c: Bool, +t: Word(p)) -> {wl(p, Word.shl.put(p, c, t)) == tk(p, Con{c, wl(p, t)}) : List<&2, Bool>}:
  match p:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+ +q:
      match t:
        case WCon{+b, +u}:
          %wl_shl_put(q, b, u) : {Con{c, wl(q, Word.shl.put(q, b, u))} == Con{c, _} : List<&2, Bool>}
          {==}

def wl_shl(p: Nat, +w: Word(1n+p)) -> {wl(1n+p, Word.shl(1n+p, w)) == Con{False{}, tk(p, wl(1n+p, w))} : List<&2, Bool>}:
  match w:
    case WCon{+b, +t}:
      %wl_shl_put(p, b, t) : {Con{False{}, wl(p, Word.shl.put(p, b, t))} == Con{False{}, _} : List<&2, Bool>}
      {==}

def ub_or(+a: U32, +b: U32) -> {ub(U32.or(a, b)) == lor(ub(a), ub(b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      wl_or(32n, x, y)

def ub_and(+a: U32, +b: U32) -> {ub(U32.and(a, b)) == land(ub(a), ub(b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      wl_and(32n, x, y)

def ub_shr(+a: U32) -> {ub(U32.shr(a)) == app(dp(1n, ub(a)), one(False{})) : List<&2, Bool>}:
  match a:
    case U32{+x}:
      wl_shr(31n, x)

def ub_shl(+a: U32) -> {ub(U32.shl(a)) == Con{False{}, tk(31n, ub(a))} : List<&2, Bool>}:
  match a:
    case U32{+x}:
      wl_shl(31n, x)

def len_ub(+a: U32) -> {len(ub(a)) == 32n : Nat}:
  match a:
    case U32{+x}:
      len_wl(32n, x)

def u32of_ub(+a: U32) -> {u32of(ub(a)) == a : U32}:
  match a:
    case U32{+x}:
      %app_nil(wl(32n, x)) : {U32{wof(32n, _)} == U32{x} : U32}
      Equal.cong(Word(32n), U32, w => U32{w}, wof(32n, app(wl(32n, x), Nil{})), x, wof_wl(32n, x, Nil{}))

def le_one_sub(j: Nat, n: Nat, h: MNat.le(1n+j, n)) -> MNat.le(1n, Nat.sub(n, j)):
  match j n:
    case 0n 0n:
      Empty.absurd(MNat.le(1n, Nat.sub(0n, 0n)), absurd_le(0n, h))
    case 0n 1n+m:
      h
    case 1n+i 0n:
      Empty.absurd(MNat.le(1n, Nat.sub(0n, 1n+i)), absurd_le(1n+i, h))
    case 1n+i 1n+m:
      le_one_sub(i, m, h)

def le_sub_mono(j: Nat, n: Nat) -> MNat.le(Nat.sub(n, j), Nat.sub(1n+n, j)):
  match j n:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      MNat.le_succ(m)
    case 1n+i 0n:
      {==}
    case 1n+i 1n+m:
      le_sub_mono(i, m)

def tk_full(+xs: List<&2, Bool>) -> {tk(len(xs), xs) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %tk_full(t) : {Con{x, tk(len(t), t)} == Con{x, _} : List<&2, Bool>}
      {==}

def tk_tk(a: Nat, b: Nat, +xs: List<&2, Bool>, h: MNat.le(a, b)) -> {tk(a, tk(b, xs)) == tk(a, xs) : List<&2, Bool>}:
  match a b:
    case 0n _:
      {==}
    case 1n+i 0n:
      Empty.absurd({tk(1n+i, tk(0n, xs)) == tk(1n+i, xs) : List<&2, Bool>}, absurd_le(i, h))
    case 1n+i 1n+m:
      match xs:
        case Nil{}:
          {==}
        case Con{+x, +t}:
          %tk_tk(i, m, t, h) : {Con{x, tk(i, tk(m, t))} == Con{x, _} : List<&2, Bool>}
          {==}

def tk_app_zs(j: Nat, m: Nat, +ys: List<&2, Bool>, h: MNat.le(j, m)) -> {tk(m, app(zs(j), ys)) == app(zs(j), tk(Nat.sub(m, j), ys)) : List<&2, Bool>}:
  match j m:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+i 0n:
      Empty.absurd({tk(0n, app(zs(1n+i), ys)) == app(zs(1n+i), tk(Nat.sub(0n, 1n+i), ys)) : List<&2, Bool>}, absurd_le(i, h))
    case 1n+i 1n+q:
      %tk_app_zs(i, q, ys, h) : {Con{False{}, tk(q, app(zs(i), ys))} == Con{False{}, _} : List<&2, Bool>}
      {==}

# ub(v >> k): the bits from k on, then k zeros.
def ub_shrn(+v: U32, k: Nat, +h: MNat.le(k, 32n)) -> {ub(U32.shrn(v, k)) == app(dp(k, ub(v)), zs(k)) : List<&2, Bool>}:
  match k:
    case 0n:
      Equal.sym(List<&2, Bool>, app(ub(v), Nil{}), ub(v), app_nil(ub(v)))
    case 1n+ +j:
      +x = U32.shrn(v, j)
      +l = ub(v)
      +hj : MNat.le(j, 32n) = MNat.le_trans(j, 1n+j, 32n, MNat.le_succ(j), h)
      +ih = ub_shrn(v, j, hj)
      +hl : MNat.le(1n, len(dp(j, l))) = (
        %Equal.sym(Nat, len(dp(j, l)), Nat.sub(len(l), j), len_dp(j, l)) : MNat.le(1n, _)
        %Equal.sym(Nat, len(l), 32n, len_ub(v)) : MNat.le(1n, Nat.sub(_, j))
        le_one_sub(j, 32n, h))
      +y = dp(1n, dp(j, l))
      %zs_snoc(j) : {ub(U32.shr(x)) == app(dp(1n+j, l), _) : List<&2, Bool>}
      %dp_succ(j, l) : {ub(U32.shr(x)) == app(_, app(zs(j), one(False{}))) : List<&2, Bool>}
      %app_assoc(y, zs(j), one(False{})) : {ub(U32.shr(x)) == _ : List<&2, Bool>}
      %dp_app(1n, dp(j, l), zs(j), hl) : {ub(U32.shr(x)) == app(_, one(False{})) : List<&2, Bool>}
      %ih : {ub(U32.shr(x)) == app(dp(1n, _), one(False{})) : List<&2, Bool>}
      ub_shr(x)

# ub(v << k): k zeros, then the low 32 - k bits.
def ub_shln(+v: U32, k: Nat, +h: MNat.le(k, 32n)) -> {ub(U32.shln(v, k)) == app(zs(k), tk(Nat.sub(32n, k), ub(v))) : List<&2, Bool>}:
  match k:
    case 0n:
      +l = ub(v)
      %len_ub(v) : {l == tk(_, l) : List<&2, Bool>}
      Equal.sym(List<&2, Bool>, tk(len(l), l), l, tk_full(l))
    case 1n+ +j:
      +x = U32.shln(v, j)
      +l = ub(v)
      +hj : MNat.le(j, 32n) = MNat.le_trans(j, 1n+j, 32n, MNat.le_succ(j), h)
      +ih = ub_shln(v, j, hj)
      %tk_tk(Nat.sub(31n, j), Nat.sub(32n, j), l, le_sub_mono(j, 31n)) : {ub(U32.shl(x)) == Con{False{}, app(zs(j), _)} : List<&2, Bool>}
      %tk_app_zs(j, 31n, tk(Nat.sub(32n, j), l), h) : {ub(U32.shl(x)) == Con{False{}, _} : List<&2, Bool>}
      %ih : {ub(U32.shl(x)) == Con{False{}, tk(31n, _)} : List<&2, Bool>}
      ub_shl(x)

def or_false(+x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def lor_zs(+ys: List<&2, Bool>) -> {lor(zs(len(ys)), ys) == ys : List<&2, Bool>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      %lor_zs(t) : {Con{y, lor(zs(len(t)), t)} == Con{y, _} : List<&2, Bool>}
      {==}

# Two words with disjoint ones join into their bits in order.
def lor_split(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {lor(app(xs, zs(len(ys))), app(zs(len(xs)), ys)) == app(xs, ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      lor_zs(ys)
    case Con{+x, +t}:
      %Equal.sym(Bool, Bool.or(x, False{}), x, or_false(x)) : {Con{_, lor(app(t, zs(len(ys))), app(zs(len(t)), ys))} == Con{x, app(t, ys)} : List<&2, Bool>}
      %lor_split(t, ys) : {Con{x, lor(app(t, zs(len(ys))), app(zs(len(t)), ys))} == Con{x, _} : List<&2, Bool>}
      {==}

def len_tk(k: Nat, +xs: List<&2, Bool>, h: MNat.le(k, len(xs))) -> {len(tk(k, xs)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+i:
      match xs:
        case Nil{}:
          Empty.absurd({len(tk(1n+i, Nil{})) == 1n+i : Nat}, absurd_le(i, h))
        case Con{x, +t}:
          %len_tk(i, t, h) : {1n+len(tk(i, t)) == 1n+_ : Nat}
          {==}

def sub_sub(s: Nat, n: Nat, h: MNat.le(s, n)) -> {Nat.sub(n, Nat.sub(n, s)) == s : Nat}:
  match s n:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      MNat.sub_self(1n+m)
    case 1n+i 0n:
      Empty.absurd({Nat.sub(0n, Nat.sub(0n, 1n+i)) == 1n+i : Nat}, absurd_le(i, h))
    case 1n+ +i 1n+ +m:
      %Equal.sym(Nat, Nat.sub(1n+m, Nat.sub(m, i)), 1n+Nat.sub(m, Nat.sub(m, i)), MNat.succ_sub(m, Nat.sub(m, i), MNat.sub_le(m, i))) : {_ == 1n+i : Nat}
      %sub_sub(i, m, h) : {1n+Nat.sub(m, Nat.sub(m, i)) == 1n+_ : Nat}
      {==}

def sub_le32(s: Nat) -> MNat.le(Nat.sub(32n, s), 32n):
  MNat.sub_le(32n, s)

# The LSB-first window: bits of lo from s, then the low s bits of hi.
def window(+lo: U32, +hi: U32, +s: Nat, +h: MNat.le(s, 32n)) -> {ub(U32.or(U32.shrn(lo, s), U32.shln(hi, Nat.sub(32n, s)))) == app(dp(s, ub(lo)), tk(s, ub(hi))) : List<&2, Bool>}:
  +l = ub(lo)
  +hh = ub(hi)
  +x = dp(s, l)
  +y = tk(s, hh)
  +sr = U32.shrn(lo, s)
  +sl = U32.shln(hi, Nat.sub(32n, s))
  +ex : {len(x) == Nat.sub(32n, s) : Nat} = (
    %len_ub(lo) : {len(x) == Nat.sub(_, s) : Nat}
    len_dp(s, l))
  +ey : {len(y) == s : Nat} = len_tk(s, hh, (%Equal.sym(Nat, len(hh), 32n, len_ub(hi)) : MNat.le(s, _); h))
  %Equal.sym(List<&2, Bool>, ub(U32.or(sr, sl)), lor(ub(sr), ub(sl)), ub_or(sr, sl)) : {_ == app(x, y) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, ub(sr), app(x, zs(s)), ub_shrn(lo, s, h)) : {lor(_, ub(sl)) == app(x, y) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, ub(sl), app(zs(Nat.sub(32n, s)), tk(Nat.sub(32n, Nat.sub(32n, s)), hh)), ub_shln(hi, Nat.sub(32n, s), sub_le32(s))) : {lor(app(x, zs(s)), _) == app(x, y) : List<&2, Bool>}
  %Equal.sym(Nat, Nat.sub(32n, Nat.sub(32n, s)), s, sub_sub(s, 32n, h)) : {lor(app(x, zs(s)), app(zs(Nat.sub(32n, s)), tk(_, hh))) == app(x, y) : List<&2, Bool>}
  %ey : {lor(app(x, zs(_)), app(zs(Nat.sub(32n, s)), y)) == app(x, y) : List<&2, Bool>}
  %ex : {lor(app(x, zs(len(y))), app(zs(_), y)) == app(x, y) : List<&2, Bool>}
  lor_split(x, y)

def ones(n: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{True{}, ones(p)}

def wl_low_mask(d: Nat, k: Nat) -> {wl(d, Field.low_mask(d, k)) == pad(d, ones(k)) : List<&2, Bool>}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match k:
        case 0n:
          %Equal.sym(List<&2, Bool>, wl(p, Word.zero(p)), zs(p), wl_zero(p)) : {Con{False{}, _} == Con{False{}, pad(p, Nil{})} : List<&2, Bool>}
          %Equal.sym(List<&2, Bool>, pad(p, Nil{}), zs(p), pad_nil(p)) : {Con{False{}, zs(p)} == Con{False{}, _} : List<&2, Bool>}
          {==}
        case 1n+q:
          %wl_low_mask(p, q) : {Con{True{}, wl(p, Field.low_mask(p, q))} == Con{True{}, _} : List<&2, Bool>}
          {==}

def and_true(+x: Bool) -> {Bool.and(x, True{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def and_false(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def land_zs(+xs: List<&2, Bool>) -> {land(xs, zs(len(xs))) == zs(len(xs)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, Bool.and(x, False{}), False{}, and_false(x)) : {Con{_, land(t, zs(len(t)))} == Con{False{}, zs(len(t))} : List<&2, Bool>}
      %land_zs(t) : {Con{False{}, land(t, zs(len(t)))} == Con{False{}, _} : List<&2, Bool>}
      {==}

# Masking keeps the first k bits.
def land_mask(+xs: List<&2, Bool>, k: Nat) -> {land(xs, pad(len(xs), ones(k))) == pad(len(xs), tk(k, xs)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match k:
        case 0n:
          %Equal.sym(List<&2, Bool>, pad(len(t), Nil{}), zs(len(t)), pad_nil(len(t))) : {Con{Bool.and(x, False{}), land(t, _)} == Con{False{}, _} : List<&2, Bool>}
          %Equal.sym(Bool, Bool.and(x, False{}), False{}, and_false(x)) : {Con{_, land(t, zs(len(t)))} == Con{False{}, zs(len(t))} : List<&2, Bool>}
          %land_zs(t) : {Con{False{}, land(t, zs(len(t)))} == Con{False{}, _} : List<&2, Bool>}
          {==}
        case 1n+q:
          %Equal.sym(Bool, Bool.and(x, True{}), x, and_true(x)) : {Con{_, land(t, pad(len(t), ones(q)))} == Con{x, pad(len(t), tk(q, t))} : List<&2, Bool>}
          %land_mask(t, q) : {Con{x, land(t, pad(len(t), ones(q)))} == Con{x, _} : List<&2, Bool>}
          {==}

def mask_hub(+n: U32) -> {Bits.mask(n) == LocalBits.mask(n) : U32}:
  {==}

def ub_mask(+n: U32) -> {ub(Bits.mask(n)) == pad(32n, ones(U32.to_nat(n))) : List<&2, Bool>}:
  %mask_hub(n) : {ub(_) == pad(32n, ones(U32.to_nat(n))) : List<&2, Bool>}
  %Equal.sym(U32, LocalBits.mask(n), U32{Field.low_mask(32n, U32.to_nat(n))}, Field.mask_word(n)) : {ub(_) == pad(32n, ones(U32.to_nat(n))) : List<&2, Bool>}
  wl_low_mask(32n, U32.to_nat(n))

def ub_inj(+a: U32, +b: U32, e: {ub(a) == ub(b) : List<&2, Bool>}) -> {a == b : U32}:
  %u32of_ub(a) : {_ == b : U32}
  %u32of_ub(b) : {u32of(ub(a)) == _ : U32}
  Equal.cong(List<&2, Bool>, U32, u32of, ub(a), ub(b), e)

def ub_u32of(+xs: List<&2, Bool>) -> {ub(u32of(xs)) == pad(32n, xs) : List<&2, Bool>}:
  wl_wof(32n, xs)

# An LSB-first field: the first n bits of w.
def field(+n: U32, +w: U32) -> {Bits.field(False{}, n, w) == u32of(tk(U32.to_nat(n), ub(w))) : U32}:
  +k = U32.to_nat(n)
  +l = ub(w)
  ub_inj(U32.and(w, Bits.mask(n)), u32of(tk(k, l)), (
    %Equal.sym(List<&2, Bool>, ub(u32of(tk(k, l))), pad(32n, tk(k, l)), ub_u32of(tk(k, l))) : {ub(U32.and(w, Bits.mask(n))) == _ : List<&2, Bool>}
    %len_ub(w) : {ub(U32.and(w, Bits.mask(n))) == pad(_, tk(k, l)) : List<&2, Bool>}
    %land_mask(l, k) : {ub(U32.and(w, Bits.mask(n))) == _ : List<&2, Bool>}
    %Equal.sym(Nat, len(l), 32n, len_ub(w)) : {ub(U32.and(w, Bits.mask(n))) == land(l, pad(_, ones(k))) : List<&2, Bool>}
    %ub_mask(n) : {ub(U32.and(w, Bits.mask(n))) == land(l, _) : List<&2, Bool>}
    ub_and(w, Bits.mask(n))))
