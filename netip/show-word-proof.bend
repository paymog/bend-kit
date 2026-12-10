import Base
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def lo(+w: U32, +k: U32) -> U32:
  U32.and(w, Bits.mask(k))

def hi(+w: U32, +k: U32) -> U32:
  U32.shrn(w, U32.to_nat(k))

def radix(+k: U32) -> U32:
  U32.shln(1, U32.to_nat(k))

def lo.nat(+w: U32, +k: U32) -> {U32.to_nat(lo(w, k)) == Word.to_nat(32n, F.low(32n, U32.to_nat(k), F.word(w))) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), lo(w, k), U32{F.low(32n, U32.to_nat(k), F.word(w))}, F.and_mask_word(w, k))

def split.nat(+w: U32, +k: U32, hk: N.lt(U32.to_nat(k), 32n)) ->
  {Nat.add(Nat.mul(U32.to_nat(hi(w, k)), U32.to_nat(radix(k))), U32.to_nat(lo(w, k))) == U32.to_nat(w) : Nat}:
  +n = U32.to_nat(k)
  +v = F.word(w)
  %Equal.sym(Nat, U32.to_nat(radix(k)), L.pow2(n), F.shln_one_nat(n, hk)) :
    {Nat.add(Nat.mul(U32.to_nat(hi(w, k)), _), U32.to_nat(lo(w, k))) == U32.to_nat(w) : Nat}
  %Equal.sym(Nat, U32.to_nat(hi(w, k)), F.high(32n, n, v), F.shrn_high(n, w)) :
    {Nat.add(Nat.mul(_, L.pow2(n)), U32.to_nat(lo(w, k))) == U32.to_nat(w) : Nat}
  %Equal.sym(Nat, U32.to_nat(lo(w, k)), Word.to_nat(32n, F.low(32n, n, v)), lo.nat(w, k)) :
    {Nat.add(Nat.mul(F.high(32n, n, v), L.pow2(n)), _) == U32.to_nat(w) : Nat}
  Equal.trans(Nat, Nat.add(Nat.mul(F.high(32n, n, v), L.pow2(n)), Word.to_nat(32n, F.low(32n, n, v))), Word.to_nat(32n, v), U32.to_nat(w),
    F.low_high(32n, n, v), F.word_nat(w))

def mul.fit(+a: Nat, +b: Nat, +r: Nat, +v: Nat, +cap: Nat, e: {Nat.add(Nat.mul(a, b), r) == v : Nat}, h: N.lt(v, cap)) -> N.lt(Nat.mul(a, b), cap):
  N.lt_of_le_of_lt(Nat.mul(a, b), v, cap, L.div_mul_add_mod.le(Nat.mul(a, b), r, v, e), h)

def append.nat(+q: U32, +b: U32, +r: U32, +w: U32,
  +e: {Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(b)), U32.to_nat(r)) == U32.to_nat(w) : Nat}) ->
  {U32.add(U32.mul(q, b), r) == w : U32}:
  +m = U32.mul(q, b)
  +p = Nat.mul(U32.to_nat(q), U32.to_nat(b))
  +vn = U32.to_nat(w)
  +rn = U32.to_nat(r)
  +cap = L.pow2(32n)
  +fits = L.u32_to_nat_lt(w)
  +mul = L.u32_mul_nat(q, b, mul.fit(U32.to_nat(q), U32.to_nat(b), rn, vn, cap, e, fits))
  +sum = L.div_mul_add_mod.sum(m, p, rn, vn, mul, e)
  L.u32_to_nat_inj(U32.add(m, r), w, Equal.trans(Nat, U32.to_nat(U32.add(m, r)), Nat.add(U32.to_nat(m), rn), vn,
    L.u32_add_nat(m, r, L.lt_rw(Nat.add(U32.to_nat(m), rn), vn, cap, sum, fits)), sum))

def join(+w: U32, +k: U32, hk: N.lt(U32.to_nat(k), 32n)) -> {U32.add(U32.mul(hi(w, k), radix(k)), lo(w, k)) == w : U32}:
  append.nat(hi(w, k), radix(k), lo(w, k), w, split.nat(w, k, hk))

def upper.fit(+w: U32, +k: U32, +m: Nat, +limit: Nat, +hk: N.lt(U32.to_nat(k), 32n),
  total: {Nat.add(m, U32.to_nat(k)) == limit : Nat}, room: N.lt(U32.to_nat(w), L.pow2(limit))) ->
  N.lt(U32.to_nat(hi(w, k)), L.pow2(m)):
  +n = U32.to_nat(k)
  +q = U32.to_nat(hi(w, k))
  +r = U32.to_nat(lo(w, k))
  +base = U32.to_nat(radix(k))
  +cap = L.pow2(limit)
  +h = mul.fit(q, base, r, U32.to_nat(w), cap, split.nat(w, k, hk), room)
  +bp = F.shln_one_nat(n, hk)
  +whole = Equal.trans(Nat, Nat.mul(L.pow2(m), L.pow2(n)), L.pow2(Nat.add(m, n)), cap,
    Equal.sym(Nat, L.pow2(Nat.add(m, n)), Nat.mul(L.pow2(m), L.pow2(n)), F.pow2_add(m, n)),
    Equal.cong(Nat, Nat, d => L.pow2(d), Nat.add(m, n), limit, total))
  N.lt_of_mul_lt_mul_right(q, L.pow2(m), L.pow2(n),
    (%bp : N.lt(Nat.mul(q, _), Nat.mul(L.pow2(m), L.pow2(n)));
     %Equal.sym(Nat, Nat.mul(L.pow2(m), L.pow2(n)), cap, whole) : N.lt(Nat.mul(q, base), _);
     h))

def upper.fits(+w: U32, +k: U32, +m: Nat, hk: N.lt(U32.to_nat(k), 32n), total: {Nat.add(m, U32.to_nat(k)) == 32n : Nat}) ->
  N.lt(U32.to_nat(hi(w, k)), L.pow2(m)):
  upper.fit(w, k, m, 32n, hk, total, L.u32_to_nat_lt(w))

def hi.zero(+w: U32, +n: Nat, h: N.lt(U32.to_nat(w), L.pow2(n))) -> {U32.shrn(w, n) == 0 : U32}:
  +x = U32.to_nat(w)
  +p = L.pow2(n)
  L.u32_to_nat_inj(U32.shrn(w, n), 0,
    Equal.trans(Nat, U32.to_nat(U32.shrn(w, n)), Nat.div(x, p), 0n, F.shrn_nat(w, n),
      Equal.sym(Nat, 0n, Nat.div(x, p), L.div_unique(p, 0n, x, x, F.pow2_pos(n), h, {==}))))

def lo.shift(+w: U32, +s: Nat, +a: U32, +b: U32, e: {U32.to_nat(b) == Nat.add(s, U32.to_nat(a)) : Nat}) ->
  {lo(U32.shrn(w, s), a) == U32.shrn(lo(w, b), s) : U32}:
  +x = F.word(w)
  %Equal.sym(U32, lo(w, b), U32{F.low(32n, U32.to_nat(b), x)}, F.and_mask_word(w, b)) :
    {lo(U32.shrn(w, s), a) == U32.shrn(_, s) : U32}
  %Equal.sym(U32, U32.shrn(w, s), U32{F.wshr(s, 32n, x)}, F.shrn_word(s, w)) :
    {lo(_, a) == U32.shrn(U32{F.low(32n, U32.to_nat(b), x)}, s) : U32}
  %Equal.sym(U32, lo(U32{F.wshr(s, 32n, x)}, a), U32{F.low(32n, U32.to_nat(a), F.wshr(s, 32n, x))},
    F.and_mask_word(U32{F.wshr(s, 32n, x)}, a)) : {_ == U32.shrn(U32{F.low(32n, U32.to_nat(b), x)}, s) : U32}
  %Equal.sym(U32, U32.shrn(U32{F.low(32n, U32.to_nat(b), x)}, s), U32{F.wshr(s, 32n, F.low(32n, U32.to_nat(b), x))},
    F.shrn_word(s, U32{F.low(32n, U32.to_nat(b), x)})) : {U32{F.low(32n, U32.to_nat(a), F.wshr(s, 32n, x))} == _ : U32}
  %Equal.sym(Nat, U32.to_nat(b), Nat.add(s, U32.to_nat(a)), e) :
    {U32{F.low(32n, U32.to_nat(a), F.wshr(s, 32n, x))} == U32{F.wshr(s, 32n, F.low(32n, _, x))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, F.low(32n, U32.to_nat(a), F.wshr(s, 32n, x)),
    F.wshr(s, 32n, F.low(32n, Nat.add(s, U32.to_nat(a)), x)), F.low_wshr(s, 32n, U32.to_nat(a), x))

def low.nested(+d: Nat, +n: Nat, +k: Nat, +w: Word(d), h: N.le(n, k)) ->
  {F.low(d, n, F.low(d, k, w)) == F.low(d, n, w) : Word(d)}:
  match d n k:
    case 0n _ _:
      {==}
    case 1n+p 0n _:
      {==}
    case 1n+ +p 1n+ +m 0n:
      Empty.absurd({F.low(1n+p, 1n+m, F.low(1n+p, 0n, w)) == F.low(1n+p, 1n+m, w) : Word(1n+p)}, B.false_ne_true()(h))
    case 1n+ +p 1n+ +m 1n+ +l:
      match w:
        case WCon{+b, +t}:
          Equal.cong(Word(p), Word(1n+p), q => WCon{b, q}, F.low(p, m, F.low(p, l, t)), F.low(p, m, t),
            low.nested(p, m, l, t, N.le_of_succ_le_succ(m, l, h)))

def lo.nested(+w: U32, +a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) ->
  {lo(lo(w, b), a) == lo(w, a) : U32}:
  +x = F.word(w)
  +n = U32.to_nat(a)
  +k = U32.to_nat(b)
  %Equal.sym(U32, lo(w, b), U32{F.low(32n, k, x)}, F.and_mask_word(w, b)) : {lo(_, a) == lo(w, a) : U32}
  %Equal.sym(U32, lo(U32{F.low(32n, k, x)}, a), U32{F.low(32n, n, F.low(32n, k, x))}, F.and_mask_word(U32{F.low(32n, k, x)}, a)) :
    {_ == lo(w, a) : U32}
  %Equal.sym(U32, lo(w, a), U32{F.low(32n, n, x)}, F.and_mask_word(w, a)) : {U32{F.low(32n, n, F.low(32n, k, x))} == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, F.low(32n, n, F.low(32n, k, x)), F.low(32n, n, x),
    low.nested(32n, n, k, x, h))
