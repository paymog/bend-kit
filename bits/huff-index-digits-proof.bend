import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-prefix-width-proof.bend as Prefix

def low(+v: U32, +k: U32) -> U32:
  U32.and(v, B.mask(k))

def high(+v: U32, +k: U32) -> U32:
  U32.shrn(v, U32.to_nat(k))

def low_nat(+v: U32, +k: U32) -> {U32.to_nat(low(v, k)) == Word.to_nat(32n, F.low(32n, U32.to_nat(k), F.word(v))) : Nat}:
  Equal.cong(U32, Nat, U32.to_nat, low(v, k), U32{F.low(32n, U32.to_nat(k), F.word(v))}, F.and_mask_word(v, k))

def divide(+v: U32, +k: U32) -> {Nat.add(Nat.mul(U32.to_nat(high(v, k)), L.pow2(U32.to_nat(k))), U32.to_nat(low(v, k))) == U32.to_nat(v) : Nat}:
  +d = U32.to_nat(k)
  +w = F.word(v)
  +q = F.high(32n, d, w)
  +r = Word.to_nat(32n, F.low(32n, d, w))
  %Equal.sym(Nat, U32.to_nat(high(v, k)), q, F.shrn_high(d, v)) : {Nat.add(Nat.mul(_, L.pow2(d)), U32.to_nat(low(v, k))) == U32.to_nat(v) : Nat}
  %Equal.sym(Nat, U32.to_nat(low(v, k)), r, low_nat(v, k)) : {Nat.add(Nat.mul(q, L.pow2(d)), _) == U32.to_nat(v) : Nat}
  Equal.trans(Nat, Nat.add(Nat.mul(q, L.pow2(d)), r), Word.to_nat(32n, w), U32.to_nat(v), F.low_high(32n, d, w), F.word_nat(v))

def high_fits(+v: U32, +k: U32, +width: U32, le: N.le(U32.to_nat(k), U32.to_nat(width)), fit: N.lt(U32.to_nat(v), L.pow2(U32.to_nat(width)))) ->
    N.lt(U32.to_nat(high(v, k)), L.pow2(U32.to_nat(U32.sub(width, k)))):
  +a = U32.to_nat(k)
  +b = U32.to_nat(U32.sub(width, k))
  +e = Equal.trans(Nat, Nat.add(b, a), Nat.add(a, b), U32.to_nat(width), N.add_comm(b, a), Prefix.split_width(k, width, le))
  Prefix.high(v, a, b, (%Equal.sym(Nat, Nat.add(b, a), U32.to_nat(width), e) : N.lt(U32.to_nat(v), L.pow2(_)); fit))

def low_under(+d: Nat, +a: Nat, +b: Nat, w: Word(d), le: N.le(a, b)) -> {F.low(d, a, F.low(d, b, w)) == F.low(d, a, w) : Word(d)}:
  match d a b w:
    case 0n _ _ WNil{}: {==}
    case 1n+ +p 0n _ WCon{x, t}: {==}
    case 1n+ +p 1n+q 0n WCon{+x, +t}:
      Empty.absurd({F.low(1n+p, 1n+q, F.low(1n+p, 0n, WCon{x, t})) == F.low(1n+p, 1n+q, WCon{x, t}) : Word(1n+p)}, N.internal_false_ne_true(le))
    case 1n+ +p 1n+ +q 1n+ +r WCon{+x, +t}:
      Equal.cong(Word(p), Word(1n+p), a => WCon{x, a}, F.low(p, q, F.low(p, r, t)), F.low(p, q, t), low_under(p, q, r, t, le))

def low_prefix(+v: U32, +a: U32, +b: U32, le: N.le(U32.to_nat(a), U32.to_nat(b))) -> {low(low(v, b), a) == low(v, a) : U32}:
  +i = U32.to_nat(a)
  +j = U32.to_nat(b)
  +w = F.word(v)
  %Equal.sym(U32, low(v, b), U32{F.low(32n, j, w)}, F.and_mask_word(v, b)) : {low(_, a) == low(v, a) : U32}
  %Equal.sym(U32, low(U32{F.low(32n, j, w)}, a), U32{F.low(32n, i, F.low(32n, j, w))}, F.and_mask_word(U32{F.low(32n, j, w)}, a)) :
    {_ == low(v, a) : U32}
  %Equal.sym(U32, low(v, a), U32{F.low(32n, i, w)}, F.and_mask_word(v, a)) : {U32{F.low(32n, i, F.low(32n, j, w))} == _ : U32}
  Equal.cong(Word(32n), U32, z => U32{z}, F.low(32n, i, F.low(32n, j, w)), F.low(32n, i, w), low_under(32n, i, j, w, le))

def shr_add(a: Nat, +b: Nat, +v: U32) -> {U32.shrn(v, Nat.add(a, b)) == U32.shrn(U32.shrn(v, a), b) : U32}:
  match a:
    case 0n:
      match v:
        case U32{w}: {==}
    case 1n+ +p:
      %Equal.sym(U32, U32.shrn(v, 1n+Nat.add(p, b)), U32.shrn(U32.shr(v), Nat.add(p, b)), F.shrn_step(Nat.add(p, b), v)) :
        {_ == U32.shrn(U32.shrn(v, 1n+p), b) : U32}
      %Equal.sym(U32, U32.shrn(v, 1n+p), U32.shrn(U32.shr(v), p), F.shrn_step(p, v)) :
        {U32.shrn(U32.shr(v), Nat.add(p, b)) == U32.shrn(_, b) : U32}
      shr_add(p, b, U32.shr(v))

def add_fit(+stable: Nat, +a: Nat, +b: Nat, +width: Nat, +ceiling: Nat,
    ab: {Nat.add(a, b) == width : Nat}, wide: {Nat.add(stable, width) == ceiling : Nat}) -> {Nat.add(Nat.add(stable, a), b) == ceiling : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(stable, a), b), Nat.add(stable, Nat.add(a, b)), N.add_assoc(stable, a, b)) : {_ == ceiling : Nat}
  %Equal.sym(Nat, Nat.add(a, b), width, ab) : {Nat.add(stable, _) == ceiling : Nat}
  wide

def msb_width(+a: U32, +b: U32, +le: N.le(U32.to_nat(a), U32.to_nat(b)), +fit: N.le(U32.to_nat(b), 32n)) ->
    {Nat.add(U32.to_nat(U32.sub(32, b)), U32.to_nat(U32.sub(b, a))) == U32.to_nat(U32.sub(32, a)) : Nat}:
  +aa = U32.to_nat(a)
  +bb = U32.to_nat(b)
  +h = U32.to_nat(U32.sub(32, b))
  +m = U32.to_nat(U32.sub(b, a))
  +g = U32.to_nat(U32.sub(32, a))
  +afit = N.le_trans(aa, bb, 32n, le, fit)
  mid : {Nat.add(m, aa) == bb : Nat} = Equal.trans(Nat, Nat.add(m, aa), Nat.add(aa, m), bb, N.add_comm(m, aa), Prefix.split_width(a, b, le))
  top : {Nat.add(h, bb) == 32n : Nat} = Equal.trans(Nat, Nat.add(h, bb), Nat.add(bb, h), 32n, N.add_comm(h, bb), F.complement_sum(b, fit))
  base : {Nat.add(g, aa) == 32n : Nat} = Equal.trans(Nat, Nat.add(g, aa), Nat.add(aa, g), 32n, N.add_comm(g, aa), F.complement_sum(a, afit))
  N.add_right_cancel(Nat.add(h, m), aa, g,
    Equal.trans(Nat, Nat.add(Nat.add(h, m), aa), 32n, Nat.add(g, aa), add_fit(h, m, aa, bb, 32n, mid, top),
      Equal.sym(Nat, Nat.add(g, aa), 32n, base)))

def high_prefix(+v: U32, +a: U32, +b: U32, le: N.le(U32.to_nat(a), U32.to_nat(b)), fit: N.le(U32.to_nat(b), 32n)) ->
    {high(B.field(True{}, b, v), U32.sub(b, a)) == B.field(True{}, a, v) : U32}:
  +h = U32.to_nat(U32.sub(32, b))
  +m = U32.to_nat(U32.sub(b, a))
  +g = U32.to_nat(U32.sub(32, a))
  %msb_width(a, b, le, fit) : {U32.shrn(U32.shrn(v, h), m) == U32.shrn(v, _) : U32}
  Equal.sym(U32, U32.shrn(v, Nat.add(h, m)), U32.shrn(U32.shrn(v, h), m), shr_add(h, m, v))

def slice(+v: U32, +drop: U32, +keep: U32, +total: U32,
    width: {Nat.add(U32.to_nat(drop), U32.to_nat(keep)) == U32.to_nat(total) : Nat}) -> {low(high(v, drop), keep) == high(low(v, total), drop) : U32}:
  +a = U32.to_nat(drop)
  +b = U32.to_nat(keep)
  +n = U32.to_nat(total)
  +w = F.word(v)
  +lo = F.low(32n, n, w)
  +hi = F.wshr(a, 32n, w)
  %Equal.sym(U32, high(v, drop), U32{hi}, F.shrn_word(a, v)) : {low(_, keep) == high(low(v, total), drop) : U32}
  %Equal.sym(U32, low(v, total), U32{lo}, F.and_mask_word(v, total)) : {low(U32{hi}, keep) == high(_, drop) : U32}
  %Equal.sym(U32, low(U32{hi}, keep), U32{F.low(32n, b, hi)}, F.and_mask_word(U32{hi}, keep)) : {_ == high(U32{lo}, drop) : U32}
  %Equal.sym(U32, high(U32{lo}, drop), U32{F.wshr(a, 32n, lo)}, F.shrn_word(a, U32{lo})) : {U32{F.low(32n, b, hi)} == _ : U32}
  %width : {U32{F.low(32n, b, hi)} == U32{F.wshr(a, 32n, F.low(32n, _, w))} : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, F.low(32n, b, hi), F.wshr(a, 32n, F.low(32n, Nat.add(a, b), w)), F.low_wshr(a, 32n, b, w))
