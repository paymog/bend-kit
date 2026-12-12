import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F
import ./writer-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-writer-prefix-frame-proof.bend as Prefix

def shl_add(+a: Nat, +b: Nat, +d: Nat, +w: Word(d)) ->
    {F.wshl(a, d, F.wshl(b, d, w)) == F.wshl(Nat.add(a, b), d, w) : Word(d)}:
  match a:
    case 0n: {==}
    case 1n+ +k:
      Equal.cong(Word(d), Word(d), x => Word.shl(d, x),
        F.wshl(k, d, F.wshl(b, d, w)), F.wshl(Nat.add(k, b), d, w), shl_add(k, b, d, w))

def left_field(+n: U32, +g: Nat, +c: Nat, +old: U32, +v: U32, fit: N.le(U32.to_nat(n), Nat.add(g, c))) ->
    {B.field(False{}, n, U32.or(old, U32.shln(U32.shln(v, c), g))) == B.field(False{}, n, old) : U32}:
  +new = U32.shln(U32.shln(v, c), g)
  +all = U32.or(old, new)
  +k = U32.to_nat(n)
  +a = F.word(old)
  %Equal.sym(U32, B.field(False{}, n, all), U32{F.low(32n, k, F.word(all))}, F.and_mask_word(all, n)) : {_ == B.field(False{}, n, old) : U32}
  %Equal.sym(U32, B.field(False{}, n, old), U32{F.low(32n, k, a)}, F.and_mask_word(old, n)) : {U32{F.low(32n, k, F.word(all))} == _ : U32}
  %Equal.sym(Word(32n), F.word(all), Word.or(32n, a, F.word(new)), F.word_or(old, new)) : {U32{F.low(32n, k, _)} == U32{F.low(32n, k, a)} : U32}
  %Equal.sym(Word(32n), F.word(new), F.wshl(g, 32n, F.word(U32.shln(v, c))), F.word_shln(g, U32.shln(v, c))) :
    {U32{F.low(32n, k, Word.or(32n, a, _))} == U32{F.low(32n, k, a)} : U32}
  %Equal.sym(Word(32n), F.word(U32.shln(v, c)), F.wshl(c, 32n, F.word(v)), F.word_shln(c, v)) :
    {U32{F.low(32n, k, Word.or(32n, a, F.wshl(g, 32n, _)))} == U32{F.low(32n, k, a)} : U32}
  %Equal.sym(Word(32n), F.wshl(g, 32n, F.wshl(c, 32n, F.word(v))), F.wshl(Nat.add(g, c), 32n, F.word(v)), shl_add(g, c, 32n, F.word(v))) :
    {U32{F.low(32n, k, Word.or(32n, a, _))} == U32{F.low(32n, k, a)} : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, F.low(32n, k, Word.or(32n, a, F.wshl(Nat.add(g, c), 32n, F.word(v)))),
    F.low(32n, k, a), F.low_or_shift(32n, k, Nat.add(g, c), a, F.word(v), fit))

def right_field(+n: U32, +g: Nat, +c: Nat, +old: U32, +v: U32, +width: N.le(U32.to_nat(n), 32n),
    fit: N.le(U32.to_nat(n), Nat.add(g, c))) ->
    {B.field(True{}, n, U32.or(old, U32.shrn(U32.shrn(v, c), g))) == B.field(True{}, n, old) : U32}:
  +h = U32.to_nat(U32.sub(32, n))
  +x = U32.shrn(v, c)
  +y = U32.shrn(x, g)
  +out = U32.shrn(old, h)
  +enough : N.le(32n, Nat.add(Nat.add(h, g), c)) =
    (%Equal.sym(Nat, Nat.add(Nat.add(h, g), c), Nat.add(h, Nat.add(g, c)), N.add_assoc(h, g, c)) :
      N.le(32n, _); F.complement_lower(n, Nat.add(g, c), width, fit))
  +zero : {U32.shrn(U32.shrn(x, g), h) == 0 : U32} =
    Equal.trans(U32, U32.shrn(U32.shrn(x, g), h), U32{F.wshr(Nat.add(h, g), 32n, F.word(x))}, 0,
      Equal.trans(U32, U32.shrn(U32.shrn(x, g), h), U32{F.wshr(h, 32n, F.word(U32.shrn(x, g)))}, U32{F.wshr(Nat.add(h, g), 32n, F.word(x))},
        F.shrn_word(h, U32.shrn(x, g)),
        (%Equal.sym(Word(32n), F.word(U32.shrn(x, g)), F.wshr(g, 32n, F.word(x)), F.word_shrn(g, x)) :
          {U32{F.wshr(h, 32n, _)} == U32{F.wshr(Nat.add(h, g), 32n, F.word(x))} : U32};
         Equal.cong(Word(32n), U32, z => U32{z}, F.wshr(h, 32n, F.wshr(g, 32n, F.word(x))), F.wshr(Nat.add(h, g), 32n, F.word(x)), F.wshr_add(h, g, 32n, F.word(x))))),
      Equal.trans(U32, U32{F.wshr(Nat.add(h, g), 32n, F.word(x))}, U32.shrn(x, Nat.add(h, g)), 0,
        Equal.sym(U32, U32.shrn(x, Nat.add(h, g)), U32{F.wshr(Nat.add(h, g), 32n, F.word(x))}, F.shrn_word(Nat.add(h, g), x)),
        F.shrn_shrn_zero(Nat.add(h, g), c, v, enough)))
  %Equal.sym(U32, U32.shrn(U32.or(old, y), h), U32.or(out, U32.shrn(y, h)), F.shrn_or(h, old, y)) : {_ == out : U32}
  %Equal.sym(U32, U32.shrn(y, h), 0, zero) : {U32.or(out, _) == out : U32}
  W.or_zero(out)

def bool_assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def word_assoc(+d: Nat, +a: Word(d), +b: Word(d), +c: Word(d)) ->
    {Word.or(d, a, Word.or(d, b, c)) == Word.or(d, Word.or(d, a, b), c) : Word(d)}:
  match d a b c:
    case 0n WNil{} WNil{} WNil{}: {==}
    case 1n+ +p WCon{+a0, +as} WCon{+b0, +bs} WCon{+c0, +cs}:
      %Equal.sym(Bool, Bool.or(a0, Bool.or(b0, c0)), Bool.or(Bool.or(a0, b0), c0), bool_assoc(a0, b0, c0)) :
        {WCon{_, Word.or(p, as, Word.or(p, bs, cs))} == WCon{Bool.or(Bool.or(a0, b0), c0), Word.or(p, Word.or(p, as, bs), cs)} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), t => WCon{Bool.or(Bool.or(a0, b0), c0), t},
        Word.or(p, as, Word.or(p, bs, cs)), Word.or(p, Word.or(p, as, bs), cs), word_assoc(p, as, bs, cs))

def or_assoc(+a: U32, +b: U32, +c: U32) ->
    {U32.or(a, U32.or(b, c)) == U32.or(U32.or(a, b), c) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, x, Word.or(32n, y, z)), Word.or(32n, Word.or(32n, x, y), z), word_assoc(32n, x, y, z))

def lsb_high(+s: U32, +n: U32, +lo: U32, +hi: U32, +c: Nat, +v: U32,
    fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), c))) ->
    {B.field(False{}, n, W.join(False{}, s, lo, U32.or(hi, U32.shln(v, c)))) == B.field(False{}, n, W.join(False{}, s, lo, hi)) : U32}:
  +a = U32.shrn(lo, U32.to_nat(s))
  +g = U32.to_nat(U32.sub(32, s))
  +b = U32.shln(hi, g)
  +x = U32.shln(v, c)
  +y = U32.shln(x, g)
  %Equal.sym(U32, U32.shln(U32.or(hi, x), g), U32.or(b, y), F.shln_or(g, hi, x)) :
    {B.field(False{}, n, U32.or(a, _)) == B.field(False{}, n, U32.or(a, b)) : U32}
  %Equal.sym(U32, U32.or(a, U32.or(b, y)), U32.or(U32.or(a, b), y), or_assoc(a, b, y)) :
    {B.field(False{}, n, _) == B.field(False{}, n, U32.or(a, b)) : U32}
  left_field(n, g, c, U32.or(a, b), v, fit)

def msb_high(+s: U32, +n: U32, +lo: U32, +hi: U32, +c: Nat, +v: U32, +width: N.le(U32.to_nat(n), 32n),
    fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), c))) ->
    {B.field(True{}, n, W.join(True{}, s, lo, U32.or(hi, Bytes.bswap(U32.shrn(v, c))))) == B.field(True{}, n, W.join(True{}, s, lo, hi)) : U32}:
  +a = U32.shln(Bytes.bswap(lo), U32.to_nat(s))
  +g = U32.to_nat(U32.sub(32, s))
  +z = Bytes.bswap(hi)
  +b = U32.shrn(z, g)
  +x = U32.shrn(v, c)
  +y = U32.shrn(x, g)
  %Equal.sym(U32, Bytes.bswap(U32.or(hi, Bytes.bswap(x))), U32.or(z, Bytes.bswap(Bytes.bswap(x))), F.bswap_or(hi, Bytes.bswap(x))) :
    {B.field(True{}, n, U32.or(a, U32.shrn(_, g))) == B.field(True{}, n, U32.or(a, b)) : U32}
  %Equal.sym(U32, Bytes.bswap(Bytes.bswap(x)), x, F.bswap_invol(x)) :
    {B.field(True{}, n, U32.or(a, U32.shrn(U32.or(z, _), g))) == B.field(True{}, n, U32.or(a, b)) : U32}
  %Equal.sym(U32, U32.shrn(U32.or(z, x), g), U32.or(b, y), F.shrn_or(g, z, x)) :
    {B.field(True{}, n, U32.or(a, _)) == B.field(True{}, n, U32.or(a, b)) : U32}
  %Equal.sym(U32, U32.or(a, U32.or(b, y)), U32.or(U32.or(a, b), y), or_assoc(a, b, y)) :
    {B.field(True{}, n, _) == B.field(True{}, n, U32.or(a, b)) : U32}
  right_field(n, g, c, U32.or(a, b), v, width, fit)

def preserve(order: Bool, +s: U32, +n: U32, +lo: U32, +hi: U32, +c: U32, +m: U32, +v: U32, width: N.le(U32.to_nat(n), 32n),
    fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), U32.to_nat(c)))) ->
    {B.field(order, n, W.join(order, s, lo, U32.or(hi, F.first(B.parts(order, c, m, v))))) == B.field(order, n, W.join(order, s, lo, hi)) : U32}:
  match order:
    case False{}: lsb_high(s, n, lo, hi, U32.to_nat(c), U32.and(v, B.mask(m)), fit)
    case True{}: msb_high(s, n, lo, hi, U32.to_nat(c), U32.shln(v, U32.to_nat(U32.sub(32, m))), width, fit)

def high_change(+msb: Bool, +s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    left: {lo2 == lo : U32}, right: {hi2 == U32.or(hi, F.first(B.parts(msb, c, m, v))) : U32},
    width: N.le(U32.to_nat(n), 32n), fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), U32.to_nat(c)))) ->
    {B.field(msb, n, W.join(msb, s, lo2, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}:
  %Equal.sym(U32, lo2, lo, left) : {B.field(msb, n, W.join(msb, s, _, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  %Equal.sym(U32, hi2, U32.or(hi, F.first(B.parts(msb, c, m, v))), right) :
    {B.field(msb, n, W.join(msb, s, lo, _)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  preserve(msb, s, n, lo, hi, c, m, v, width, fit)

def low_read(+d: Nat, +t: A.Tree, +j: U32, parts: U32 & U32, shape: A.shape(d, t), +depth: N.lt(d, 32n),
    hj: N.lt(U32.to_nat(j), L.pow2(d)), next: N.lt(U32.to_nat(U32.add(j, 1)), L.pow2(d)),
    ne: {U32.is_eq(U32.add(j, 1), j) == False{} : Bool}) ->
    {A.get(W.put_parts(t, j, parts), j) == U32.or(A.get(t, j), F.first(parts)) : U32}:
  match parts:
    case (+a, +b): W.put_read_low(d, t, j, a, b, shape, depth, hj, next, ne)

def following(+msb: Bool, +s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +d: Nat, +t: A.Tree, +k: U32, +j: U32,
    copies: A.shape(d, t) & A.shape(d, t), +depth: N.lt(d, 32n), +hk: N.lt(U32.to_nat(k), L.pow2(d)), +hj: N.lt(U32.to_nat(j), L.pow2(d)),
    +next: N.lt(U32.to_nat(U32.add(j, 1)), L.pow2(d)), e0: {U32.is_eq(j, k) == False{} : Bool},
    e1: {U32.is_eq(U32.add(j, 1), k) == False{} : Bool}, ne: {U32.is_eq(U32.add(j, 1), j) == False{} : Bool},
    width: N.le(U32.to_nat(n), 32n), fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), U32.to_nat(c)))) ->
    {B.field(msb, n, W.join(msb, s, A.get(W.put_parts(t, j, B.parts(msb, c, m, v)), k), A.get(W.put_parts(t, j, B.parts(msb, c, m, v)), j))) ==
      B.field(msb, n, W.join(msb, s, A.get(t, k), A.get(t, j))) : U32}:
  (first, second) = copies
  +t2 = W.put_parts(t, j, B.parts(msb, c, m, v))
  high_change(msb, s, n, c, m, v, A.get(t, k), A.get(t, j), A.get(t2, k), A.get(t2, j),
    Prefix.old_word(d, t, j, k, B.parts(msb, c, m, v), A.shape_copy(d, t, first), depth, hj, next, hk, e0, e1),
    low_read(d, t, j, B.parts(msb, c, m, v), second, depth, hj, next, ne), width, fit)
