import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-writer-prefix-frame-proof.bend as Prefix

def mask_cong(+n: U32, +a: U32, +b: U32, eq: {F.low(32n, U32.to_nat(n), F.word(a)) == F.low(32n, U32.to_nat(n), F.word(b)) : Word(32n)}) ->
    {U32.and(a, B.mask(n)) == U32.and(b, B.mask(n)) : U32}:
  +k = U32.to_nat(n)
  +lhs : U32 = U32{F.low(32n, k, F.word(a))}
  +rhs : U32 = U32{F.low(32n, k, F.word(b))}
  Equal.trans(U32, U32.and(a, B.mask(n)), lhs, U32.and(b, B.mask(n)), F.and_mask_word(a, n),
    Equal.trans(U32, lhs, rhs, U32.and(b, B.mask(n)), Equal.cong(Word(32n), U32, w => U32{w}, F.low(32n, k, F.word(a)), F.low(32n, k, F.word(b)), eq),
      Equal.sym(U32, U32.and(b, B.mask(n)), rhs, F.and_mask_word(b, n))))

def masked(+k: U32, +a: U32, +b: U32, e: {U32.and(a, B.mask(k)) == U32.and(b, B.mask(k)) : U32}) ->
    {F.low(32n, U32.to_nat(k), F.word(a)) == F.low(32n, U32.to_nat(k), F.word(b)) : Word(32n)}:
  +n = U32.to_nat(k)
  +x = F.low(32n, n, F.word(a))
  +y = F.low(32n, n, F.word(b))
  +u = U32.and(a, B.mask(k))
  +v = U32.and(b, B.mask(k))
  Equal.cong(U32, Word(32n), F.word, U32{x}, U32{y},
    Equal.trans(U32, U32{x}, u, U32{y}, Equal.sym(U32, u, U32{x}, F.and_mask_word(a, k)),
      Equal.trans(U32, u, v, U32{y}, e, F.and_mask_word(b, k))))

def low_slice(+s: Nat, +n: U32, +k: U32, +a: U32, +b: U32, covers: {Nat.add(s, U32.to_nat(n)) == U32.to_nat(k) : Nat},
    ref: {U32.and(a, B.mask(k)) == U32.and(b, B.mask(k)) : U32}) ->
    {U32.and(U32.shrn(a, s), B.mask(n)) == U32.and(U32.shrn(b, s), B.mask(n)) : U32}:
  +d : Nat = 32n
  +j = U32.to_nat(n)
  +low = Nat.add(s, j)
  +x = F.word(a)
  +y = F.word(b)
  +h : {F.low(d, low, x) == F.low(d, low, y) : Word(d)} =
    (%Equal.sym(Nat, low, U32.to_nat(k), covers) : {F.low(d, _, x) == F.low(d, _, y) : Word(d)}; masked(k, a, b, ref))
  mask_cong(n, U32.shrn(a, s), U32.shrn(b, s),
    (%Equal.sym(U32, U32.shrn(a, s), U32{F.wshr(s, d, x)}, F.shrn_word(s, a)) : {F.low(d, j, F.word(_)) == F.low(d, j, F.word(U32.shrn(b, s))) : Word(d)}
     %Equal.sym(U32, U32.shrn(b, s), U32{F.wshr(s, d, y)}, F.shrn_word(s, b)) : {F.low(d, j, F.wshr(s, d, x)) == F.low(d, j, F.word(_)) : Word(d)}
     %Equal.sym(Word(d), F.low(d, j, F.wshr(s, d, x)), F.wshr(s, d, F.low(d, low, x)), F.low_wshr(s, d, j, x)) : {_ == F.low(d, j, F.wshr(s, d, y)) : Word(d)}
     %Equal.sym(Word(d), F.low(d, j, F.wshr(s, d, y)), F.wshr(s, d, F.low(d, low, y)), F.low_wshr(s, d, j, y)) : {F.wshr(s, d, F.low(d, low, x)) == _ : Word(d)}
     Equal.cong(Word(d), Word(d), v => F.wshr(s, d, v), F.low(d, low, x), F.low(d, low, y), h)))

def right_shift(+a: Nat, +b: Nat, +x: U32) -> {U32.shrn(U32.shrn(x, b), a) == U32.shrn(x, Nat.add(a, b)) : U32}:
  +d : Nat = 32n
  +w = F.word(x)
  %Equal.sym(U32, U32.shrn(x, b), U32{F.wshr(b, d, w)}, F.shrn_word(b, x)) : {U32.shrn(_, a) == U32.shrn(x, Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.shrn(U32{F.wshr(b, d, w)}, a), U32{F.wshr(a, d, F.wshr(b, d, w))}, F.shrn_word(a, U32{F.wshr(b, d, w)})) : {_ == U32.shrn(x, Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.shrn(x, Nat.add(a, b)), U32{F.wshr(Nat.add(a, b), d, w)}, F.shrn_word(Nat.add(a, b), x)) : {U32{F.wshr(a, d, F.wshr(b, d, w))} == _ : U32}
  Equal.cong(Word(d), U32, z => U32{z}, F.wshr(a, d, F.wshr(b, d, w)), F.wshr(Nat.add(a, b), d, w), F.wshr_add(a, b, d, w))

def high_slice(+s: Nat, +c: Nat, +n: U32, +x: U32, +sc: {Nat.add(s, c) == 32n : Nat}, cn: {Nat.add(U32.to_nat(n), Nat.sub(c, U32.to_nat(n))) == c : Nat},
    host: {U32.to_nat(U32.sub(32, n)) == Nat.add(Nat.sub(c, U32.to_nat(n)), s) : Nat}) ->
    {U32.shrn(U32.shln(x, s), U32.to_nat(U32.sub(32, n))) == U32.and(U32.shrn(x, Nat.sub(c, U32.to_nat(n))), B.mask(n)) : U32}:
  +d : Nat = 32n
  +w = F.word(x)
  +l = U32.to_nat(n)
  +extra = Nat.sub(c, l)
  +m = U32.to_nat(U32.sub(32, n))
  +z = U32.shln(x, s)
  +bits : U32 = U32{F.low(d, c, w)}
  %Equal.sym(Nat, m, Nat.add(extra, s), host) : {U32.shrn(z, _) == U32.and(U32.shrn(x, extra), B.mask(n)) : U32}
  %right_shift(extra, s, z) : {_ == U32.and(U32.shrn(x, extra), B.mask(n)) : U32}
  %Equal.sym(U32, U32.shrn(z, s), bits, F.u32_shr_shl(s, c, x, sc)) : {U32.shrn(_, extra) == U32.and(U32.shrn(x, extra), B.mask(n)) : U32}
  %Equal.sym(U32, U32.shrn(bits, extra), U32{F.wshr(extra, d, F.low(d, c, w))}, F.shrn_word(extra, bits)) : {_ == U32.and(U32.shrn(x, extra), B.mask(n)) : U32}
  %Equal.sym(U32, U32.and(U32.shrn(x, extra), B.mask(n)), U32{F.low(d, l, F.word(U32.shrn(x, extra)))}, F.and_mask_word(U32.shrn(x, extra), n)) : {U32{F.wshr(extra, d, F.low(d, c, w))} == _ : U32}
  %Equal.sym(U32, U32.shrn(x, extra), U32{F.wshr(extra, d, w)}, F.shrn_word(extra, x)) : {U32{F.wshr(extra, d, F.low(d, c, w))} == U32{F.low(d, l, F.word(_))} : U32}
  %Equal.sym(Nat, c, Nat.add(extra, l), Equal.trans(Nat, c, Nat.add(l, extra), Nat.add(extra, l), Equal.sym(Nat, Nat.add(l, extra), c, cn), N.add_comm(l, extra))) : {U32{F.wshr(extra, d, F.low(d, _, w))} == U32{F.low(d, l, F.wshr(extra, d, w))} : U32}
  Equal.cong(Word(d), U32, t => U32{t}, F.wshr(extra, d, F.low(d, Nat.add(extra, l), w)), F.low(d, l, F.wshr(extra, d, w)),
    Equal.sym(Word(d), F.low(d, l, F.wshr(extra, d, w)), F.wshr(extra, d, F.low(d, Nat.add(extra, l), w)), F.low_wshr(extra, d, l, w)))

def lsb_narrow(+s: U32, +n: U32, +k: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    covers: {Nat.add(U32.to_nat(s), U32.to_nat(n)) == U32.to_nat(k) : Nat},
    +fits: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))),
    same: {Prefix.view(False{}, k, lo) == Prefix.view(False{}, k, lo2) : U32}) ->
    {B.field(False{}, n, F.lsb_join(s, lo, hi)) == B.field(False{}, n, F.lsb_join(s, lo2, hi2)) : U32}:
  +a = B.field(False{}, n, U32.shrn(lo, U32.to_nat(s)))
  +b = B.field(False{}, n, U32.shrn(lo2, U32.to_nat(s)))
  +x = B.field(False{}, n, F.lsb_join(s, lo, hi))
  +y = B.field(False{}, n, F.lsb_join(s, lo2, hi2))
  Equal.trans(U32, x, a, y, F.lsb_field_join(s, n, lo, hi, fits),
    Equal.trans(U32, a, b, y, low_slice(U32.to_nat(s), n, k, lo, lo2, covers, same), Equal.sym(U32, y, b, F.lsb_field_join(s, n, lo2, hi2, fits))))

def msb_shifted(+s: Nat, +n: U32, +k: U32, +lo: U32, +lo2: U32,
    +c: Nat, +host: {U32.to_nat(U32.sub(32, n)) == Nat.add(Nat.sub(c, U32.to_nat(n)), s) : Nat},
    +cn: {Nat.add(U32.to_nat(n), Nat.sub(c, U32.to_nat(n))) == c : Nat}, +gap: {U32.to_nat(U32.sub(32, k)) == Nat.sub(c, U32.to_nat(n)) : Nat},
    +cs: {Nat.add(s, c) == 32n : Nat}, same: {Prefix.view(True{}, k, lo) == Prefix.view(True{}, k, lo2) : U32}) ->
    {B.field(True{}, n, U32.shln(Bytes.bswap(lo), s)) == B.field(True{}, n, U32.shln(Bytes.bswap(lo2), s)) : U32}:
  +extra = Nat.sub(c, U32.to_nat(n))
  +x = B.field(True{}, n, U32.shln(Bytes.bswap(lo), s))
  +y = B.field(True{}, n, U32.shln(Bytes.bswap(lo2), s))
  +a = U32.and(U32.shrn(Bytes.bswap(lo), extra), B.mask(n))
  +b = U32.and(U32.shrn(Bytes.bswap(lo2), extra), B.mask(n))
  +agree : {a == b : U32} = (
    %gap : {U32.and(U32.shrn(Bytes.bswap(lo), _), B.mask(n)) == U32.and(U32.shrn(Bytes.bswap(lo2), _), B.mask(n)) : U32}
    Equal.cong(U32, U32, z => U32.and(z, B.mask(n)), Prefix.view(True{}, k, lo), Prefix.view(True{}, k, lo2), same))
  Equal.trans(U32, x, a, y, high_slice(s, c, n, Bytes.bswap(lo), cs, cn, host),
    Equal.trans(U32, a, b, y, agree, Equal.sym(U32, y, b, high_slice(s, c, n, Bytes.bswap(lo2), cs, cn, host))))

def sub_of_sum(+left: U32, +right: Nat, le: N.le(U32.to_nat(left), 32n), sum: {Nat.add(right, U32.to_nat(left)) == 32n : Nat}) ->
    {U32.to_nat(U32.sub(32, left)) == right : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(32, left)), Nat.sub(32n, U32.to_nat(left)), L.u32_sub_nat(32, left, le)) : {_ == right : Nat}
  %sum : {Nat.sub(_, U32.to_nat(left)) == right : Nat}
  N.add_sub_cancel(right, U32.to_nat(left))

def msb_narrow(+s: U32, +n: U32, +k: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    +k32: N.le(U32.to_nat(k), 32n), +n32: N.le(U32.to_nat(n), 32n), +s32: N.le(U32.to_nat(s), 32n),
    +covers: {Nat.add(U32.to_nat(s), U32.to_nat(n)) == U32.to_nat(k) : Nat},
    +fits: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))),
    same: {Prefix.view(True{}, k, lo) == Prefix.view(True{}, k, lo2) : U32}) ->
    {B.field(True{}, n, F.msb_join(s, lo, hi)) == B.field(True{}, n, F.msb_join(s, lo2, hi2)) : U32}:
  +sn = U32.to_nat(s)
  +nn = U32.to_nat(n)
  +kn = U32.to_nat(k)
  +c = U32.to_nat(U32.sub(32, s))
  +extra = Nat.sub(c, nn)
  +sc = F.complement_sum(s, s32)
  +cn = N.add_sub_of_le(nn, c, fits)
  +kx : {Nat.add(kn, extra) == 32n : Nat} = (
    %covers : {Nat.add(_, extra) == 32n : Nat}
    %Equal.sym(Nat, Nat.add(Nat.add(sn, nn), extra), Nat.add(sn, Nat.add(nn, extra)), N.add_assoc(sn, nn, extra)) : {_ == 32n : Nat}
    %Equal.sym(Nat, Nat.add(nn, extra), c, cn) : {Nat.add(sn, _) == 32n : Nat}
    sc)
  +nx : {Nat.add(Nat.add(extra, sn), nn) == 32n : Nat} = (
    %Equal.sym(Nat, Nat.add(Nat.add(extra, sn), nn), Nat.add(extra, Nat.add(sn, nn)), N.add_assoc(extra, sn, nn)) : {_ == 32n : Nat}
    %Equal.sym(Nat, Nat.add(sn, nn), kn, covers) : {Nat.add(extra, _) == 32n : Nat}
    %Equal.sym(Nat, Nat.add(extra, kn), Nat.add(kn, extra), N.add_comm(extra, kn)) : {_ == 32n : Nat}
    kx)
  +gap = sub_of_sum(k, extra, k32, Equal.trans(Nat, Nat.add(extra, kn), Nat.add(kn, extra), 32n, N.add_comm(extra, kn), kx))
  +host = sub_of_sum(n, Nat.add(extra, sn), n32, nx)
  +x = B.field(True{}, n, F.msb_join(s, lo, hi))
  +y = B.field(True{}, n, F.msb_join(s, lo2, hi2))
  +a = B.field(True{}, n, U32.shln(Bytes.bswap(lo), sn))
  +b = B.field(True{}, n, U32.shln(Bytes.bswap(lo2), sn))
  Equal.trans(U32, x, a, y, F.msb_field_join(s, n, lo, hi, n32, fits),
    Equal.trans(U32, a, b, y, msb_shifted(sn, n, k, lo, lo2, c, host, cn, gap, sc, same), Equal.sym(U32, y, b, F.msb_field_join(s, n, lo2, hi2, n32, fits))))
