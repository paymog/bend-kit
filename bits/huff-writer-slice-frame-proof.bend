import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F
import ./writer-proof.bend as W

def lsb_prefix(+d: Nat, +s: Nat, +n: Nat, +c: Nat, +a: Word(d), +b: Word(d), fit: N.le(Nat.add(s, n), c)) ->
    {F.low(d, n, F.wshr(s, d, Word.or(d, a, F.wshl(c, d, b)))) == F.low(d, n, F.wshr(s, d, a)) : Word(d)}:
  +t = F.wshl(c, d, b)
  +r = Nat.add(s, n)
  %Equal.sym(Word(d), F.low(d, n, F.wshr(s, d, Word.or(d, a, t))), F.wshr(s, d, F.low(d, r, Word.or(d, a, t))), F.low_wshr(s, d, n, Word.or(d, a, t))) :
    {_ == F.low(d, n, F.wshr(s, d, a)) : Word(d)}
  %Equal.sym(Word(d), F.low(d, n, F.wshr(s, d, a)), F.wshr(s, d, F.low(d, r, a)), F.low_wshr(s, d, n, a)) :
    {F.wshr(s, d, F.low(d, r, Word.or(d, a, t))) == _ : Word(d)}
  Equal.cong(Word(d), Word(d), x => F.wshr(s, d, x), F.low(d, r, Word.or(d, a, t)), F.low(d, r, a), F.low_or_shift(d, r, c, a, b, fit))

def after_cut(+d: Nat, +extra: Nat, +n: Nat, +gap: Nat, +c: Nat, +v: Word(d), cut: {Nat.add(extra, n) == gap : Nat}, enough: N.le(d, Nat.add(extra, c))) ->
    {F.wshr(extra, d, F.low(d, gap, F.wshr(c, d, v))) == Word.zero(d) : Word(d)}:
  +x = F.wshr(c, d, v)
  %cut : {F.wshr(extra, d, F.low(d, _, x)) == Word.zero(d) : Word(d)}
  %F.low_wshr(extra, d, n, x) : {_ == Word.zero(d) : Word(d)}
  %Equal.sym(Word(d), F.wshr(extra, d, x), F.wshr(Nat.add(extra, c), d, v), F.wshr_add(extra, c, d, v)) :
    {F.low(d, n, _) == Word.zero(d) : Word(d)}
  %Equal.sym(Word(d), F.wshr(Nat.add(extra, c), d, v), Word.zero(d), F.wshr_large(d, Nat.add(extra, c), v, enough)) :
    {F.low(d, n, _) == Word.zero(d) : Word(d)}
  F.low_zero(d, n)

def msb_zero(+d: Nat, +s: Nat, +gap: Nat, +h: Nat, +extra: Nat, +n: Nat, +c: Nat, +v: Word(d),
    size: {Nat.add(s, gap) == d : Nat}, shifts: {Nat.add(extra, s) == h : Nat}, cut: {Nat.add(extra, n) == gap : Nat}, enough: N.le(d, Nat.add(extra, c))) ->
    {F.wshr(h, d, F.wshl(s, d, F.wshr(c, d, v))) == Word.zero(d) : Word(d)}:
  +x = F.wshr(c, d, v)
  +y = F.wshl(s, d, x)
  %shifts : {F.wshr(_, d, y) == Word.zero(d) : Word(d)}
  %F.wshr_add(extra, s, d, y) : { _ == Word.zero(d) : Word(d)}
  %Equal.sym(Word(d), F.wshr(s, d, y), F.low(d, gap, x), F.shr_shl(d, s, gap, x, size)) :
    {F.wshr(extra, d, _) == Word.zero(d) : Word(d)}
  after_cut(d, extra, n, gap, c, v, cut, enough)

def lsb_view(+s: Nat, +n: U32, +a: U32) ->
    {B.field(False{}, n, U32.shrn(a, s)) == U32{F.low(32n, U32.to_nat(n), F.wshr(s, 32n, F.word(a)))} : U32}:
  +k = U32.to_nat(n)
  +v = U32.shrn(a, s)
  %Equal.sym(U32, B.field(False{}, n, v), U32{F.low(32n, k, F.word(v))}, F.and_mask_word(v, n)) : {_ == U32{F.low(32n, k, F.wshr(s, 32n, F.word(a)))} : U32}
  Equal.cong(Word(32n), U32, w => U32{F.low(32n, k, w)}, F.word(v), F.wshr(s, 32n, F.word(a)), F.word_shrn(s, a))

def msb_view(+s: Nat, +h: Nat, +a: U32) ->
    {U32.shrn(U32.shln(a, s), h) == U32{F.wshr(h, 32n, F.wshl(s, 32n, F.word(a)))} : U32}:
  +v = U32.shln(a, s)
  %Equal.sym(U32, U32.shrn(v, h), U32{F.wshr(h, 32n, F.word(v))}, F.shrn_word(h, v)) :
    {_ == U32{F.wshr(h, 32n, F.wshl(s, 32n, F.word(a)))} : U32}
  Equal.cong(Word(32n), U32, w => U32{F.wshr(h, 32n, w)}, F.word(v), F.wshl(s, 32n, F.word(a)), F.word_shln(s, a))

def lsb_write(+s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +lo: U32,
    fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c))) ->
    {B.field(False{}, n, U32.shrn(F.written_lo(False{}, c, m, v, lo), U32.to_nat(s))) ==
      B.field(False{}, n, U32.shrn(lo, U32.to_nat(s))) : U32}:
  +d : Nat = 32n
  +p = U32.to_nat(s)
  +k = U32.to_nat(n)
  +i = U32.to_nat(c)
  +new = F.written_lo(False{}, c, m, v, lo)
  +a = F.word(lo)
  +b = F.low(d, U32.to_nat(m), F.word(v))
  +all = Word.or(d, a, F.wshl(i, d, b))
  %Equal.sym(U32, B.field(False{}, n, U32.shrn(new, p)), U32{F.low(d, k, F.wshr(p, d, F.word(new)))}, lsb_view(p, n, new)) : {_ == B.field(False{}, n, U32.shrn(lo, p)) : U32}
  %Equal.sym(U32, B.field(False{}, n, U32.shrn(lo, p)), U32{F.low(d, k, F.wshr(p, d, a))}, lsb_view(p, n, lo)) :
    {U32{F.low(d, k, F.wshr(p, d, F.word(new)))} == _ : U32}
  %Equal.sym(Word(d), F.word(new), all, F.lsb_lo_word(c, m, v, lo)) : {U32{F.low(d, k, F.wshr(p, d, _))} == U32{F.low(d, k, F.wshr(p, d, a))} : U32}
  Equal.cong(Word(d), U32, w => U32{w}, F.low(d, k, F.wshr(p, d, all)), F.low(d, k, F.wshr(p, d, a)), lsb_prefix(d, p, k, i, a, b, fit))

def arrange(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), N.add_comm(a, b)) : {Nat.add(_, c) == Nat.add(b, Nat.add(a, c)) : Nat}
  N.add_assoc(b, a, c)

def wshl_or(+s: Nat, +d: Nat, +a: Word(d), +b: Word(d)) ->
    {F.wshl(s, d, Word.or(d, a, b)) == Word.or(d, F.wshl(s, d, a), F.wshl(s, d, b)) : Word(d)}:
  match s:
    case 0n: {==}
    case 1n+ +p:
      +x = F.wshl(p, d, a)
      +y = F.wshl(p, d, b)
      %Equal.sym(Word(d), F.wshl(p, d, Word.or(d, a, b)), Word.or(d, x, y), wshl_or(p, d, a, b)) :
        {Word.shl(d, _) == Word.or(d, Word.shl(d, x), Word.shl(d, y)) : Word(d)}
      F.shl_or(d, x, y)

def msb_prefix(+d: Nat, +s: Nat, +gap: Nat, +h: Nat, +extra: Nat, +n: Nat, +c: Nat, +a: Word(d), +b: Word(d),
    size: {Nat.add(s, gap) == d : Nat}, shifts: {Nat.add(extra, s) == h : Nat}, cut: {Nat.add(extra, n) == gap : Nat}, enough: N.le(d, Nat.add(extra, c))) ->
    {F.wshr(h, d, F.wshl(s, d, Word.or(d, a, F.wshr(c, d, b)))) == F.wshr(h, d, F.wshl(s, d, a)) : Word(d)}:
  +x = F.wshr(c, d, b)
  +l = F.wshl(s, d, a)
  +r = F.wshl(s, d, x)
  %Equal.sym(Word(d), F.wshl(s, d, Word.or(d, a, x)), Word.or(d, l, r), wshl_or(s, d, a, x)) :
    {F.wshr(h, d, _) == F.wshr(h, d, l) : Word(d)}
  %Equal.sym(Word(d), F.wshr(h, d, Word.or(d, l, r)), Word.or(d, F.wshr(h, d, l), F.wshr(h, d, r)), F.wshr_or(h, d, l, r)) :
    {_ == F.wshr(h, d, l) : Word(d)}
  %Equal.sym(Word(d), F.wshr(h, d, r), Word.zero(d), msb_zero(d, s, gap, h, extra, n, c, b, size, shifts, cut, enough)) :
    {Word.or(d, F.wshr(h, d, l), _) == F.wshr(h, d, l) : Word(d)}
  F.word_or_zero(d, F.wshr(h, d, l))

def msb_write(+s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +lo: U32,
    +width: N.le(U32.to_nat(n), 32n), +off: N.le(U32.to_nat(s), 32n),
    +same: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))), fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c))) ->
    {B.field(True{}, n, U32.shln(Bytes.bswap(F.written_lo(True{}, c, m, v, lo)), U32.to_nat(s))) ==
      B.field(True{}, n, U32.shln(Bytes.bswap(lo), U32.to_nat(s))) : U32}:
  +d : Nat = 32n
  +p = U32.to_nat(s)
  +k = U32.to_nat(n)
  +i = U32.to_nat(c)
  +g = U32.to_nat(U32.sub(32, s))
  +h = U32.to_nat(U32.sub(32, n))
  +extra = Nat.sub(g, k)
  +size = F.complement_sum(s, off)
  +cut = N.sub_add_cancel(g, k, same)
  +sum : {Nat.add(Nat.add(extra, p), k) == d : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(extra, p), k), Nat.add(p, Nat.add(extra, k)), d, arrange(extra, p, k),
      (%Equal.sym(Nat, Nat.add(extra, k), g, cut) : {Nat.add(p, _) == d : Nat}; size))
  +shifts : {Nat.add(extra, p) == h : Nat} =
    N.add_right_cancel(Nat.add(extra, p), k, h, Equal.trans(Nat, Nat.add(Nat.add(extra, p), k), d, Nat.add(h, k), sum,
      Equal.sym(Nat, Nat.add(h, k), d, Equal.trans(Nat, Nat.add(h, k), Nat.add(k, h), d, N.add_comm(h, k), F.complement_sum(n, width)))))
  +enough : N.le(d, Nat.add(extra, i)) =
    (%sum : N.le(_, Nat.add(extra, i));
     %Equal.sym(Nat, Nat.add(Nat.add(extra, p), k), Nat.add(extra, Nat.add(p, k)), N.add_assoc(extra, p, k)) : N.le(_, Nat.add(extra, i));
     N.add_le_add_left(Nat.add(p, k), i, extra, fit))
  +new = Bytes.bswap(F.written_lo(True{}, c, m, v, lo))
  +old = Bytes.bswap(lo)
  +a = F.word(old)
  +b = F.wshl(U32.to_nat(U32.sub(32, m)), d, F.word(v))
  +all = Word.or(d, a, F.wshr(i, d, b))
  %Equal.sym(U32, U32.shrn(U32.shln(new, p), h), U32{F.wshr(h, d, F.wshl(p, d, F.word(new)))}, msb_view(p, h, new)) : {_ == U32.shrn(U32.shln(old, p), h) : U32}
  %Equal.sym(U32, U32.shrn(U32.shln(old, p), h), U32{F.wshr(h, d, F.wshl(p, d, a))}, msb_view(p, h, old)) :
    {U32{F.wshr(h, d, F.wshl(p, d, F.word(new)))} == _ : U32}
  %Equal.sym(Word(d), F.word(new), all, F.msb_lo_word(c, m, v, lo)) : {U32{F.wshr(h, d, F.wshl(p, d, _))} == U32{F.wshr(h, d, F.wshl(p, d, a))} : U32}
  Equal.cong(Word(d), U32, w => U32{w}, F.wshr(h, d, F.wshl(p, d, all)), F.wshr(h, d, F.wshl(p, d, a)),
    msb_prefix(d, p, g, h, extra, k, i, a, b, size, shifts, cut, enough))

def project(msb: Bool, +s: U32, +lo: U32) -> U32:
  match msb:
    case False{}: U32.shrn(lo, U32.to_nat(s))
    case True{}: U32.shln(Bytes.bswap(lo), U32.to_nat(s))

def narrow(msb: Bool, +s: U32, +n: U32, +lo: U32, +hi: U32, width: N.le(U32.to_nat(n), 32n),
    fits: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s)))) ->
    {B.field(msb, n, W.join(msb, s, lo, hi)) == B.field(msb, n, project(msb, s, lo)) : U32}:
  match msb:
    case False{}: F.lsb_field_join(s, n, lo, hi, fits)
    case True{}: F.msb_field_join(s, n, lo, hi, width, fits)

def change_low(msb: Bool, +s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +lo: U32, +width: N.le(U32.to_nat(n), 32n),
    off: N.le(U32.to_nat(s), 32n), same: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))), fits: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c))) ->
    {B.field(msb, n, project(msb, s, F.written_lo(msb, c, m, v, lo))) == B.field(msb, n, project(msb, s, lo)) : U32}:
  match msb:
    case False{}: lsb_write(s, n, c, m, v, lo, fits)
    case True{}: msb_write(s, n, c, m, v, lo, width, off, same, fits)

def same_word(+msb: Bool, +s: U32, +n: U32, +c: U32, +m: U32, +v: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    +width: N.le(U32.to_nat(n), 32n), off: N.le(U32.to_nat(s), 32n), +same: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))),
    fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c)), read: {lo2 == F.written_lo(msb, c, m, v, lo) : U32}) ->
    {B.field(msb, n, W.join(msb, s, lo2, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}:
  %Equal.sym(U32, B.field(msb, n, W.join(msb, s, lo2, hi2)), B.field(msb, n, project(msb, s, lo2)), narrow(msb, s, n, lo2, hi2, width, same)) :
    {_ == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  %Equal.sym(U32, B.field(msb, n, W.join(msb, s, lo, hi)), B.field(msb, n, project(msb, s, lo)), narrow(msb, s, n, lo, hi, width, same)) :
    {B.field(msb, n, project(msb, s, lo2)) == _ : U32}
  %Equal.sym(U32, lo2, F.written_lo(msb, c, m, v, lo), read) :
    {B.field(msb, n, project(msb, s, _)) == B.field(msb, n, project(msb, s, lo)) : U32}
  change_low(msb, s, n, c, m, v, lo, width, off, same, fit)
