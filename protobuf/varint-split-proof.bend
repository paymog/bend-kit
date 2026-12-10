import Base
import ./protobuf.bend as P
import ./tag-proof.bend as T
import ../bits/field-proof.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

def join(w: P.Word64, +digit: U32) -> P.Word64:
  P.Word64{h, +l} = w
  P.Word64{U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), U32.or(U32.shln(l, 7n), digit)}

def restore(+w: U32) -> {U32.or(U32.shln(U32.shrn(w, 7n), 7n), U32.and(w, 127)) == w : U32}:
  +a = U32.shln(U32.shrn(w, 7n), 7n)
  +b = U32.and(w, 127)
  +u = F.word(w)
  T.word_eq(U32.or(a, b), w,
    (%Equal.sym(Word(32n), F.word(U32.or(a, b)), Word.or(32n, F.word(a), F.word(b)), F.word_or(a, b)) : {_ == u : Word(32n)};
    %Equal.sym(Word(32n), F.word(a), F.wshl(7n, 32n, F.wshr(7n, 32n, u)),
      Equal.trans(Word(32n), F.word(a), F.wshl(7n, 32n, F.word(U32.shrn(w, 7n))), F.wshl(7n, 32n, F.wshr(7n, 32n, u)),
        F.word_shln(7n, U32.shrn(w, 7n)), Equal.cong(Word(32n), Word(32n), x => F.wshl(7n, 32n, x), F.word(U32.shrn(w, 7n)), F.wshr(7n, 32n, u), F.word_shrn(7n, w)))) :
      {Word.or(32n, _, F.word(b)) == u : Word(32n)};
    %Equal.sym(Word(32n), F.wshl(7n, 32n, F.wshr(7n, 32n, u)), F.clear_low(32n, 7n, u), F.shl_shr(32n, 7n, u)) :
      {Word.or(32n, _, F.word(b)) == u : Word(32n)};
    %Equal.sym(Word(32n), F.word(b), F.low(32n, 7n, u), Equal.cong(U32, Word(32n), F.word, b, U32{F.low(32n, 7n, u)}, F.and_mask_word(w, 7))) :
      {Word.or(32n, F.clear_low(32n, 7n, u), _) == u : Word(32n)};
    %Equal.sym(Word(32n), Word.or(32n, F.clear_low(32n, 7n, u), F.low(32n, 7n, u)), Word.or(32n, F.low(32n, 7n, u), F.clear_low(32n, 7n, u)), F.word_or_comm(32n, F.clear_low(32n, 7n, u), F.low(32n, 7n, u))) :
      {_ == u : Word(32n)};
    F.low_clear(32n, 7n, u)))

def shl_add(+s: Nat, +t: Nat, +d: Nat, +w: Word(d)) ->
    {F.wshl(s, d, F.wshl(t, d, w)) == F.wshl(Nat.add(s, t), d, w) : Word(d)}:
  match s:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Word(d), Word(d), x => Word.shl(d, x), F.wshl(p, d, F.wshl(t, d, w)), F.wshl(Nat.add(p, t), d, w), shl_add(p, t, d, w))

def shl_cancel(+h: U32) -> {U32.shln(U32.shln(h, 25n), 7n) == 0 : U32}:
  T.word_eq(U32.shln(U32.shln(h, 25n), 7n), 0,
    (%Equal.sym(Word(32n), F.word(U32.shln(U32.shln(h, 25n), 7n)), F.wshl(7n, 32n, F.wshl(25n, 32n, F.word(h))), F.word_shl_shl(25n, 7n, h)) : {_ == Word.zero(32n) : Word(32n)};
    %Equal.sym(Word(32n), F.wshl(7n, 32n, F.wshl(25n, 32n, F.word(h))), F.wshl(32n, 32n, F.word(h)), shl_add(7n, 25n, 32n, F.word(h))) : {_ == Word.zero(32n) : Word(32n)};
    %Equal.sym(Word(32n), F.wshl(32n, 32n, F.word(h)), F.low(32n, 32n, F.wshl(32n, 32n, F.word(h))),
      Equal.sym(Word(32n), F.low(32n, 32n, F.wshl(32n, 32n, F.word(h))), F.wshl(32n, 32n, F.word(h)), F.low_all(32n, F.wshl(32n, 32n, F.word(h))))) : {_ == Word.zero(32n) : Word(32n)};
    F.low_shift_zero(32n, 32n, F.word(h))))

def shr_cancel(+l: U32) -> {U32.shrn(U32.shrn(l, 7n), 25n) == 0 : U32}:
  +a = U32.shrn(l, 7n)
  +v = U32.shrn(a, 25n)
  T.word_eq(v, 0,
    (%Equal.sym(Word(32n), F.word(v), F.wshr(25n, 32n, F.word(a)), F.word_shrn(25n, a)) : {_ == Word.zero(32n) : Word(32n)};
    %Equal.sym(Word(32n), F.word(a), F.wshr(7n, 32n, F.word(l)), F.word_shrn(7n, l)) : {F.wshr(25n, 32n, _) == Word.zero(32n) : Word(32n)};
    %Equal.sym(Word(32n), F.wshr(25n, 32n, F.wshr(7n, 32n, F.word(l))), F.wshr(32n, 32n, F.word(l)), F.wshr_add(25n, 7n, 32n, F.word(l))) : {_ == Word.zero(32n) : Word(32n)};
    F.wshr_large(32n, 32n, F.word(l), N.le_refl(32n))))

def carry(+h: U32, +l: U32) -> {U32.shrn(U32.or(U32.shrn(l, 7n), U32.shln(h, 25n)), 25n) == U32.and(h, 127) : U32}:
  +a = U32.shrn(l, 7n)
  +b = U32.shln(h, 25n)
  %Equal.sym(U32, U32.shrn(U32.or(a, b), 25n), U32.or(U32.shrn(a, 25n), U32.shrn(b, 25n)), F.shrn_or(25n, a, b)) : {_ == U32.and(h, 127) : U32}
  %Equal.sym(U32, U32.shrn(a, 25n), 0, shr_cancel(l)) : {U32.or(_, U32.shrn(b, 25n)) == U32.and(h, 127) : U32}
  T.word_eq(U32.or(0, U32.shrn(b, 25n)), U32.and(h, 127),
    (%Equal.sym(Word(32n), F.word(U32.or(0, U32.shrn(b, 25n))), Word.or(32n, Word.zero(32n), F.word(U32.shrn(b, 25n))), F.word_or(0, U32.shrn(b, 25n))) : {_ == F.word(U32.and(h, 127)) : Word(32n)};
    %Equal.sym(Word(32n), Word.or(32n, Word.zero(32n), F.word(U32.shrn(b, 25n))), F.word(U32.shrn(b, 25n)),
      Equal.trans(Word(32n), Word.or(32n, Word.zero(32n), F.word(U32.shrn(b, 25n))), Word.or(32n, F.word(U32.shrn(b, 25n)), Word.zero(32n)), F.word(U32.shrn(b, 25n)), F.word_or_comm(32n, Word.zero(32n), F.word(U32.shrn(b, 25n))), F.word_or_zero(32n, F.word(U32.shrn(b, 25n))))) : {_ == F.word(U32.and(h, 127)) : Word(32n)};
    %Equal.sym(Word(32n), F.word(U32.shrn(b, 25n)), F.wshr(25n, 32n, F.wshl(25n, 32n, F.word(h))), F.word_shr_shl(25n, 25n, h)) : {_ == F.word(U32.and(h, 127)) : Word(32n)};
    %Equal.sym(Word(32n), F.wshr(25n, 32n, F.wshl(25n, 32n, F.word(h))), F.low(32n, 7n, F.word(h)), F.shr_shl(32n, 25n, 7n, F.word(h), {==})) : {_ == F.word(U32.and(h, 127)) : Word(32n)};
    Equal.cong(U32, Word(32n), F.word, U32{F.low(32n, 7n, F.word(h))}, U32.and(h, 127), Equal.sym(U32, U32.and(h, 127), U32{F.low(32n, 7n, F.word(h))}, F.and_mask_word(h, 7)))))

def spill(+h: U32, +l: U32) -> {U32.shln(U32.or(U32.shrn(l, 7n), U32.shln(h, 25n)), 7n) == U32.shln(U32.shrn(l, 7n), 7n) : U32}:
  +a = U32.shrn(l, 7n)
  +b = U32.shln(h, 25n)
  %Equal.sym(U32, U32.shln(U32.or(a, b), 7n), U32.or(U32.shln(a, 7n), U32.shln(b, 7n)), F.shln_or(7n, a, b)) : {_ == U32.shln(a, 7n) : U32}
  %Equal.sym(U32, U32.shln(b, 7n), 0, shl_cancel(h)) : {U32.or(U32.shln(a, 7n), _) == U32.shln(a, 7n) : U32}
  T.or_zero(U32.shln(a, 7n))

def lo(w: P.Word64) -> U32:
  P.Word64{h, l} = w
  l

def inverse(w: P.Word64) -> {join(P.Word64.shr7(w), U32.and(lo(w), 127)) == w : P.Word64}:
  P.Word64{+h, +l} = w
  +rest = U32.or(U32.shrn(l, 7n), U32.shln(h, 25n))
  %Equal.sym(U32, U32.shrn(rest, 25n), U32.and(h, 127), carry(h, l)) :
    {P.Word64{U32.or(U32.shln(U32.shrn(h, 7n), 7n), _), U32.or(U32.shln(rest, 7n), U32.and(l, 127))} == P.Word64{h, l} : P.Word64}
  %Equal.sym(U32, U32.shln(rest, 7n), U32.shln(U32.shrn(l, 7n), 7n), spill(h, l)) :
    {P.Word64{U32.or(U32.shln(U32.shrn(h, 7n), 7n), U32.and(h, 127)), U32.or(_, U32.and(l, 127))} == P.Word64{h, l} : P.Word64}
  %Equal.sym(U32, U32.or(U32.shln(U32.shrn(h, 7n), 7n), U32.and(h, 127)), h, restore(h)) :
    {P.Word64{_, U32.or(U32.shln(U32.shrn(l, 7n), 7n), U32.and(l, 127))} == P.Word64{h, l} : P.Word64}
  %Equal.sym(U32, U32.or(U32.shln(U32.shrn(l, 7n), 7n), U32.and(l, 127)), l, restore(l)) :
    {P.Word64{h, _} == P.Word64{h, l} : P.Word64}
  {==}
