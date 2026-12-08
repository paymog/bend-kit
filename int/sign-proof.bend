import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./sub-proof.bend as Sub
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# A word of 1+n bits as its top (sign) bit s and the value l of its low n bits:
# its unsigned value is s*2^n + l and its signed rank is (not s)*2^n + l.
def top(n: Nat, w: Word(1n+n)) -> Bool:
  match n w:
    case 0n WCon{b, WNil{}}:
      b
    case 1n+p WCon{h, t}:
      top(p, t)

def low(n: Nat, w: Word(1n+n)) -> Nat:
  match n w:
    case 0n WCon{b, WNil{}}:
      0n
    case 1n+p WCon{h, t}:
      L.bit(h, low(p, t))

def low_lt(n: Nat, w: Word(1n+n)) -> N.lt(low(n, w), L.pow2(n)):
  match n w:
    case 0n WCon{b, WNil{}}:
      {==}
    case 1n+ +p WCon{h, +t}:
      L.bit_lt_double(h, low(p, t), L.pow2(p), low_lt(p, t))

# Moving one bit below the split doubles the weight of the top bit.
def split_step(h: Bool, +s: Bool, +k: Nat, +l: Nat, +x: Nat,
  e: {x == Nat.add(L.scale(s, k), l) : Nat}) ->
  {L.bit(h, x) == Nat.add(L.scale(s, Nat.double(k)), L.bit(h, l)) : Nat}:
  %Equal.sym(Nat, x, Nat.add(L.scale(s, k), l), e) :
    {L.bit(h, _) == Nat.add(L.scale(s, Nat.double(k)), L.bit(h, l)) : Nat}
  %L.scale_double(s, k) : {L.bit(h, Nat.add(L.scale(s, k), l)) == Nat.add(_, L.bit(h, l)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.double(L.scale(s, k)), L.bit(h, l)), L.bit(h, Nat.add(L.scale(s, k), l)),
    L.double_add_bit(h, L.scale(s, k), l))

def value_split(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, w) == Nat.add(L.scale(top(n, w), L.pow2(n)), low(n, w)) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      Equal.trans(Nat, Word.to_nat(1n+(1n+p), WCon{h, t}), L.bit(h, Word.to_nat(1n+p, t)),
        Nat.add(L.scale(top(p, t), Nat.double(L.pow2(p))), L.bit(h, low(p, t))),
        Equal.sym(Nat, L.bit(h, Word.to_nat(1n+p, t)), Word.to_nat(1n+(1n+p), WCon{h, t}), L.to_nat_con(1n+p, h, t)),
        split_step(h, top(p, t), L.pow2(p), low(p, t), Word.to_nat(1n+p, t), value_split(p, t)))

def rank_split(+n: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, w) == Nat.add(L.scale(Bool.not(top(n, w)), L.pow2(n)), low(n, w)) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      split_step(h, Bool.not(top(p, t)), L.pow2(p), low(p, t), Laws.signed_rank(p, t), rank_split(p, t))

def msb_top(+n: Nat, b: Bool, w: Word(1n+n)) -> {Int.Int.msb.go(1n+n, b, w) == top(n, w) : Bool}:
  match n w:
    case 0n WCon{h, WNil{}}:
      {==}
    case 1n+ +p WCon{h, t}:
      msb_top(p, h, t)

def top_and(+n: Nat, a: Word(1n+n), b: Word(1n+n)) ->
  {top(n, Word.and(1n+n, a, b)) == Bool.and(top(n, a), top(n, b)) : Bool}:
  match n a b:
    case 0n WCon{x, WNil{}} WCon{y, WNil{}}:
      {==}
    case 1n+ +p WCon{x, s} WCon{y, t}:
      top_and(p, s, t)

def top_xor(+n: Nat, a: Word(1n+n), b: Word(1n+n)) ->
  {top(n, Word.xor(1n+n, a, b)) == Bool.xor(top(n, a), top(n, b)) : Bool}:
  match n a b:
    case 0n WCon{x, WNil{}} WCon{y, WNil{}}:
      {==}
    case 1n+ +p WCon{x, s} WCon{y, t}:
      top_xor(p, s, t)

# The word whose only set bit is the top one: I32's MIN.
def topword(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, topword(p)}

def ge_fin(c: Cmp, h: Bool) -> {Cmp.is_ge(Word.cmp.fin(h, False{}, c)) == Cmp.is_ge(c) : Bool}:
  match c h:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      {==}

def ge_top(+n: Nat, w: Word(1n+n)) -> {Cmp.is_ge(Word.cmp(1n+n, w, topword(n))) == top(n, w) : Bool}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{h, +t}:
      Equal.trans(Bool, Cmp.is_ge(Word.cmp(1n+(1n+p), WCon{h, t}, topword(1n+p))),
        Cmp.is_ge(Word.cmp(1n+p, t, topword(p))), top(p, t),
        ge_fin(Word.cmp(1n+p, t, topword(p)), h), ge_top(p, t))

# Small Bool facts.
def and_self(b: Bool) -> {Bool.and(b, b) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def and_not(b: Bool) -> {Bool.and(b, Bool.not(b)) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def not_and(b: Bool) -> {Bool.and(Bool.not(b), b) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def or_false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def and_true_self(b: Bool) -> {Bool.and(b, True{}) == Bool.and(b, b) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# The top bit of s*h + l with l < h is s.
def sign_of(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) -> {Nat.is_le(h, Nat.add(L.scale(s, h), l)) == s : Bool}:
  match s:
    case True{}:
      N.le_add_right(h, l)
    case False{}:
      N.not_le_of_lt(l, h, hl)

# The sign bit of a value equal to t.
def sign_at(+s: Bool, +h: Nat, +l: Nat, +t: Nat, hl: N.lt(l, h), e: {Nat.add(L.scale(s, h), l) == t : Nat}) ->
  {Nat.is_le(h, t) == s : Bool}:
  %e : {Nat.is_le(h, _) == s : Bool}
  sign_of(s, h, l, hl)

# p - q in range: neither below MIN nor above MAX.
def in_range(+p: Nat, +q: Nat, +h: Nat, hq: N.le(q, p), hs: N.lt(Nat.sub(p, q), Nat.double(h))) ->
  {Laws.signed_out(p, q, h) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(p, q), False{}, N.not_lt_of_le(q, p, hq)) :
    {Bool.or(_, Bool.not(Nat.is_lt(Nat.sub(p, q), Nat.double(h)))) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(Nat.sub(p, q), Nat.double(h)), True{}, hs) : {Bool.or(False{}, Bool.not(_)) == False{} : Bool}
  {==}

def below_false(+p: Nat, +q: Nat, +o: Bool, hq: N.le(q, p)) ->
  {Bool.and(o, False{}) == Bool.and(o, Nat.is_lt(p, q)) : Bool}:
  Equal.cong(Bool, Bool, v => Bool.and(o, v), False{}, Nat.is_lt(p, q),
    Equal.sym(Bool, Nat.is_lt(p, q), False{}, N.not_lt_of_le(q, p, hq)))

def out_false_and(+o: Bool, +v: Bool, +w: Bool, e: {o == False{} : Bool}) -> {Bool.and(o, v) == Bool.and(o, w) : Bool}:
  %Equal.sym(Bool, o, False{}, e) : {Bool.and(_, v) == Bool.and(_, w) : Bool}
  {==}

def two_lt(+a: Nat, +b: Nat, +h: Nat, ha: N.lt(a, h), hb: N.lt(b, h)) -> N.lt(Nat.add(a, b), Nat.double(h)):
  %N.double_eq_add_sym(h) : N.lt(Nat.add(a, b), _)
  N.add_lt_add(a, b, h, h, ha, hb)

def le_h_left(+h: Nat, +a: Nat, +y: Nat) -> N.le(h, Nat.add(Nat.add(h, a), y)):
  N.le_trans(h, Nat.add(h, a), Nat.add(Nat.add(h, a), y), N.le_add_right(h, a), N.le_add_right(Nat.add(h, a), y))

def sub_h_left(+h: Nat, +a: Nat, +y: Nat) -> {Nat.sub(Nat.add(Nat.add(h, a), y), h) == Nat.add(a, y) : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(h, a), y), h), Nat.sub(Nat.add(h, Nat.add(a, y)), h), Nat.add(a, y),
    Equal.cong(Nat, Nat, v => Nat.sub(v, h), Nat.add(Nat.add(h, a), y), Nat.add(h, Nat.add(a, y)), N.add_assoc(h, a, y)),
    N.add_sub_cancel_left(h, Nat.add(a, y)))

# Addition: sign bits sa, sb, sr of the operands and the wrapped sum; the
# overflow test sees equal operand signs and a different result sign.
def add_spec(+sa: Bool, +sb: Bool, +sr: Bool, +p: Nat, +h: Nat) -> Type:
  {Bool.and(Bool.xor(sa, sr), Bool.xor(sb, sr)) == Laws.signed_out(p, h, h) : Bool} &
  {Bool.and(Laws.signed_out(p, h, h), sa) == Bool.and(Laws.signed_out(p, h, h), Nat.is_lt(p, h)) : Bool}

def add_ff(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) == Nat.mod(Nat.add(la, lb), Nat.double(h)) : Nat}) ->
  add_spec(False{}, False{}, sr, Nat.add(Nat.add(h, la), Nat.add(h, lb)), h):
  +t = Nat.add(la, lb)
  +p = Nat.add(Nat.add(h, la), Nat.add(h, lb))
  +ht = two_lt(la, lb, h, hla, hlb)
  +esr = sign_at(sr, h, lr, t, hlr, Equal.trans(Nat, Nat.add(L.scale(sr, h), lr), Nat.mod(t, Nat.double(h)), t,
    w, N.mod_eq_of_lt(t, Nat.double(h), ht)))
  +hp = le_h_left(h, la, Nat.add(h, lb))
  +sp = Equal.trans(Nat, Nat.sub(p, h), Nat.add(la, Nat.add(h, lb)), Nat.add(h, t),
    sub_h_left(h, la, Nat.add(h, lb)), N.add_left_comm(la, h, lb))
  +eout : {Laws.signed_out(p, h, h) == Nat.is_le(h, t) : Bool} = (
    %Equal.sym(Bool, Nat.is_lt(p, h), False{}, N.not_lt_of_le(h, p, hp)) :
      {Bool.or(_, Bool.not(Nat.is_lt(Nat.sub(p, h), Nat.double(h)))) == Nat.is_le(h, t) : Bool}
    %Equal.sym(Nat, Nat.sub(p, h), Nat.add(h, t), sp) :
      {Bool.or(False{}, Bool.not(Nat.is_lt(_, Nat.double(h)))) == Nat.is_le(h, t) : Bool}
    %N.double_eq_add_sym(h) : {Bool.or(False{}, Bool.not(Nat.is_lt(Nat.add(h, t), _))) == Nat.is_le(h, t) : Bool}
    %N.add_lt_add_iff_left(h, t, h) : {Bool.or(False{}, Bool.not(_)) == Nat.is_le(h, t) : Bool}
    N.not_is_lt(t, h)
  )
  (Equal.trans(Bool, Bool.and(sr, sr), sr, Laws.signed_out(p, h, h), and_self(sr),
      Equal.trans(Bool, sr, Nat.is_le(h, t), Laws.signed_out(p, h, h),
        Equal.sym(Bool, Nat.is_le(h, t), sr, esr), Equal.sym(Bool, Laws.signed_out(p, h, h), Nat.is_le(h, t), eout))),
    below_false(p, h, Laws.signed_out(p, h, h), hp))

def add_tt(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) == Nat.mod(Nat.add(Nat.add(h, la), Nat.add(h, lb)), Nat.double(h)) : Nat}) ->
  add_spec(True{}, True{}, sr, Nat.add(la, lb), h):
  +t = Nat.add(la, lb)
  +m = Nat.double(h)
  +ht = two_lt(la, lb, h, hla, hlb)
  +wrap : {Nat.mod(Nat.add(Nat.add(h, la), Nat.add(h, lb)), m) == t : Nat} = (
    %N.add_add_add_comm_sym(h, la, h, lb) : {Nat.mod(_, m) == t : Nat}
    %N.double_eq_add(h) : {Nat.mod(Nat.add(_, t), m) == t : Nat}
    %N.add_mod_left_sym(t, m) : {_ == t : Nat}
    N.mod_eq_of_lt(t, m, ht)
  )
  +esr = sign_at(sr, h, lr, t, hlr, Equal.trans(Nat, Nat.add(L.scale(sr, h), lr),
    Nat.mod(Nat.add(Nat.add(h, la), Nat.add(h, lb)), m), t, w, wrap))
  +eout : {Laws.signed_out(t, h, h) == Nat.is_lt(t, h) : Bool} = (
    %Equal.sym(Bool, Nat.is_lt(Nat.sub(t, h), m), True{},
      N.lt_of_le_of_lt(Nat.sub(t, h), t, m, N.sub_le(t, h), ht)) :
      {Bool.or(Nat.is_lt(t, h), Bool.not(_)) == Nat.is_lt(t, h) : Bool}
    or_false(Nat.is_lt(t, h))
  )
  +o = Laws.signed_out(t, h, h)
  (Equal.trans(Bool, Bool.and(Bool.not(sr), Bool.not(sr)), Bool.not(sr), o, and_self(Bool.not(sr)),
      Equal.trans(Bool, Bool.not(sr), Nat.is_lt(t, h), o,
        (%esr : {Bool.not(_) == Nat.is_lt(t, h) : Bool}
          N.not_is_le(h, t)),
        Equal.sym(Bool, o, Nat.is_lt(t, h), eout))),
    (%Equal.sym(Bool, o, Nat.is_lt(t, h), eout) : {Bool.and(_, True{}) == Bool.and(_, Nat.is_lt(t, h)) : Bool}
      and_true_self(Nat.is_lt(t, h))))

def add_ft(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, hla: N.lt(la, h), hlb: N.lt(lb, h)) ->
  add_spec(False{}, True{}, sr, Nat.add(Nat.add(h, la), lb), h):
  +p = Nat.add(Nat.add(h, la), lb)
  +hp = le_h_left(h, la, lb)
  +off = in_range(p, h, h, hp,
    (%Equal.sym(Nat, Nat.sub(p, h), Nat.add(la, lb), sub_h_left(h, la, lb)) : N.lt(_, Nat.double(h))
      two_lt(la, lb, h, hla, hlb)))
  +o = Laws.signed_out(p, h, h)
  (Equal.trans(Bool, Bool.and(sr, Bool.not(sr)), False{}, o, and_not(sr), Equal.sym(Bool, o, False{}, off)),
    out_false_and(o, False{}, Nat.is_lt(p, h), off))

def add_tf(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, hla: N.lt(la, h), hlb: N.lt(lb, h)) ->
  add_spec(True{}, False{}, sr, Nat.add(la, Nat.add(h, lb)), h):
  +p = Nat.add(la, Nat.add(h, lb))
  +hp = N.le_trans(h, Nat.add(h, lb), p, N.le_add_right(h, lb), N.le_add_left(Nat.add(h, lb), la))
  +sp = Equal.trans(Nat, Nat.sub(p, h), Nat.sub(Nat.add(h, Nat.add(la, lb)), h), Nat.add(la, lb),
    Equal.cong(Nat, Nat, v => Nat.sub(v, h), p, Nat.add(h, Nat.add(la, lb)), N.add_left_comm(la, h, lb)),
    N.add_sub_cancel_left(h, Nat.add(la, lb)))
  +off = in_range(p, h, h, hp,
    (%Equal.sym(Nat, Nat.sub(p, h), Nat.add(la, lb), sp) : N.lt(_, Nat.double(h))
      two_lt(la, lb, h, hla, hlb)))
  +o = Laws.signed_out(p, h, h)
  (Equal.trans(Bool, Bool.and(Bool.not(sr), sr), False{}, o, not_and(sr), Equal.sym(Bool, o, False{}, off)),
    out_false_and(o, True{}, Nat.is_lt(p, h), off))

def add_core(sa: Bool, sb: Bool, +sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) ==
    Nat.mod(Nat.add(Nat.add(L.scale(sa, h), la), Nat.add(L.scale(sb, h), lb)), Nat.double(h)) : Nat}) ->
  add_spec(sa, sb, sr, Nat.add(Nat.add(L.scale(Bool.not(sa), h), la), Nat.add(L.scale(Bool.not(sb), h), lb)), h):
  match sa sb:
    case False{} False{}:
      add_ff(sr, h, la, lb, lr, hla, hlb, hlr, w)
    case True{} True{}:
      add_tt(sr, h, la, lb, lr, hla, hlb, hlr, w)
    case False{} True{}:
      add_ft(sr, h, la, lb, hla, hlb)
    case True{} False{}:
      add_tf(sr, h, la, lb, hla, hlb)

# The overflow tests read the top bit of (a ^ b) & (c ^ d).
def flag_top(+n: Nat, +a: Word(1n+n), +b: Word(1n+n), +c: Word(1n+n), +d: Word(1n+n)) ->
  {top(n, Word.and(1n+n, Word.xor(1n+n, a, b), Word.xor(1n+n, c, d))) ==
    Bool.and(Bool.xor(top(n, a), top(n, b)), Bool.xor(top(n, c), top(n, d))) : Bool}:
  %top_xor(n, a, b) : {top(n, Word.and(1n+n, Word.xor(1n+n, a, b), Word.xor(1n+n, c, d))) ==
    Bool.and(_, Bool.xor(top(n, c), top(n, d))) : Bool}
  %top_xor(n, c, d) : {top(n, Word.and(1n+n, Word.xor(1n+n, a, b), Word.xor(1n+n, c, d))) ==
    Bool.and(top(n, Word.xor(1n+n, a, b)), _) : Bool}
  top_and(n, Word.xor(1n+n, a, b), Word.xor(1n+n, c, d))

def wadd(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  add_spec(top(n, x), top(n, y), top(n, Word.add(1n+n, x, y)),
    Nat.add(Laws.signed_rank(n, x), Laws.signed_rank(n, y)), L.pow2(n)):
  +h = L.pow2(n)
  +r = Word.add(1n+n, x, y)
  +sx = top(n, x)
  +sy = top(n, y)
  +sr = top(n, r)
  +wsum : {Nat.add(L.scale(sr, h), low(n, r)) ==
      Nat.mod(Nat.add(Nat.add(L.scale(sx, h), low(n, x)), Nat.add(L.scale(sy, h), low(n, y))), Nat.double(h)) : Nat} = (
    %value_split(n, x) : {Nat.add(L.scale(sr, h), low(n, r)) ==
      Nat.mod(Nat.add(_, Nat.add(L.scale(sy, h), low(n, y))), Nat.double(h)) : Nat}
    %value_split(n, y) : {Nat.add(L.scale(sr, h), low(n, r)) ==
      Nat.mod(Nat.add(Word.to_nat(1n+n, x), _), Nat.double(h)) : Nat}
    %value_split(n, r) : {_ == Nat.mod(Nat.add(Word.to_nat(1n+n, x), Word.to_nat(1n+n, y)), Nat.double(h)) : Nat}
    L.word_add_mod(1n+n, x, y)
  )
  %Equal.sym(Nat, Laws.signed_rank(n, x), Nat.add(L.scale(Bool.not(sx), h), low(n, x)), rank_split(n, x)) :
    add_spec(sx, sy, sr, Nat.add(_, Laws.signed_rank(n, y)), h)
  %Equal.sym(Nat, Laws.signed_rank(n, y), Nat.add(L.scale(Bool.not(sy), h), low(n, y)), rank_split(n, y)) :
    add_spec(sx, sy, sr, Nat.add(Nat.add(L.scale(Bool.not(sx), h), low(n, x)), _), h)
  add_core(sx, sy, sr, h, low(n, x), low(n, y), low(n, r), low_lt(n, x), low_lt(n, y), low_lt(n, r), wsum)

# Checked and saturating results once the overflow flag f is known to be o,
# and the saturation side low agrees with below whenever o holds.
def sat64(low: Bool) ->
  {Int.I64{Int.Int.sat(low, 64n, True{})} == Bool.pick(Int.I64, low, Int.I64.MIN(), Int.I64.MAX()) : Int.I64}:
  match low:
    case True{}:
      {==}
    case False{}:
      {==}

def choice64(o: Bool, +low: Bool, +below: Bool, +r: Word(64n), el: {Bool.and(o, low) == Bool.and(o, below) : Bool}) ->
  {Int.I64.some(Int.Int.checked(64n, (o, r))) == Laws.checked_value(Int.I64, o, Int.I64{r}) : Maybe<&2, Int.I64>} &
  {Int.I64{Int.Int.saturate(64n, True{}, low, (o, r))} ==
    Laws.saturated(Int.I64, o, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{r}) : Int.I64}:
  match o:
    case False{}:
      ({==}, {==})
    case True{}:
      +e : {low == below : Bool} = el
      ({==}, (%e : {Int.I64{Int.Int.sat(low, 64n, True{})} == Bool.pick(Int.I64, _, Int.I64.MIN(), Int.I64.MAX()) : Int.I64}
        sat64(low)))

def finish64(+f: Bool, +o: Bool, +low: Bool, +below: Bool, +r: Word(64n), ef: {f == o : Bool},
  el: {Bool.and(o, low) == Bool.and(o, below) : Bool}) ->
  {Int.I64.some(Int.Int.checked(64n, (f, r))) == Laws.checked_value(Int.I64, o, Int.I64{r}) : Maybe<&2, Int.I64>} &
  {Int.I64{Int.Int.saturate(64n, True{}, low, (f, r))} ==
    Laws.saturated(Int.I64, o, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{r}) : Int.I64}:
  %Equal.sym(Bool, f, o, ef) :
    {Int.I64.some(Int.Int.checked(64n, (_, r))) == Laws.checked_value(Int.I64, o, Int.I64{r}) : Maybe<&2, Int.I64>} &
    {Int.I64{Int.Int.saturate(64n, True{}, low, (_, r))} ==
      Laws.saturated(Int.I64, o, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{r}) : Int.I64}
  choice64(o, low, below, r, el)

def sat32(low: Bool) ->
  {Int.I32{Int.S32.sat(low)} == Bool.pick(Int.I32, low, Int.I32.MIN(), Int.I32.MAX()) : Int.I32}:
  match low:
    case True{}:
      {==}
    case False{}:
      {==}

def choice32(o: Bool, +low: Bool, +below: Bool, +r: Word(32n), el: {Bool.and(o, low) == Bool.and(o, below) : Bool}) ->
  {Int.I32.some(Int.Nar.opt(o, U32{r})) == Laws.checked_value(Int.I32, o, Int.I32{U32{r}}) : Maybe<&2, Int.I32>} &
  {Int.I32{Int.S32.saturate(low, (o, U32{r}))} ==
    Laws.saturated(Int.I32, o, below, Int.I32.MIN(), Int.I32.MAX(), Int.I32{U32{r}}) : Int.I32}:
  match o:
    case False{}:
      ({==}, {==})
    case True{}:
      +e : {low == below : Bool} = el
      ({==}, (%e : {Int.I32{Int.S32.sat(low)} == Bool.pick(Int.I32, _, Int.I32.MIN(), Int.I32.MAX()) : Int.I32}
        sat32(low)))

def finish32(+f: Bool, +o: Bool, +low: Bool, +below: Bool, +r: Word(32n), ef: {f == o : Bool},
  el: {Bool.and(o, low) == Bool.and(o, below) : Bool}) ->
  {Int.I32.some(Int.Nar.opt(f, U32{r})) == Laws.checked_value(Int.I32, o, Int.I32{U32{r}}) : Maybe<&2, Int.I32>} &
  {Int.I32{Int.S32.saturate(low, (f, U32{r}))} ==
    Laws.saturated(Int.I32, o, below, Int.I32.MIN(), Int.I32.MAX(), Int.I32{U32{r}}) : Int.I32}:
  %Equal.sym(Bool, f, o, ef) :
    {Int.I32.some(Int.Nar.opt(_, U32{r})) == Laws.checked_value(Int.I32, o, Int.I32{U32{r}}) : Maybe<&2, Int.I32>} &
    {Int.I32{Int.S32.saturate(low, (_, U32{r}))} ==
      Laws.saturated(Int.I32, o, below, Int.I32.MIN(), Int.I32.MAX(), Int.I32{U32{r}}) : Int.I32}
  choice32(o, low, below, r, el)

# I32's sign test compares with MIN, which reads the top bit.
def neg32(+w: Word(32n)) -> {Int.S32.is_neg(U32{w}) == top(31n, w) : Bool}:
  ge_top(31n, w)

def msb64(+w: Word(64n)) -> {Int.Int.msb(64n, w) == top(63n, w) : Bool}:
  msb_top(63n, False{}, w)

# The law instances keep 2^(width-1) as the variable h: the checker must never
# compare two terms that hold an unfolded 2^63 (bendlang/bend#1071, #1488).
def i64_add_go(+x: Word(64n), +y: Word(64n), +h: Nat,
  spec: add_spec(top(63n, x), top(63n, y), top(63n, Word.add(64n, x, y)),
    Nat.add(Laws.signed_rank(63n, x), Laws.signed_rank(63n, y)), h)) ->
  {Int.I64.checked_add(Int.I64{x}, Int.I64{y}) ==
    Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h, h),
      Int.I64.add(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_add(Int.I64{x}, Int.I64{y}) ==
    Laws.saturated(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h, h),
      Nat.is_lt(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h),
      Int.I64.MIN(), Int.I64.MAX(), Int.I64.add(Int.I64{x}, Int.I64{y})) : Int.I64}:
  (ef, el) = spec
  +r = Word.add(64n, x, y)
  +w = Word.and(64n, Word.xor(64n, x, r), Word.xor(64n, y, r))
  +p = Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}))
  +o = Laws.signed_out(p, h, h)
  finish64(Int.Int.msb(64n, w), o, Int.Int.msb(64n, x), Nat.is_lt(p, h), r,
    Equal.trans(Bool, Int.Int.msb(64n, w), top(63n, w), o, msb64(w),
      Equal.trans(Bool, top(63n, w), Bool.and(Bool.xor(top(63n, x), top(63n, r)), Bool.xor(top(63n, y), top(63n, r))), o,
        flag_top(63n, x, r, y, r), ef)),
    (%Equal.sym(Bool, Int.Int.msb(64n, x), top(63n, x), msb64(x)) : {Bool.and(o, _) == Bool.and(o, Nat.is_lt(p, h)) : Bool}
      el))

def Laws.i64_add_overflow_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_add_go(x, y, L.pow2(63n), wadd(63n, x, y))

def i32_add_go(+x: Word(32n), +y: Word(32n), +h: Nat,
  spec: add_spec(top(31n, x), top(31n, y), top(31n, Word.add(32n, x, y)),
    Nat.add(Laws.signed_rank(31n, x), Laws.signed_rank(31n, y)), h)) ->
  {Int.I32.checked_add(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.checked_value(Int.I32, Laws.signed_out(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}})), h, h),
      Int.I32.add(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>} &
  {Int.I32.saturating_add(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.saturated(Int.I32, Laws.signed_out(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}})), h, h),
      Nat.is_lt(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}})), h),
      Int.I32.MIN(), Int.I32.MAX(), Int.I32.add(Int.I32{U32{x}}, Int.I32{U32{y}})) : Int.I32}:
  (ef, el) = spec
  +r = Word.add(32n, x, y)
  +w = Word.and(32n, Word.xor(32n, x, r), Word.xor(32n, y, r))
  +p = Nat.add(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}))
  +o = Laws.signed_out(p, h, h)
  finish32(Int.S32.is_neg(U32{w}), o, Int.S32.is_neg(U32{x}), Nat.is_lt(p, h), r,
    Equal.trans(Bool, Int.S32.is_neg(U32{w}), top(31n, w), o, neg32(w),
      Equal.trans(Bool, top(31n, w), Bool.and(Bool.xor(top(31n, x), top(31n, r)), Bool.xor(top(31n, y), top(31n, r))), o,
        flag_top(31n, x, r, y, r), ef)),
    (%Equal.sym(Bool, Int.S32.is_neg(U32{x}), top(31n, x), neg32(x)) : {Bool.and(o, _) == Bool.and(o, Nat.is_lt(p, h)) : Bool}
      el))

def Laws.i32_add_overflow_int(a, b):
  match a b:
    case Int.I32{U32{+x}} Int.I32{U32{+y}}:
      i32_add_go(x, y, L.pow2(31n), wadd(31n, x, y))

# Subtraction: a - b leaves the range only when the operand signs differ and
# the result sign differs from a's.
def sub_spec(+sa: Bool, +sb: Bool, +sr: Bool, +p: Nat, +q: Nat, +h: Nat) -> Type:
  {Bool.and(Bool.xor(sa, sb), Bool.xor(sa, sr)) == Laws.signed_out(p, q, h) : Bool} &
  {Bool.and(Laws.signed_out(p, q, h), sa) == Bool.and(Laws.signed_out(p, q, h), Nat.is_lt(p, q)) : Bool}

def lt_twice(+a: Nat, +h: Nat, ha: N.lt(a, h)) -> N.lt(Nat.add(a, h), Nat.double(h)):
  %N.double_eq_add_sym(h) : N.lt(Nat.add(a, h), _)
  N.add_lt_add_right(a, h, h, ha)

def le_under(+b: Nat, +a: Nat, +h: Nat, hb: N.lt(b, h)) -> N.le(b, Nat.add(a, h)):
  N.le_trans(b, h, Nat.add(a, h), N.le_of_lt(b, h, hb), N.le_add_left(h, a))

# Both signs equal: the difference stays within (-2^(w-1), 2^(w-1)).
def diff_in(+u: Nat, +b: Nat, +c: Nat, +d: Nat, +h: Nat, hc: N.lt(c, Nat.double(h)),
  e: {Nat.sub(u, b) == Nat.sub(c, d) : Nat}, hu: N.le(b, u)) ->
  {Laws.signed_out(u, b, h) == False{} : Bool}:
  in_range(u, b, h, hu,
    (%Equal.sym(Nat, Nat.sub(u, b), Nat.sub(c, d), e) : N.lt(_, Nat.double(h))
      N.lt_of_le_of_lt(Nat.sub(c, d), c, Nat.double(h), N.sub_le(c, d), hc)))

def sub_ff(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, hla: N.lt(la, h), hlb: N.lt(lb, h)) ->
  sub_spec(False{}, False{}, sr, Nat.add(Nat.add(h, la), h), Nat.add(h, lb), h):
  +p = Nat.add(Nat.add(h, la), h)
  +q = Nat.add(h, lb)
  +c = Nat.add(la, h)
  +ep : {p == Nat.add(h, c) : Nat} = N.add_assoc(h, la, h)
  +hq : N.le(q, p) = (
    %Equal.sym(Nat, p, Nat.add(h, c), ep) : N.le(q, _)
    N.add_le_add_left(lb, c, h, le_under(lb, la, h, hlb))
  )
  +off = diff_in(p, q, c, lb, h, lt_twice(la, h, hla),
    (%Equal.sym(Nat, p, Nat.add(h, c), ep) : {Nat.sub(_, q) == Nat.sub(c, lb) : Nat}
      N.add_sub_add_left(h, c, lb)), hq)
  +o = Laws.signed_out(p, q, h)
  (Equal.sym(Bool, o, False{}, off), out_false_and(o, False{}, Nat.is_lt(p, q), off))

def sub_tt(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, hla: N.lt(la, h), hlb: N.lt(lb, h)) ->
  sub_spec(True{}, True{}, sr, Nat.add(la, h), lb, h):
  +p = Nat.add(la, h)
  +off = diff_in(p, lb, p, lb, h, lt_twice(la, h, hla), {==}, le_under(lb, la, h, hlb))
  +o = Laws.signed_out(p, lb, h)
  (Equal.sym(Bool, o, False{}, off), out_false_and(o, True{}, Nat.is_lt(p, lb), off))

def sub_ft(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) == Laws.wrap_sub(la, Nat.add(h, lb), Nat.double(h)) : Nat}) ->
  sub_spec(False{}, True{}, sr, Nat.add(Nat.add(h, la), h), lb, h):
  +p = Nat.add(Nat.add(h, la), h)
  +c = Nat.add(h, la)
  +e = Nat.sub(c, lb)
  +hc : N.le(lb, c) = N.le_trans(lb, h, c, N.le_of_lt(lb, h, hlb), N.le_add_right(h, la))
  +borrow : {Nat.is_lt(la, Nat.add(h, lb)) == True{} : Bool} =
    N.lt_of_lt_of_le(la, h, Nat.add(h, lb), hla, N.le_add_right(h, lb))
  +ew : {Laws.wrap_sub(la, Nat.add(h, lb), Nat.double(h)) == e : Nat} = (
    %Equal.sym(Bool, Nat.is_lt(la, Nat.add(h, lb)), True{}, borrow) :
      {Bool.pick(Nat, _, Nat.sub(Nat.add(la, Nat.double(h)), Nat.add(h, lb)), Nat.sub(la, Nat.add(h, lb))) == e : Nat}
    %N.double_eq_add_sym(h) : {Nat.sub(Nat.add(la, _), Nat.add(h, lb)) == e : Nat}
    %N.add_left_comm_sym(la, h, h) : {Nat.sub(_, Nat.add(h, lb)) == e : Nat}
    %N.add_sub_add_left_sym(h, Nat.add(la, h), lb) : {_ == e : Nat}
    Equal.cong(Nat, Nat, v => Nat.sub(v, lb), Nat.add(la, h), c, N.add_comm(la, h))
  )
  +esr = sign_at(sr, h, lr, e, hlr, Equal.trans(Nat, Nat.add(L.scale(sr, h), lr),
    Laws.wrap_sub(la, Nat.add(h, lb), Nat.double(h)), e, w, ew))
  +hq : N.le(lb, p) = N.le_trans(lb, c, p, hc, N.le_add_right(c, h))
  +sp : {Nat.sub(p, lb) == Nat.add(h, e) : Nat} = (
    %N.add_comm_sym(c, h) : {Nat.sub(_, lb) == Nat.add(h, e) : Nat}
    N.add_sub_assoc(lb, c, hc, h)
  )
  +eout : {Laws.signed_out(p, lb, h) == Nat.is_le(h, e) : Bool} = (
    %Equal.sym(Bool, Nat.is_lt(p, lb), False{}, N.not_lt_of_le(lb, p, hq)) :
      {Bool.or(_, Bool.not(Nat.is_lt(Nat.sub(p, lb), Nat.double(h)))) == Nat.is_le(h, e) : Bool}
    %Equal.sym(Nat, Nat.sub(p, lb), Nat.add(h, e), sp) :
      {Bool.or(False{}, Bool.not(Nat.is_lt(_, Nat.double(h)))) == Nat.is_le(h, e) : Bool}
    %N.double_eq_add_sym(h) : {Bool.or(False{}, Bool.not(Nat.is_lt(Nat.add(h, e), _))) == Nat.is_le(h, e) : Bool}
    %N.add_lt_add_iff_left(h, e, h) : {Bool.or(False{}, Bool.not(_)) == Nat.is_le(h, e) : Bool}
    N.not_is_lt(e, h)
  )
  +o = Laws.signed_out(p, lb, h)
  (Equal.trans(Bool, sr, Nat.is_le(h, e), o, Equal.sym(Bool, Nat.is_le(h, e), sr, esr), Equal.sym(Bool, o, Nat.is_le(h, e), eout)),
    below_false(p, lb, o, hq))

def sub_tf(+sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) == Laws.wrap_sub(Nat.add(h, la), lb, Nat.double(h)) : Nat}) ->
  sub_spec(True{}, False{}, sr, Nat.add(la, h), Nat.add(h, lb), h):
  +p = Nat.add(la, h)
  +q = Nat.add(h, lb)
  +c = Nat.add(h, la)
  +e = Nat.sub(c, lb)
  +hc : N.le(lb, c) = N.le_trans(lb, h, c, N.le_of_lt(lb, h, hlb), N.le_add_right(h, la))
  +ew : {Laws.wrap_sub(c, lb, Nat.double(h)) == e : Nat} = (
    %Equal.sym(Bool, Nat.is_lt(c, lb), False{}, N.not_lt_of_le(lb, c, hc)) :
      {Bool.pick(Nat, _, Nat.sub(Nat.add(c, Nat.double(h)), lb), e) == e : Nat}
    {==}
  )
  +esr = sign_at(sr, h, lr, e, hlr, Equal.trans(Nat, Nat.add(L.scale(sr, h), lr), Laws.wrap_sub(c, lb, Nat.double(h)), e, w, ew))
  # e < h exactly when la < lb, and so does p < q.
  +ee : {Nat.is_lt(e, h) == Nat.is_lt(la, lb) : Bool} = (
    %N.add_lt_add_iff_right_sym(e, h, lb) : {_ == Nat.is_lt(la, lb) : Bool}
    %Equal.sym(Nat, Nat.add(e, lb), c, N.sub_add_cancel(c, lb, hc)) : {Nat.is_lt(_, q) == Nat.is_lt(la, lb) : Bool}
    N.add_lt_add_iff_left_sym(h, la, lb)
  )
  +epq : {Nat.is_lt(p, q) == Nat.is_lt(la, lb) : Bool} = (
    %N.add_comm(h, la) : {Nat.is_lt(_, q) == Nat.is_lt(la, lb) : Bool}
    N.add_lt_add_iff_left_sym(h, la, lb)
  )
  +eout : {Laws.signed_out(p, q, h) == Nat.is_lt(p, q) : Bool} = (
    %Equal.sym(Bool, Nat.is_lt(Nat.sub(p, q), Nat.double(h)), True{},
      N.lt_of_le_of_lt(Nat.sub(p, q), p, Nat.double(h), N.sub_le(p, q), lt_twice(la, h, hla))) :
      {Bool.or(Nat.is_lt(p, q), Bool.not(_)) == Nat.is_lt(p, q) : Bool}
    or_false(Nat.is_lt(p, q))
  )
  +o = Laws.signed_out(p, q, h)
  (Equal.trans(Bool, Bool.not(sr), Nat.is_lt(la, lb), o,
      (%esr : {Bool.not(_) == Nat.is_lt(la, lb) : Bool}
        %N.not_is_le_sym(h, e) : {_ == Nat.is_lt(la, lb) : Bool}
        ee),
      Equal.sym(Bool, o, Nat.is_lt(la, lb), Equal.trans(Bool, o, Nat.is_lt(p, q), Nat.is_lt(la, lb), eout, epq))),
    (%Equal.sym(Bool, o, Nat.is_lt(p, q), eout) : {Bool.and(_, True{}) == Bool.and(_, Nat.is_lt(p, q)) : Bool}
      and_true_self(Nat.is_lt(p, q))))

def sub_core(sa: Bool, sb: Bool, +sr: Bool, +h: Nat, +la: Nat, +lb: Nat, +lr: Nat,
  hla: N.lt(la, h), hlb: N.lt(lb, h), hlr: N.lt(lr, h),
  w: {Nat.add(L.scale(sr, h), lr) ==
    Laws.wrap_sub(Nat.add(L.scale(sa, h), la), Nat.add(L.scale(sb, h), lb), Nat.double(h)) : Nat}) ->
  sub_spec(sa, sb, sr, Nat.add(Nat.add(L.scale(Bool.not(sa), h), la), h), Nat.add(L.scale(Bool.not(sb), h), lb), h):
  match sa sb:
    case False{} False{}:
      sub_ff(sr, h, la, lb, hla, hlb)
    case True{} True{}:
      sub_tt(sr, h, la, lb, hla, hlb)
    case False{} True{}:
      sub_ft(sr, h, la, lb, lr, hla, hlb, hlr, w)
    case True{} False{}:
      sub_tf(sr, h, la, lb, lr, hla, hlb, hlr, w)

def wsub(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  sub_spec(top(n, x), top(n, y), top(n, Word.sub(1n+n, x, y)),
    Nat.add(Laws.signed_rank(n, x), L.pow2(n)), Laws.signed_rank(n, y), L.pow2(n)):
  +h = L.pow2(n)
  +r = Word.sub(1n+n, x, y)
  +sx = top(n, x)
  +sy = top(n, y)
  +sr = top(n, r)
  +wdiff : {Nat.add(L.scale(sr, h), low(n, r)) ==
      Laws.wrap_sub(Nat.add(L.scale(sx, h), low(n, x)), Nat.add(L.scale(sy, h), low(n, y)), Nat.double(h)) : Nat} = (
    %value_split(n, x) : {Nat.add(L.scale(sr, h), low(n, r)) ==
      Laws.wrap_sub(_, Nat.add(L.scale(sy, h), low(n, y)), Nat.double(h)) : Nat}
    %value_split(n, y) : {Nat.add(L.scale(sr, h), low(n, r)) == Laws.wrap_sub(Word.to_nat(1n+n, x), _, Nat.double(h)) : Nat}
    %value_split(n, r) : {_ == Laws.wrap_sub(Word.to_nat(1n+n, x), Word.to_nat(1n+n, y), Nat.double(h)) : Nat}
    Sub.word_sub_residue(1n+n, x, y)
  )
  %Equal.sym(Nat, Laws.signed_rank(n, x), Nat.add(L.scale(Bool.not(sx), h), low(n, x)), rank_split(n, x)) :
    sub_spec(sx, sy, sr, Nat.add(_, h), Laws.signed_rank(n, y), h)
  %Equal.sym(Nat, Laws.signed_rank(n, y), Nat.add(L.scale(Bool.not(sy), h), low(n, y)), rank_split(n, y)) :
    sub_spec(sx, sy, sr, Nat.add(Nat.add(L.scale(Bool.not(sx), h), low(n, x)), h), _, h)
  sub_core(sx, sy, sr, h, low(n, x), low(n, y), low(n, r), low_lt(n, x), low_lt(n, y), low_lt(n, r), wdiff)

def i64_sub_go(+x: Word(64n), +y: Word(64n), +h: Nat,
  spec: sub_spec(top(63n, x), top(63n, y), top(63n, Word.sub(64n, x, y)),
    Nat.add(Laws.signed_rank(63n, x), h), Laws.signed_rank(63n, y), h)) ->
  {Int.I64.checked_sub(Int.I64{x}, Int.I64{y}) ==
    Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y}), h),
      Int.I64.sub(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_sub(Int.I64{x}, Int.I64{y}) ==
    Laws.saturated(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y}), h),
      Nat.is_lt(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y})),
      Int.I64.MIN(), Int.I64.MAX(), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Int.I64}:
  (ef, el) = spec
  +r = Word.sub(64n, x, y)
  +w = Word.and(64n, Word.xor(64n, x, y), Word.xor(64n, x, r))
  +p = Nat.add(Laws.i64_rank(Int.I64{x}), h)
  +q = Laws.i64_rank(Int.I64{y})
  +o = Laws.signed_out(p, q, h)
  finish64(Int.Int.msb(64n, w), o, Int.Int.msb(64n, x), Nat.is_lt(p, q), r,
    Equal.trans(Bool, Int.Int.msb(64n, w), top(63n, w), o, msb64(w),
      Equal.trans(Bool, top(63n, w), Bool.and(Bool.xor(top(63n, x), top(63n, y)), Bool.xor(top(63n, x), top(63n, r))), o,
        flag_top(63n, x, y, x, r), ef)),
    (%Equal.sym(Bool, Int.Int.msb(64n, x), top(63n, x), msb64(x)) : {Bool.and(o, _) == Bool.and(o, Nat.is_lt(p, q)) : Bool}
      el))

def Laws.i64_sub_overflow_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_sub_go(x, y, L.pow2(63n), wsub(63n, x, y))

def i32_sub_go(+x: Word(32n), +y: Word(32n), +h: Nat,
  spec: sub_spec(top(31n, x), top(31n, y), top(31n, Word.sub(32n, x, y)),
    Nat.add(Laws.signed_rank(31n, x), h), Laws.signed_rank(31n, y), h)) ->
  {Int.I32.checked_sub(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.checked_value(Int.I32, Laws.signed_out(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), h), Laws.i32_rank(Int.I32{U32{y}}), h),
      Int.I32.sub(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>} &
  {Int.I32.saturating_sub(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.saturated(Int.I32, Laws.signed_out(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), h), Laws.i32_rank(Int.I32{U32{y}}), h),
      Nat.is_lt(Nat.add(Laws.i32_rank(Int.I32{U32{x}}), h), Laws.i32_rank(Int.I32{U32{y}})),
      Int.I32.MIN(), Int.I32.MAX(), Int.I32.sub(Int.I32{U32{x}}, Int.I32{U32{y}})) : Int.I32}:
  (ef, el) = spec
  +r = Word.sub(32n, x, y)
  +w = Word.and(32n, Word.xor(32n, x, y), Word.xor(32n, x, r))
  +p = Nat.add(Laws.i32_rank(Int.I32{U32{x}}), h)
  +q = Laws.i32_rank(Int.I32{U32{y}})
  +o = Laws.signed_out(p, q, h)
  finish32(Int.S32.is_neg(U32{w}), o, Int.S32.is_neg(U32{x}), Nat.is_lt(p, q), r,
    Equal.trans(Bool, Int.S32.is_neg(U32{w}), top(31n, w), o, neg32(w),
      Equal.trans(Bool, top(31n, w), Bool.and(Bool.xor(top(31n, x), top(31n, y)), Bool.xor(top(31n, x), top(31n, r))), o,
        flag_top(31n, x, y, x, r), ef)),
    (%Equal.sym(Bool, Int.S32.is_neg(U32{x}), top(31n, x), neg32(x)) : {Bool.and(o, _) == Bool.and(o, Nat.is_lt(p, q)) : Bool}
      el))

def Laws.i32_sub_overflow_int(a, b):
  match a b:
    case Int.I32{U32{+x}} Int.I32{U32{+y}}:
      i32_sub_go(x, y, L.pow2(31n), wsub(31n, x, y))
