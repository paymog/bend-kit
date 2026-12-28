# Generated from int/halves-ops-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.1.0/int.bend as New
import ../word-model.bend as M
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ./halves-div-proof.bend as D
import ./halves-mul-proof.bend as Mul
import ../mul-core-proof.bend as Over
import ../../lemmas/lemmas.bend as L

# Each W64 operation has the definition of the bit-list operation of the same
# name, so its refinement follows from the primitives by rewriting.
def bits(o: Bool & New.W64) -> Bool & Word(64n):
  (ov, r) = o
  (ov, H.word(r))

def bits_maybe(m: Maybe<&2, New.W64>) -> Maybe<&2, Word(64n)>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      Some{H.word(w)}

def ref_min(s: Bool) -> {H.word(New.W64.min(s)) == M.Int.min(64n, s) : Word(64n)}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_max(s: Bool) -> {H.word(New.W64.max(s)) == M.Int.max(64n, s) : Word(64n)}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_cmp(s: Bool, +a: New.W64, +b: New.W64) -> {New.W64.cmp(s, a, b) == M.Int.cmp(64n, s, H.word(a), H.word(b)) : Cmp}:
  match s:
    case True{}:
      +m = New.W64.min(True{})
      %H.ref_xor(a, m) : {New.W64.cmp(True{}, a, b) == Word.cmp(64n, _, Word.xor(64n, H.word(b), H.word(m))) : Cmp}
      %H.ref_xor(b, m) : {New.W64.cmp(True{}, a, b) == Word.cmp(64n, H.word(New.W64.xor(a, m)), _) : Cmp}
      H.ref_ucmp(New.W64.xor(a, m), New.W64.xor(b, m))
    case False{}:
      H.ref_ucmp(a, b)

def ref_is_eq(+a: New.W64, +b: New.W64) -> {New.W64.is_eq(a, b) == M.Int.is_eq(64n, H.word(a), H.word(b)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq, New.W64.ucmp(a, b), Word.cmp(64n, H.word(a), H.word(b)), H.ref_ucmp(a, b))

def ref_is_zero(+a: New.W64) -> {New.W64.is_zero(a) == M.Int.is_zero(64n, H.word(a)) : Bool}:
  ref_is_eq(a, New.W64{0, 0})

def ref_abs(+a: New.W64) -> {H.word(New.W64.abs(a)) == M.Int.abs(64n, H.word(a)) : Word(64n)}:
  %Shift.ref_msb(a) : {H.word(New.W64.abs(a)) == M.Int.neg_if(64n, _, H.word(a)) : Word(64n)}
  H.ref_neg_if(New.W64.msb(a), a)

# Division
# --------

def ref_fix(+na: Bool, +nb: Bool, qr: New.W64 & New.W64) ->
  {D.pair(New.W64.sdivmod.fix(na, nb, qr)) == M.Int.sdivmod.fix(64n, na, nb, D.pair(qr)) : Word(64n) & Word(64n)}:
  (+q, +r) = qr
  %H.ref_neg_if(Bool.xor(na, nb), q) :
    {(H.word(New.W64.neg_if(Bool.xor(na, nb), q)), H.word(New.W64.neg_if(na, r))) == (_, M.Int.neg_if(64n, na, H.word(r))) : Word(64n) & Word(64n)}
  %H.ref_neg_if(na, r) :
    {(H.word(New.W64.neg_if(Bool.xor(na, nb), q)), H.word(New.W64.neg_if(na, r))) == (H.word(New.W64.neg_if(Bool.xor(na, nb), q)), _) : Word(64n) & Word(64n)}
  {==}

def ref_sdivmod(+a: New.W64, +b: New.W64) ->
  {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) == M.Int.divmod.if(False{}, True{}, 64n, H.word(a), H.word(b)) : Word(64n) & Word(64n)}:
  %Shift.ref_msb(a) : {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) ==
    M.Int.sdivmod.fix(64n, _, M.Int.msb(64n, H.word(b)), M.Int.udivmod.go(64n, M.Int.abs(64n, H.word(a)), 64n, M.Int.abs(64n, H.word(b)))) : Word(64n) & Word(64n)}
  %Shift.ref_msb(b) : {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) ==
    M.Int.sdivmod.fix(64n, New.W64.msb(a), _, M.Int.udivmod.go(64n, M.Int.abs(64n, H.word(a)), 64n, M.Int.abs(64n, H.word(b)))) : Word(64n) & Word(64n)}
  %ref_abs(a) : {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) ==
    M.Int.sdivmod.fix(64n, New.W64.msb(a), New.W64.msb(b), M.Int.udivmod.go(64n, _, 64n, M.Int.abs(64n, H.word(b)))) : Word(64n) & Word(64n)}
  %ref_abs(b) : {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) ==
    M.Int.sdivmod.fix(64n, New.W64.msb(a), New.W64.msb(b), M.Int.udivmod.go(64n, H.word(New.W64.abs(a)), 64n, _)) : Word(64n) & Word(64n)}
  %D.ref_udivmod(New.W64.abs(a), New.W64.abs(b)) : {D.pair(New.W64.divmod.if(False{}, True{}, a, b)) ==
    M.Int.sdivmod.fix(64n, New.W64.msb(a), New.W64.msb(b), _) : Word(64n) & Word(64n)}
  ref_fix(New.W64.msb(a), New.W64.msb(b), New.W64.udivmod(64n, New.W64.abs(a), New.W64.abs(b)))

def ref_divmod_if(z: Bool, s: Bool, +a: New.W64, +b: New.W64) ->
  {D.pair(New.W64.divmod.if(z, s, a, b)) == M.Int.divmod.if(z, s, 64n, H.word(a), H.word(b)) : Word(64n) & Word(64n)}:
  match z s:
    case True{} _:
      {==}
    case False{} True{}:
      ref_sdivmod(a, b)
    case False{} False{}:
      D.ref_udivmod(a, b)

def ref_divmod(+s: Bool, +a: New.W64, +b: New.W64) ->
  {D.pair(New.W64.divmod(s, a, b)) == M.Int.divmod(64n, s, H.word(a), H.word(b)) : Word(64n) & Word(64n)}:
  %ref_is_zero(b) : {D.pair(New.W64.divmod(s, a, b)) == M.Int.divmod.if(_, s, 64n, H.word(a), H.word(b)) : Word(64n) & Word(64n)}
  ref_divmod_if(New.W64.is_zero(b), s, a, b)

def fst_pair(p: New.W64 & New.W64) -> {H.word(New.W64.fst(p)) == M.Int.fst(64n, D.pair(p)) : Word(64n)}:
  (q, r) = p
  {==}

def snd_pair(p: New.W64 & New.W64) -> {H.word(New.W64.snd(p)) == M.Int.snd(64n, D.pair(p)) : Word(64n)}:
  (q, r) = p
  {==}

def ref_div(+s: Bool, +a: New.W64, +b: New.W64) -> {H.word(New.W64.div(s, a, b)) == M.Int.div(64n, s, H.word(a), H.word(b)) : Word(64n)}:
  %ref_divmod(s, a, b) : {H.word(New.W64.div(s, a, b)) == M.Int.fst(64n, _) : Word(64n)}
  fst_pair(New.W64.divmod(s, a, b))

def ref_mod(+s: Bool, +a: New.W64, +b: New.W64) -> {H.word(New.W64.mod(s, a, b)) == M.Int.mod(64n, s, H.word(a), H.word(b)) : Word(64n)}:
  %ref_divmod(s, a, b) : {H.word(New.W64.mod(s, a, b)) == M.Int.snd(64n, _) : Word(64n)}
  snd_pair(New.W64.divmod(s, a, b))

# Overflow
# --------

def ref_min_neg1(s: Bool, +a: New.W64, +b: New.W64) -> {New.W64.min_neg1(s, a, b) == M.Int.min_neg1(64n, s, H.word(a), H.word(b)) : Bool}:
  match s:
    case True{}:
      %ref_is_eq(a, New.W64.min(True{})) :
        {New.W64.min_neg1(True{}, a, b) == Bool.and(_, M.Int.is_eq(64n, H.word(b), H.word(New.W64.max(False{})))) : Bool}
      %ref_is_eq(b, New.W64.max(False{})) :
        {New.W64.min_neg1(True{}, a, b) == Bool.and(New.W64.is_eq(a, New.W64.min(True{})), _) : Bool}
      {==}
    case False{}:
      {==}

def ref_div_ov(+s: Bool, +a: New.W64, +b: New.W64) -> {New.W64.div_ov(s, a, b) == M.Int.div_ov(64n, s, H.word(a), H.word(b)) : Bool}:
  %ref_is_zero(b) : {New.W64.div_ov(s, a, b) == Bool.or(_, M.Int.min_neg1(64n, s, H.word(a), H.word(b))) : Bool}
  %ref_min_neg1(s, a, b) : {New.W64.div_ov(s, a, b) == Bool.or(New.W64.is_zero(b), _) : Bool}
  {==}

# The sign test on (a ^ c) & (b ^ d).
def ref_flag(+a: New.W64, +c: New.W64, +b: New.W64, +d: New.W64) ->
  {New.W64.msb(New.W64.and(New.W64.xor(a, c), New.W64.xor(b, d))) ==
    M.Int.msb(64n, Word.and(64n, Word.xor(64n, H.word(a), H.word(c)), Word.xor(64n, H.word(b), H.word(d)))) : Bool}:
  +l = New.W64.msb(New.W64.and(New.W64.xor(a, c), New.W64.xor(b, d)))
  %H.ref_xor(a, c) : {l == M.Int.msb(64n, Word.and(64n, _, Word.xor(64n, H.word(b), H.word(d)))) : Bool}
  %H.ref_xor(b, d) : {l == M.Int.msb(64n, Word.and(64n, H.word(New.W64.xor(a, c)), _)) : Bool}
  %H.ref_and(New.W64.xor(a, c), New.W64.xor(b, d)) : {l == M.Int.msb(64n, _) : Bool}
  Shift.ref_msb(New.W64.and(New.W64.xor(a, c), New.W64.xor(b, d)))

def ref_lt(+a: New.W64, +b: New.W64) -> {Cmp.is_lt(New.W64.ucmp(a, b)) == Cmp.is_lt(Word.cmp(64n, H.word(a), H.word(b))) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_lt, New.W64.ucmp(a, b), Word.cmp(64n, H.word(a), H.word(b)), H.ref_ucmp(a, b))

def flagged(+x: Bool, +y: Bool, +r: Word(64n), e: {x == y : Bool}) -> {(x, r) == (y, r) : Bool & Word(64n)}:
  %e : {(x, r) == (_, r) : Bool & Word(64n)}
  {==}

def ref_add_go(s: Bool, +a: New.W64, +b: New.W64, +r: New.W64) ->
  {bits(New.W64.add_ov.go(s, a, b, r)) == M.Int.add_ov.go(64n, s, H.word(a), H.word(b), H.word(r)) : Bool & Word(64n)}:
  match s:
    case True{}:
      flagged(New.W64.msb(New.W64.and(New.W64.xor(a, r), New.W64.xor(b, r))),
        M.Int.msb(64n, Word.and(64n, Word.xor(64n, H.word(a), H.word(r)), Word.xor(64n, H.word(b), H.word(r)))), H.word(r), ref_flag(a, r, b, r))
    case False{}:
      flagged(Cmp.is_lt(New.W64.ucmp(r, a)), Cmp.is_lt(Word.cmp(64n, H.word(r), H.word(a))), H.word(r), ref_lt(r, a))

def ref_add_ov(+s: Bool, +a: New.W64, +b: New.W64) -> {bits(New.W64.add_ov(s, a, b)) == M.Int.add_ov(64n, s, H.word(a), H.word(b)) : Bool & Word(64n)}:
  %H.ref_add(a, b) : {bits(New.W64.add_ov(s, a, b)) == M.Int.add_ov.go(64n, s, H.word(a), H.word(b), _) : Bool & Word(64n)}
  ref_add_go(s, a, b, New.W64.add(a, b))

def ref_sub_go(s: Bool, +a: New.W64, +b: New.W64, +r: New.W64) ->
  {bits(New.W64.sub_ov.go(s, a, b, r)) == M.Int.sub_ov.go(64n, s, H.word(a), H.word(b), H.word(r)) : Bool & Word(64n)}:
  match s:
    case True{}:
      flagged(New.W64.msb(New.W64.and(New.W64.xor(a, b), New.W64.xor(a, r))),
        M.Int.msb(64n, Word.and(64n, Word.xor(64n, H.word(a), H.word(b)), Word.xor(64n, H.word(a), H.word(r)))), H.word(r), ref_flag(a, b, a, r))
    case False{}:
      flagged(Cmp.is_lt(New.W64.ucmp(a, b)), Cmp.is_lt(Word.cmp(64n, H.word(a), H.word(b))), H.word(r), ref_lt(a, b))

def ref_sub_ov(+s: Bool, +a: New.W64, +b: New.W64) -> {bits(New.W64.sub_ov(s, a, b)) == M.Int.sub_ov(64n, s, H.word(a), H.word(b)) : Bool & Word(64n)}:
  %H.ref_sub(a, b) : {bits(New.W64.sub_ov(s, a, b)) == M.Int.sub_ov.go(64n, s, H.word(a), H.word(b), _) : Bool & Word(64n)}
  ref_sub_go(s, a, b, New.W64.sub(a, b))

def ref_mul_signed(+a: New.W64, +b: New.W64, +r: New.W64) ->
  {bits(New.W64.mul_ov.go(True{}, a, b, r)) == M.Int.mul_ov.go(64n, True{}, H.word(a), H.word(b), H.word(r)) : Bool & Word(64n)}:
  %ref_is_zero(b) : {bits(New.W64.mul_ov.go(True{}, a, b, r)) == (Bool.or(Bool.and(Bool.not(_), Bool.not(M.Int.is_eq(64n, M.Int.div(64n, True{}, H.word(r), H.word(b)), H.word(a)))),
    M.Int.min_neg1(64n, True{}, H.word(a), H.word(b))), H.word(r)) : Bool & Word(64n)}
  %ref_div(True{}, r, b) : {bits(New.W64.mul_ov.go(True{}, a, b, r)) == (Bool.or(Bool.and(Bool.not(New.W64.is_zero(b)), Bool.not(M.Int.is_eq(64n, _, H.word(a)))),
    M.Int.min_neg1(64n, True{}, H.word(a), H.word(b))), H.word(r)) : Bool & Word(64n)}
  %ref_is_eq(New.W64.div(True{}, r, b), a) : {bits(New.W64.mul_ov.go(True{}, a, b, r)) == (Bool.or(Bool.and(Bool.not(New.W64.is_zero(b)), Bool.not(_)),
    M.Int.min_neg1(64n, True{}, H.word(a), H.word(b))), H.word(r)) : Bool & Word(64n)}
  %ref_min_neg1(True{}, a, b) : {bits(New.W64.mul_ov.go(True{}, a, b, r)) == (Bool.or(Bool.and(Bool.not(New.W64.is_zero(b)), Bool.not(New.W64.is_eq(New.W64.div(True{}, r, b), a))), _), H.word(r)) : Bool & Word(64n)}
  {==}

def ref_mul_over(+a: New.W64, +b: New.W64) ->
  {New.W64.mul_ov.u(a, b) == Bool.or(Bool.and(Bool.not(M.Int.is_zero(64n, H.word(b))),
    Bool.not(M.Int.is_eq(64n, M.Int.div(64n, False{}, Word.mul(64n, H.word(a), H.word(b)), H.word(b)), H.word(a)))), False{}) : Bool}:
  +x = H.word(a)
  +y = H.word(b)
  +old = Bool.or(Bool.and(Bool.not(M.Int.is_zero(64n, y)), Bool.not(M.Int.is_eq(64n, M.Int.div(64n, False{}, Word.mul(64n, x, y), y), x))), False{})
  +n = Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(64n, x), Word.to_nat(64n, y)), L.pow2(64n)))
  Equal.trans(Bool, New.W64.mul_ov.u(a, b), n, old, Mul.over(a, b), Equal.sym(Bool, old, n, Over.mul_overflow(64n, x, y)))

def ref_mul_ov(s: Bool, +a: New.W64, +b: New.W64) -> {bits(New.W64.mul_ov(s, a, b)) == M.Int.mul_ov(64n, s, H.word(a), H.word(b)) : Bool & Word(64n)}:
  match s:
    case True{}:
      %Mul.ref_mul(a, b) : {bits(New.W64.mul_ov(True{}, a, b)) == M.Int.mul_ov.go(64n, True{}, H.word(a), H.word(b), _) : Bool & Word(64n)}
      ref_mul_signed(a, b, New.W64.mul(a, b))
    case False{}:
      %Mul.ref_mul(a, b) : {bits(New.W64.mul_ov(False{}, a, b)) == M.Int.mul_ov.go(64n, False{}, H.word(a), H.word(b), _) : Bool & Word(64n)}
      flagged(New.W64.mul_ov.u(a, b), Bool.or(Bool.and(Bool.not(M.Int.is_zero(64n, H.word(b))), Bool.not(M.Int.is_eq(64n, M.Int.div(64n, False{}, H.word(New.W64.mul(a, b)), H.word(b)), H.word(a)))), False{}), H.word(New.W64.mul(a, b)), 
        (%Equal.sym(Word(64n), H.word(New.W64.mul(a, b)), Word.mul(64n, H.word(a), H.word(b)), Mul.ref_mul(a, b)) : {New.W64.mul_ov.u(a, b) == Bool.or(Bool.and(Bool.not(M.Int.is_zero(64n, H.word(b))), Bool.not(M.Int.is_eq(64n, M.Int.div(64n, False{}, _, H.word(b)), H.word(a)))), False{}) : Bool}
          ref_mul_over(a, b)))

def ref_checked(o: Bool & New.W64) -> {bits_maybe(New.W64.checked(o)) == M.Int.checked(64n, bits(o)) : Maybe<&2, Word(64n)>}:
  (ov, r) = o
  match ov:
    case True{}:
      {==}
    case False{}:
      {==}

def ref_sat(low: Bool, s: Bool) -> {H.word(New.W64.sat(low, s)) == M.Int.sat(low, 64n, s) : Word(64n)}:
  match low:
    case True{}:
      ref_min(s)
    case False{}:
      ref_max(s)

def ref_saturate(+s: Bool, +low: Bool, o: Bool & New.W64) ->
  {H.word(New.W64.saturate(s, low, o)) == M.Int.saturate(64n, s, low, bits(o)) : Word(64n)}:
  (ov, r) = o
  match ov:
    case True{}:
      ref_sat(low, s)
    case False{}:
      {==}

def ref_checked_add(+s: Bool, +a: New.W64, +b: New.W64) ->
  {bits_maybe(New.W64.checked(New.W64.add_ov(s, a, b))) == M.Int.checked(64n, M.Int.add_ov(64n, s, H.word(a), H.word(b))) : Maybe<&2, Word(64n)>}:
  %ref_add_ov(s, a, b) : {bits_maybe(New.W64.checked(New.W64.add_ov(s, a, b))) == M.Int.checked(64n, _) : Maybe<&2, Word(64n)>}
  ref_checked(New.W64.add_ov(s, a, b))

def ref_saturating_add(+s: Bool, +a: New.W64, +b: New.W64) ->
  {H.word(New.W64.saturating_add(s, a, b)) == M.Int.saturating_add(64n, s, H.word(a), H.word(b)) : Word(64n)}:
  %ref_add_ov(s, a, b) : {H.word(New.W64.saturating_add(s, a, b)) == M.Int.saturate(64n, s, Bool.and(s, M.Int.msb(64n, H.word(a))), _) : Word(64n)}
  %Shift.ref_msb(a) : {H.word(New.W64.saturating_add(s, a, b)) == M.Int.saturate(64n, s, Bool.and(s, _), bits(New.W64.add_ov(s, a, b))) : Word(64n)}
  ref_saturate(s, Bool.and(s, New.W64.msb(a)), New.W64.add_ov(s, a, b))

def ref_checked_sub(+s: Bool, +a: New.W64, +b: New.W64) ->
  {bits_maybe(New.W64.checked(New.W64.sub_ov(s, a, b))) == M.Int.checked(64n, M.Int.sub_ov(64n, s, H.word(a), H.word(b))) : Maybe<&2, Word(64n)>}:
  %ref_sub_ov(s, a, b) : {bits_maybe(New.W64.checked(New.W64.sub_ov(s, a, b))) == M.Int.checked(64n, _) : Maybe<&2, Word(64n)>}
  ref_checked(New.W64.sub_ov(s, a, b))

def ref_saturating_sub(+s: Bool, +a: New.W64, +b: New.W64) ->
  {H.word(New.W64.saturating_sub(s, a, b)) == M.Int.saturating_sub(64n, s, H.word(a), H.word(b)) : Word(64n)}:
  %ref_sub_ov(s, a, b) : {H.word(New.W64.saturating_sub(s, a, b)) == M.Int.saturate(64n, s, Bool.or(Bool.not(s), M.Int.msb(64n, H.word(a))), _) : Word(64n)}
  %Shift.ref_msb(a) : {H.word(New.W64.saturating_sub(s, a, b)) == M.Int.saturate(64n, s, Bool.or(Bool.not(s), _), bits(New.W64.sub_ov(s, a, b))) : Word(64n)}
  ref_saturate(s, Bool.or(Bool.not(s), New.W64.msb(a)), New.W64.sub_ov(s, a, b))

def ref_checked_mul(+s: Bool, +a: New.W64, +b: New.W64) ->
  {bits_maybe(New.W64.checked(New.W64.mul_ov(s, a, b))) == M.Int.checked(64n, M.Int.mul_ov(64n, s, H.word(a), H.word(b))) : Maybe<&2, Word(64n)>}:
  %ref_mul_ov(s, a, b) : {bits_maybe(New.W64.checked(New.W64.mul_ov(s, a, b))) == M.Int.checked(64n, _) : Maybe<&2, Word(64n)>}
  ref_checked(New.W64.mul_ov(s, a, b))

def ref_saturating_mul(+s: Bool, +a: New.W64, +b: New.W64) ->
  {H.word(New.W64.saturating_mul(s, a, b)) == M.Int.saturating_mul(64n, s, H.word(a), H.word(b)) : Word(64n)}:
  %ref_mul_ov(s, a, b) : {H.word(New.W64.saturating_mul(s, a, b)) == M.Int.saturate(64n, s, Bool.and(s, Bool.xor(M.Int.msb(64n, H.word(a)), M.Int.msb(64n, H.word(b)))), _) : Word(64n)}
  %Shift.ref_msb(a) : {H.word(New.W64.saturating_mul(s, a, b)) == M.Int.saturate(64n, s, Bool.and(s, Bool.xor(_, M.Int.msb(64n, H.word(b)))), bits(New.W64.mul_ov(s, a, b))) : Word(64n)}
  %Shift.ref_msb(b) : {H.word(New.W64.saturating_mul(s, a, b)) == M.Int.saturate(64n, s, Bool.and(s, Bool.xor(New.W64.msb(a), _)), bits(New.W64.mul_ov(s, a, b))) : Word(64n)}
  ref_saturate(s, Bool.and(s, Bool.xor(New.W64.msb(a), New.W64.msb(b))), New.W64.mul_ov(s, a, b))

def ref_checked_div(+s: Bool, +a: New.W64, +b: New.W64) ->
  {bits_maybe(New.W64.checked_div(s, a, b)) == M.Int.checked_div(64n, s, H.word(a), H.word(b)) : Maybe<&2, Word(64n)>}:
  %ref_div_ov(s, a, b) : {bits_maybe(New.W64.checked_div(s, a, b)) == M.Int.checked(64n, (_, M.Int.div(64n, s, H.word(a), H.word(b)))) : Maybe<&2, Word(64n)>}
  %ref_div(s, a, b) : {bits_maybe(New.W64.checked_div(s, a, b)) == M.Int.checked(64n, (New.W64.div_ov(s, a, b), _)) : Maybe<&2, Word(64n)>}
  ref_checked((New.W64.div_ov(s, a, b), New.W64.div(s, a, b)))

def ref_checked_mod(+s: Bool, +a: New.W64, +b: New.W64) ->
  {bits_maybe(New.W64.checked_mod(s, a, b)) == M.Int.checked_mod(64n, s, H.word(a), H.word(b)) : Maybe<&2, Word(64n)>}:
  %ref_div_ov(s, a, b) : {bits_maybe(New.W64.checked_mod(s, a, b)) == M.Int.checked(64n, (_, M.Int.mod(64n, s, H.word(a), H.word(b)))) : Maybe<&2, Word(64n)>}
  %ref_mod(s, a, b) : {bits_maybe(New.W64.checked_mod(s, a, b)) == M.Int.checked(64n, (New.W64.div_ov(s, a, b), _)) : Maybe<&2, Word(64n)>}
  ref_checked((New.W64.div_ov(s, a, b), New.W64.mod(s, a, b)))
