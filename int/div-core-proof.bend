import Base
import ./int.bend as Int
import ./word-model.bend as M
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# A processing prefix is q*b+r, and r is smaller than the divisor.
def div_spec(+p: Nat, +n: Nat, a: Word(p), +b: Word(n), qr: Word(p) & Word(n)) -> Type:
  (q, +r) = qr
  {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat} &
  N.lt(Word.to_nat(n, r), Word.to_nat(n, b))

def finish(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, +taken: Bool, +s: Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  hr: N.lt(Word.to_nat(n, s), Word.to_nat(n, b)),
  e: {Nat.add(L.scale(taken, Word.to_nat(n, b)), Word.to_nat(n, s)) == L.bit(digit, Word.to_nat(n, r)) : Nat}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, (WCon{taken, q}, s)):
  +bn = Word.to_nat(n, b)
  +qn = Word.to_nat(p, q)
  +rn = Word.to_nat(n, r)
  +sn = Word.to_nat(n, s)
  +an = Word.to_nat(p, a)
  (
    (%L.to_nat_con(p, taken, q) : {Nat.add(Nat.mul(_, bn), sn) == Word.to_nat(1n+p, WCon{digit, a}) : Nat}
    %L.to_nat_con(p, digit, a) : {Nat.add(Nat.mul(L.bit(taken, qn), bn), sn) == _ : Nat}
    %ih : {Nat.add(Nat.mul(L.bit(taken, qn), bn), sn) == L.bit(digit, _) : Nat}
    L.divmod_step_eq(taken, digit, qn, bn, rn, sn, e)),
    hr
  )

def exact_sub(+n: Nat, +s: Word(n), +b: Word(n), +x: Nat,
  +h: N.le(Word.to_nat(n, b), Word.to_nat(n, s)), e: {Word.to_nat(n, s) == x : Nat}) ->
  {Nat.add(Word.to_nat(n, b), Word.to_nat(n, Word.sub(n, s, b))) == x : Nat}:
  +sn = Word.to_nat(n, s)
  +bn = Word.to_nat(n, b)
  %e : {Nat.add(bn, Word.to_nat(n, Word.sub(n, s, b))) == _ : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.sub(n, s, b)), Nat.sub(sn, bn), L.word_sub_nat(n, s, b, h)) :
    {Nat.add(bn, _) == sn : Nat}
  N.add_sub_of_le(bn, sn, h)

def carry_sub(+n: Nat, +s: Word(n), +b: Word(n), +x: Nat,
  h: N.lt(Word.to_nat(n, s), Word.to_nat(n, b)), e: {Nat.add(Word.to_nat(n, s), L.pow2(n)) == x : Nat}) ->
  {Nat.add(Word.to_nat(n, b), Word.to_nat(n, Word.sub(n, s, b))) == x : Nat}:
  +m = L.pow2(n)
  +sn = Word.to_nat(n, s)
  +bn = Word.to_nat(n, b)
  %e : {Nat.add(bn, Word.to_nat(n, Word.sub(n, s, b))) == _ : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.sub(n, s, b)), Nat.sub(Nat.add(sn, m), bn), L.word_sub_wrap(n, s, b, h)) :
    {Nat.add(bn, _) == Nat.add(sn, m) : Nat}
  N.add_sub_of_le(bn, Nat.add(sn, m),
    N.le_trans(bn, m, Nat.add(sn, m), N.le_of_lt(bn, m, L.word_to_nat_lt(n, b)), N.le_add_left(m, sn)))

def word_ge(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_ge(Word.cmp(n, a, b)) == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, a, b), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)), L.word_cmp_nat(n, a, b)) :
    {Cmp.is_ge(_) == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) : Bool}
  N.is_ge_eq_is_le(Word.to_nat(n, a), Word.to_nat(n, b))

def step(carry: Bool, ge: Bool, +p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, +s: Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  +hr: N.lt(Word.to_nat(n, r), Word.to_nat(n, b)),
  +e: {Nat.add(Word.to_nat(n, s), L.scale(carry, L.pow2(n))) == L.bit(digit, Word.to_nat(n, r)) : Nat},
  hge: {ge == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, s)) : Bool}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, M.Int.udivmod.fin(p, q, n, s, b, Bool.or(carry, ge))):
  match carry ge:
    case False{} False{}:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      finish(p, n, a, b, q, r, digit, False{}, s, ih,
        N.lt_of_not_le(bn, sn, Equal.sym(Bool, False{}, Nat.is_le(bn, sn), hge)),
        (%N.add_zero(sn) : {_ == L.bit(digit, Word.to_nat(n, r)) : Nat}
          e))
    case False{} True{}:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      +out = Word.sub(n, s, b)
      +er = exact_sub(n, s, b, L.bit(digit, Word.to_nat(n, r)),
        Equal.sym(Bool, True{}, Nat.is_le(bn, sn), hge),
        (%N.add_zero(sn) : {_ == L.bit(digit, Word.to_nat(n, r)) : Nat}
          e))
      finish(p, n, a, b, q, r, digit, True{}, out, ih,
        L.remainder_lt(bn, Word.to_nat(n, out), digit, Word.to_nat(n, r), er, hr), er)
    case True{} _:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      +rn = Word.to_nat(n, r)
      +m = L.pow2(n)
      +out = Word.sub(n, s, b)
      +er = carry_sub(n, s, b, L.bit(digit, rn),
        L.carry_remainder_lt(sn, m, bn, digit, rn, e, hr, L.word_to_nat_lt(n, b)), e)
      finish(p, n, a, b, q, r, digit, True{}, out, ih,
        L.remainder_lt(bn, Word.to_nat(n, out), digit, rn, er, hr), er)

def shifted(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, ts: Bool & Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  hr: N.lt(Word.to_nat(n, r), Word.to_nat(n, b)),
  e: {L.shl_value(n, ts) == L.bit(digit, Word.to_nat(n, r)) : Nat}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, M.Int.udivmod.shl(p, q, n, b, ts)):
  (+carry, +s) = ts
  step(carry, Cmp.is_ge(Word.cmp(n, s, b)), p, n, a, b, q, r, digit, s, ih, hr, e, word_ge(n, s, b))

def extend(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +digit: Bool, qr: Word(p) & Word(n),
  spec: div_spec(p, n, a, b, qr)) ->
  div_spec(1n+p, n, WCon{digit, a}, b, M.Int.udivmod.rec(p, digit, n, b, qr)):
  (q, +r) = qr
  (ih, hr) = spec
  shifted(p, n, a, b, q, r, digit, Word.shl.out(n, digit, r), ih, hr,
    Equal.trans(Nat, L.shl_value(n, Word.shl.out(n, digit, r)),
      Nat.add(L.b2n(digit), Nat.double(Word.to_nat(n, r))), L.bit(digit, Word.to_nat(n, r)),
      L.word_shl_out_nat(n, digit, r),
      Equal.sym(Nat, L.bit(digit, Word.to_nat(n, r)), Nat.add(L.b2n(digit), Nat.double(Word.to_nat(n, r))),
        L.bit_nat(digit, Word.to_nat(n, r)))))

def div_word(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +positive: N.lt(0n, Word.to_nat(n, b))) ->
  div_spec(p, n, a, b, M.Int.udivmod.go(p, a, n, b)):
  match p a:
    case 0n WNil{}:
      (L.word_zero_nat(n),
        (%Equal.sym(Nat, Word.to_nat(n, Word.zero(n)), 0n, L.word_zero_nat(n)) : N.lt(_, Word.to_nat(n, b))
          positive))
    case 1n+ +k WCon{digit, +tail}:
      extend(k, n, tail, b, digit, M.Int.udivmod.go(k, tail, n, b), div_word(k, n, tail, b, positive))

def nonzero(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> N.lt(0n, n):
  match n:
    case 0n:
      Empty.absurd(N.lt(0n, 0n), N.zero_ne_succ(0n)(Equal.cong(Bool, Nat, v => Bool.pick(Nat, v, 0n, 1n), True{}, False{}, h)))
    case 1n+k:
      {==}

def project(+n: Nat, +a: Word(n), +b: Word(n), qr: Word(n) & Word(n),
  positive: N.lt(0n, Word.to_nat(n, b)), spec: div_spec(n, n, a, b, qr)) ->
  {Word.to_nat(n, M.Int.fst(n, qr)) == Nat.div(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat} &
  {Word.to_nat(n, M.Int.snd(n, qr)) == Nat.mod(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  (+q, +r) = qr
  (+e, +hr) = spec
  +an = Word.to_nat(n, a)
  +bn = Word.to_nat(n, b)
  +qn = Word.to_nat(n, q)
  +rn = Word.to_nat(n, r)
  (L.div_unique(bn, qn, rn, an, positive, hr, e), L.mod_unique(qn, rn, an, bn, hr, e))

def word_zero_test(+n: Nat, +w: Word(n)) ->
  {M.Int.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), 0n) : Bool}:
  %L.word_zero_nat(n) : {M.Int.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), _) : Bool}
  Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, w, Word.zero(n)),
    Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n))), L.word_cmp_nat(n, w, Word.zero(n)))

def word_divmod_case(zero: Bool, +n: Nat, +a: Word(n), +b: Word(n),
  test: {zero == Nat.is_eq(Word.to_nat(n, b), 0n) : Bool}) ->
  {Word.to_nat(n, M.Int.fst(n, M.Int.divmod.if(zero, False{}, n, a, b))) ==
    Nat.div(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat} &
  {Word.to_nat(n, M.Int.snd(n, M.Int.divmod.if(zero, False{}, n, a, b))) ==
    Nat.mod(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match zero:
    case False{}:
      +h = nonzero(Word.to_nat(n, b), Equal.sym(Bool, False{}, Nat.is_eq(Word.to_nat(n, b), 0n), test))
      project(n, a, b, M.Int.udivmod.go(n, a, n, b), h, div_word(n, n, a, b, h))
    case True{}:
      +v = Word.to_nat(n, b)
      +a0 = Word.to_nat(n, a)
      %Equal.sym(Nat, v, 0n, N.eq_of_is_eq(v, 0n, Equal.sym(Bool, True{}, Nat.is_eq(v, 0n), test))) :
        {Word.to_nat(n, Word.zero(n)) == Nat.div(a0, _) : Nat} & {a0 == Nat.mod(a0, _) : Nat}
      (L.word_zero_nat(n), {==})

