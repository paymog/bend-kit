import Base
import bend-mathlib@0.8.0.0/bool.bend as B
import ./utf8-spec.bend as S
import ./utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bits/field-proof.bend as F
import ./utf8-point-proof.bend as Point

# Every permitted completion of a pending prefix is a scalar. Invalid bytes
# consume this witness without using it and restart from the idle state.
def Safe(n: Nat, +lo: U32, +hi: U32, +q: U32) -> Type:
  match n:
    case 0n:
      S.scalar(q)
    case 1n+p:
      @+b: U32 -> {Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)) == True{} : Bool} ->
        Safe(p, 128, 191, A.push(q, b))

def or.left(+a: Bool, +b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, e) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.right(a: Bool, +b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def small(+c: U32, +h: {U32.is_le(c, 55295) == True{} : Bool}) -> S.scalar(c):
  (A.le.trans(c, 55295, 1114111, h, {==}), or.left(U32.is_le(c, 55295), U32.is_le(57344, c), h))

def last.low(+lo: U32, +hi: U32, +q: U32, h: {U32.is_le(q, 863) == True{} : Bool}) -> Safe(1n, lo, hi, q):
  +b => ok => small(A.push(q, b), A.push.upper(q, b, 55295, A.push.bounds(q, b, 55295, h, A.tail.le(b))))

def last.high(+lo: U32, +hi: U32, +q: U32,
    low: {U32.is_le(896, q) == True{} : Bool}, high: {U32.is_le(q, 17407) == True{} : Bool}) -> Safe(1n, lo, hi, q):
  +b => ok => (
    +c = A.push(q, b)
    +h = A.push.bounds(q, b, 1114111, high, A.tail.le(b))
    +l = A.push.lower(q, b, 57344, low, A.le.zero(A.payload(b)), A.push.exact(q, b, 1114111, h))
    (A.push.upper(q, b, 1114111, h), or.right(U32.is_le(c, 55295), U32.is_le(57344, c), l)))

def middle.low(+lo: U32, +hi: U32, +q: U32, h: {U32.is_le(q, 12) == True{} : Bool}) -> Safe(2n, lo, hi, q):
  +b => ok => (
    +c = A.push(q, b)
    +bound = A.push.upper(q, b, 831, A.push.bounds(q, b, 831, h, A.tail.le(b)))
    last.low(128, 191, c, A.le.trans(c, 831, 863, bound, {==})))

def middle.high(+lo: U32, +hi: U32, +q: U32,
    low: {U32.is_le(14, q) == True{} : Bool}, high: {U32.is_le(q, 271) == True{} : Bool}) -> Safe(2n, lo, hi, q):
  +b => ok => (
    +h = A.push.bounds(q, b, 17407, high, A.tail.le(b))
    +l = A.push.lower(q, b, 896, low, A.le.zero(A.payload(b)), A.push.exact(q, b, 17407, h))
    last.high(128, 191, A.push(q, b), l, A.push.upper(q, b, 17407, h)))

def middle.ed() -> Safe(2n, 128, 159, 13):
  +b => +ok => (
    +p = U32.is_le(128, b)
    +r = U32.is_le(b, 159)
    +lo = B.eq_true_of_and_left(p, r, ok)
    +hi = B.eq_true_of_and_right(p, r, ok)
    +q = A.tail.range(b, lo, A.le.trans(b, 159, 191, hi, {==}))
    +d = A.tail.upper(b, 31, 159, q, {==}, hi)
    last.low(128, 191, A.push(13, b), A.push.upper(13, b, 863, A.push.bounds(13, b, 863, {==}, d))))

def four.f0() -> Safe(3n, 144, 191, 0):
  +b => +ok => (
    +p = U32.is_le(144, b)
    +r = U32.is_le(b, 191)
    +lo = B.eq_true_of_and_left(p, r, ok)
    +hi = B.eq_true_of_and_right(p, r, ok)
    +q = A.tail.range(b, A.le.trans(128, 144, b, {==}, lo), hi)
    +d = A.tail.lower(b, 16, 144, q, {==}, lo)
    +h = A.push.bounds(0, b, 63, {==}, A.tail.le(b))
    +c = A.push(0, b)
    +l = A.push.lower(0, b, 16, {==}, d, A.push.exact(0, b, 63, h))
    middle.high(128, 191, c, A.le.trans(14, 16, c, {==}, l), A.le.trans(c, 63, 271, A.push.upper(0, b, 63, h), {==})))

def four.mid(+q: U32, +lo: {U32.is_le(1, q) == True{} : Bool}, hi: {U32.is_le(q, 3) == True{} : Bool}) -> Safe(3n, 128, 191, q):
  +b => ok => (
    +h = A.push.bounds(q, b, 255, hi, A.tail.le(b))
    +l = A.push.lower(q, b, 64, lo, A.le.zero(A.payload(b)), A.push.exact(q, b, 255, h))
    middle.high(128, 191, A.push(q, b), A.le.trans(14, 64, A.push(q, b), {==}, l),
      A.le.trans(A.push(q, b), 255, 271, A.push.upper(q, b, 255, h), {==})))

def four.f4() -> Safe(3n, 128, 143, 4):
  +b => +ok => (
    +p = U32.is_le(128, b)
    +r = U32.is_le(b, 143)
    +lo = B.eq_true_of_and_left(p, r, ok)
    +hi = B.eq_true_of_and_right(p, r, ok)
    +q = A.tail.range(b, lo, A.le.trans(b, 143, 191, hi, {==}))
    +d = A.tail.upper(b, 15, 143, q, {==}, hi)
    +h = A.push.bounds(4, b, 271, {==}, d)
    +l = A.push.lower(4, b, 256, {==}, A.le.zero(A.payload(b)), A.push.exact(4, b, 271, h))
    middle.high(128, 191, A.push(4, b), A.le.trans(14, 256, A.push(4, b), {==}, l), A.push.upper(4, b, 271, h)))

type Prefix<-n: U32, -lo: U32, -hi: U32, -q: U32> is Type:
  Idle{e: {n == 0 : U32}}
  One{e: {n == 1 : U32}, safe: Safe(1n, lo, hi, q)}
  Two{e: {n == 2 : U32}, safe: Safe(2n, lo, hi, q)}
  Three{e: {n == 3 : U32}, safe: Safe(3n, lo, hi, q)}

def Lead(+b: U32) -> Type:
  Prefix<S.lead.need(b), S.lead.lower(b), S.lead.upper(b), S.lead.payload(S.lead.need(b), b)>

# For C2–DF the lead has a five-bit payload, which is safely below the
# surrogate range even after adding another six bits.
def lead.two(+b: U32, h: {U32.is_le(b, 223) == True{} : Bool}) -> Lead(b):
  +q = S.lead.payload(1, b)
  +eq = Point.need.two(b, h)
  +n : {U32.is_le(q, 31) == True{} : Bool} = A.u32.le(q, 31,
    (%Equal.sym(Nat, U32.to_nat(q), Nat.mod(U32.to_nat(b), 32n), F.mask_mod(b, 5, {==})) : N.le(_, 31n)
     N.le_of_lt_succ(Nat.mod(U32.to_nat(b), 32n), 31n, N.mod_lt(U32.to_nat(b), 31n))))
  %Equal.sym(U32, S.lead.need(b), 1, eq) : Prefix<_, S.lead.lower(b), S.lead.upper(b), S.lead.payload(_, b)>
  One{{==}, last.low(S.lead.lower(b), S.lead.upper(b), q, A.le.trans(q, 31, 863, n, {==}))}

def lead.word(i: Nat) -> U32:
  (224 + U32.from_nat(i) : U32)

def lead.table(n: Nat, +at: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Lead(lead.word(at)) & lead.table(p, 1n+at)

# E0–F4: the first continuation limits come directly from the WHATWG table.
def lead.table.proof() -> lead.table(21n, 0n):
  (Two{{==}, middle.low(160, 191, 0, {==})},
  (Two{{==}, middle.low(128, 191, 1, {==})},
  (Two{{==}, middle.low(128, 191, 2, {==})},
  (Two{{==}, middle.low(128, 191, 3, {==})},
  (Two{{==}, middle.low(128, 191, 4, {==})},
  (Two{{==}, middle.low(128, 191, 5, {==})},
  (Two{{==}, middle.low(128, 191, 6, {==})},
  (Two{{==}, middle.low(128, 191, 7, {==})},
  (Two{{==}, middle.low(128, 191, 8, {==})},
  (Two{{==}, middle.low(128, 191, 9, {==})},
  (Two{{==}, middle.low(128, 191, 10, {==})},
  (Two{{==}, middle.low(128, 191, 11, {==})},
  (Two{{==}, middle.low(128, 191, 12, {==})},
  (Two{{==}, middle.ed()},
  (Two{{==}, middle.high(128, 191, 14, {==}, {==})},
  (Two{{==}, middle.high(128, 191, 15, {==}, {==})},
  (Three{{==}, four.f0()},
  (Three{{==}, four.mid(1, {==}, {==})},
  (Three{{==}, four.mid(2, {==}, {==})},
  (Three{{==}, four.mid(3, {==}, {==})},
  (Three{{==}, four.f4()},
  Unit{})))))))))))))))))))))

def lead.table.at(n: Nat, i: Nat, +at: Nat, h: N.lt(i, n), tab: lead.table(n, at)) -> Lead(lead.word(Nat.add(at, i))):
  match n i:
    case 0n j:
      Empty.absurd(Lead(lead.word(Nat.add(at, j))), N.lt_zero(j)(h))
    case 1n+p 0n:
      (a, rest) = tab
      %Equal.sym(Nat, Nat.add(at, 0n), at, N.add_zero(at)) : Lead(lead.word(_))
      a
    case 1n+ +p 1n+ +j:
      (a, rest) = tab
      %Equal.sym(Nat, Nat.add(at, 1n+j), 1n+Nat.add(at, j), N.add_succ(at, j)) : Lead(lead.word(_))
      lead.table.at(p, j, 1n+at, h, rest)

def add.back(+a: U32, +b: U32, +cap: Nat, ep: {cap == L.pow2(32n) : Nat},
    +h: N.le(U32.to_nat(a), U32.to_nat(b)), fit: N.lt(U32.to_nat(b), cap)) ->
    {(a + (b - a) : U32) == b : U32}:
  +d = (b - a : U32)
  +r = Nat.add(U32.to_nat(a), U32.to_nat(d))
  +e : {r == U32.to_nat(b) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(d), Nat.sub(U32.to_nat(b), U32.to_nat(a)), L.u32_sub_nat(b, a, h)) : {Nat.add(U32.to_nat(a), _) == U32.to_nat(b) : Nat}
    N.add_sub_of_le(U32.to_nat(a), U32.to_nat(b), h))
  +small : N.lt(r, cap) = (%Equal.sym(Nat, r, U32.to_nat(b), e) : N.lt(_, cap); fit)
  L.u32_to_nat_inj((a + d : U32), b,
    Equal.trans(Nat, U32.to_nat((a + d : U32)), r, U32.to_nat(b), A.add.bounded(a, d, cap, ep, small), e))

def lead.index(+b: U32, l: {U32.is_le(224, b) == True{} : Bool}, h: {U32.is_le(b, 244) == True{} : Bool}) ->
    Lead(b):
  +d = (b - 224 : U32)
  +i = U32.to_nat(d)
  +lo = A.le.nat(224, b, l)
  +high : N.lt(i, 21n) = (
    %Equal.sym(Nat, i, Nat.sub(U32.to_nat(b), 224n), L.u32_sub_nat(b, 224, lo)) : N.lt(_, 21n)
    N.lt_succ_of_le(Nat.sub(U32.to_nat(b), 224n), 20n, N.sub_le_sub_right(U32.to_nat(b), 244n, A.le.nat(b, 244, h), 224n)))
  +eq : {lead.word(i) == b : U32} = (
    %Equal.sym(U32, U32.from_nat(i), d, L.u32_from_to_nat(d)) : {(224 + _ : U32) == b : U32}
    add.back(224, b, L.pow2(32n), {==}, lo, L.u32_to_nat_lt(b)))
  %eq : Lead(_)
  lead.table.at(21n, i, 0n, high, lead.table.proof())

def lead.valid(small: Bool, +b: U32, e: {U32.is_lt(b, 224) == small : Bool}, h: {U32.is_le(b, 244) == True{} : Bool}) -> Lead(b):
  match small:
    case True{}:
      lead.two(b, A.lt.prev(b, 224, 223, {==}, {==}, e))
    case False{}:
      lead.index(b, A.not.lt.le(b, 224, e), h)

def Good(s: S.Decoder) -> Type:
  match s:
    case S.State{n, lo, hi, cp, out}:
      S.scalars(out) & Prefix<n, lo, hi, cp>

def replacement(+out: String, proof: S.scalars(out)) -> S.scalars(S.emit(65533, out)):
  (({==}, {==}), proof)

def false.right(p: Bool, q: Bool, e: {Bool.or(p, q) == False{} : Bool}) -> {q == False{} : Bool}:
  match p:
    case True{}:
      Empty.absurd({q == False{} : Bool}, B.true_ne_false()(e))
    case False{}:
      e

def lead.high(bad: Bool, +b: U32, +out: String, good: S.scalars(out),
    e: {Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)) == bad : Bool}) ->
    Good(S.lead.non_ascii(bad, b, out)):
  match bad:
    case True{}:
      (replacement(out, good), Idle{{==}})
    case False{}:
      +upper = A.not.lt.le(244, b, false.right(U32.is_lt(b, 194), U32.is_lt(244, b), e))
      (good, lead.valid(U32.is_lt(b, 224), b, {==}, upper))

def lead.good(ascii: Bool, +b: U32, +out: String, good: S.scalars(out), e: {U32.is_lt(b, 128) == ascii : Bool}) ->
    Good(S.lead(ascii, b, out)):
  match ascii:
    case True{}:
      +v = small(b, A.le.trans(b, 128, 55295, A.lt.le(b, 128, e), {==}))
      ((v, good), Idle{{==}})
    case False{}:
      lead.high(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, out, good, {==})

def continue.one(ok: Bool, +b: U32, +lo: U32, +hi: U32, +q: U32, +out: String, good: S.scalars(out),
    safe: Safe(1n, lo, hi, q), e: {Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)) == ok : Bool}) ->
    Good(S.continuation(ok, b, 1, q, out)):
  match ok:
    case True{}:
      ((safe(b, e), good), Idle{{==}})
    case False{}:
      lead.good(U32.is_lt(b, 128), b, S.emit(65533, out), replacement(out, good), {==})

def continue.two(ok: Bool, +b: U32, +lo: U32, +hi: U32, +q: U32, +out: String, good: S.scalars(out),
    safe: Safe(2n, lo, hi, q), e: {Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)) == ok : Bool}) ->
    Good(S.continuation(ok, b, 2, q, out)):
  match ok:
    case True{}:
      (good, One{{==}, safe(b, e)})
    case False{}:
      lead.good(U32.is_lt(b, 128), b, S.emit(65533, out), replacement(out, good), {==})

def continue.three(ok: Bool, +b: U32, +lo: U32, +hi: U32, +q: U32, +out: String, good: S.scalars(out),
    safe: Safe(3n, lo, hi, q), e: {Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)) == ok : Bool}) ->
    Good(S.continuation(ok, b, 3, q, out)):
  match ok:
    case True{}:
      (good, Two{{==}, safe(b, e)})
    case False{}:
      lead.good(U32.is_lt(b, 128), b, S.emit(65533, out), replacement(out, good), {==})

def handle.good(+n: U32, +lo: U32, +hi: U32, +q: U32, +out: String, +b: U32,
    good: S.scalars(out), inv: Prefix<n, lo, hi, q>) ->
    Good(S.handle(U32.is_eq(n, 0), b, n, lo, hi, q, out)):
  match inv:
    case Idle{e}:
      %Equal.sym(U32, n, 0, e) : Good(S.handle(U32.is_eq(_, 0), b, _, lo, hi, q, out))
      lead.good(U32.is_lt(b, 128), b, out, good, {==})
    case One{e, safe}:
      %Equal.sym(U32, n, 1, e) : Good(S.handle(U32.is_eq(_, 0), b, _, lo, hi, q, out))
      continue.one(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, lo, hi, q, out, good, safe, {==})
    case Two{e, safe}:
      %Equal.sym(U32, n, 2, e) : Good(S.handle(U32.is_eq(_, 0), b, _, lo, hi, q, out))
      continue.two(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, lo, hi, q, out, good, safe, {==})
    case Three{e, safe}:
      %Equal.sym(U32, n, 3, e) : Good(S.handle(U32.is_eq(_, 0), b, _, lo, hi, q, out))
      continue.three(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, lo, hi, q, out, good, safe, {==})

def step(+s: S.Decoder, +b: U32, inv: Good(s)) -> Good(S.step(s, b)):
  match s:
    case S.State{n, lo, hi, q, out}:
      (good, pending) = inv
      handle.good(n, lo, hi, q, out, b, good, pending)

def reverse(+s: String, +out: String, h: S.scalars(s), ho: S.scalars(out)) ->
    S.scalars(String.reverse.go(s, out)):
  match s:
    case SNil{}:
      ho
    case SCon{Chr{+c}, +t}:
      (hc, ht) = h
      reverse(t, S.emit(c, out), ht, (hc, ho))

def finish.pick(done: Bool, +out: String, h: S.scalars(out)) ->
    S.scalars(String.reverse(Bool.pick(String, done, out, S.emit(65533, out)))):
  match done:
    case True{}:
      reverse(out, SNil{}, h, Unit{})
    case False{}:
      reverse(S.emit(65533, out), SNil{}, replacement(out, h), Unit{})

def finish(+s: S.Decoder, h: Good(s)) -> S.scalars(S.finish(s)):
  match s:
    case S.State{n, lo, hi, q, out}:
      (good, pending) = h
      finish.pick(U32.is_eq(n, 0), out, good)

def initial() -> Good(S.idle(SNil{})):
  (Unit{}, Idle{{==}})
