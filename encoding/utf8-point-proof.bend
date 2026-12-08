import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ./utf8-spec.bend as S
import ./utf8-arithmetic-proof.bend as A

def start(+b: U32, +n: U32, +p: U32, +out: String,
    +lo: {U32.is_le(194, b) == True{} : Bool}, hi: {U32.is_le(b, 244) == True{} : Bool},
    en: {S.lead.need(b) == n : U32}, ep: {S.lead.payload(n, b) == p : U32}) ->
    {S.step(S.idle(out), b) == S.start(S.lead.lower(b), S.lead.upper(b), n, p, out) : S.Decoder}:
  +under = A.le.trans(128, 194, b, {==}, lo)
  %Equal.sym(Bool, U32.is_lt(b, 128), False{}, A.not.lt(b, 128, under)) :
    {S.lead(_, b, out) == S.start(S.lead.lower(b), S.lead.upper(b), n, p, out) : S.Decoder}
  %Equal.sym(Bool, U32.is_lt(b, 194), False{}, A.not.lt(b, 194, lo)) :
    {S.lead.non_ascii(Bool.or(_, U32.is_lt(244, b)), b, out) == S.start(S.lead.lower(b), S.lead.upper(b), n, p, out) : S.Decoder}
  %Equal.sym(Bool, U32.is_lt(244, b), False{}, A.not.lt(244, b, hi)) :
    {S.lead.non_ascii(_, b, out) == S.start(S.lead.lower(b), S.lead.upper(b), n, p, out) : S.Decoder}
  %Equal.sym(U32, S.lead.need(b), n, en) :
    {S.start(S.lead.lower(b), S.lead.upper(b), _, S.lead.payload(_, b), out) == S.start(S.lead.lower(b), S.lead.upper(b), n, p, out) : S.Decoder}
  Equal.cong(U32, S.Decoder, x => S.start(S.lead.lower(b), S.lead.upper(b), n, x, out), S.lead.payload(n, b), p, ep)

def take(+n: U32, +lo: U32, +hi: U32, +c: U32, +out: String,
    en: {U32.is_eq(n, 0) == False{} : Bool},
    ok: {Bool.and(U32.is_le(lo, S.digit(c, 0n)), U32.is_le(S.digit(c, 0n), hi)) == True{} : Bool}) ->
    {S.step(S.start(lo, hi, n, U32.shrn(c, 6n), out), S.digit(c, 0n)) == S.advance(U32.is_eq(n, 1), n, c, out) : S.Decoder}:
  +d = S.digit(c, 0n)
  +p = U32.shrn(c, 6n)
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, en) :
    {S.handle(_, d, n, lo, hi, p, out) == S.advance(U32.is_eq(n, 1), n, c, out) : S.Decoder}
  %Equal.sym(Bool, Bool.and(U32.is_le(lo, d), U32.is_le(d, hi)), True{}, ok) :
    {S.continuation(_, d, n, p, out) == S.advance(U32.is_eq(n, 1), n, c, out) : S.Decoder}
  Equal.cong(U32, S.Decoder, x => S.advance(U32.is_eq(n, 1), n, x, out), (p * 64 + A.payload(d) : U32), c, A.append.digit(c))

def need.two(+b: U32, h: {U32.is_le(b, 223) == True{} : Bool}) -> {S.lead.need(b) == 1 : U32}:
  %Equal.sym(Bool, U32.is_lt(b, 224), True{}, A.le.succ(b, 224, 223, {==}, {==}, h)) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_lt(b, 240), 2, 3)) == 1 : U32}
  {==}

def need.three(+b: U32, l: {U32.is_le(224, b) == True{} : Bool}, h: {U32.is_le(b, 239) == True{} : Bool}) -> {S.lead.need(b) == 2 : U32}:
  %Equal.sym(Bool, U32.is_lt(b, 224), False{}, A.not.lt(b, 224, l)) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_lt(b, 240), 2, 3)) == 2 : U32}
  %Equal.sym(Bool, U32.is_lt(b, 240), True{}, A.le.succ(b, 240, 239, {==}, {==}, h)) : {Bool.pick(U32, _, 2, 3) == 2 : U32}
  {==}

def need.four(+b: U32, +l: {U32.is_le(240, b) == True{} : Bool}) -> {S.lead.need(b) == 3 : U32}:
  %Equal.sym(Bool, U32.is_lt(b, 224), False{}, A.not.lt(b, 224, A.le.trans(224, 240, b, {==}, l))) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_lt(b, 240), 2, 3)) == 3 : U32}
  %Equal.sym(Bool, U32.is_lt(b, 240), False{}, A.not.lt(b, 240, l)) : {Bool.pick(U32, _, 2, 3) == 3 : U32}
  {==}

def bound.lower(p: Bool, q: Bool, +d: U32,
    std: {U32.is_le(128, d) == True{} : Bool},
    a: {p == True{} : Bool} -> {U32.is_le(160, d) == True{} : Bool},
    b: {q == True{} : Bool} -> {U32.is_le(144, d) == True{} : Bool}) ->
    {U32.is_le(Bool.pick(U32, p, 160, Bool.pick(U32, q, 144, 128)), d) == True{} : Bool}:
  match p q:
    case True{} _:
      a({==})
    case False{} True{}:
      b({==})
    case False{} False{}:
      std

def bound.upper(p: Bool, q: Bool, +d: U32,
    std: {U32.is_le(d, 191) == True{} : Bool},
    a: {p == True{} : Bool} -> {U32.is_le(d, 159) == True{} : Bool},
    b: {q == True{} : Bool} -> {U32.is_le(d, 143) == True{} : Bool}) ->
    {U32.is_le(d, Bool.pick(U32, p, 159, Bool.pick(U32, q, 143, 191))) == True{} : Bool}:
  match p q:
    case True{} _:
      a({==})
    case False{} True{}:
      b({==})
    case False{} False{}:
      std

def impossible(-T: Type, +z: Bool, ef: {z == False{} : Bool}, et: {z == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(Equal.trans(Bool, False{}, z, True{}, Equal.sym(Bool, z, False{}, ef), et)))

def default.lower(+b: U32, +c: U32,
    a: {U32.is_eq(b, 224) == True{} : Bool} -> {U32.is_le(160, S.digit(c, 0n)) == True{} : Bool},
    z: {U32.is_eq(b, 240) == True{} : Bool} -> {U32.is_le(144, S.digit(c, 0n)) == True{} : Bool}) ->
    {U32.is_le(S.lead.lower(b), S.digit(c, 0n)) == True{} : Bool}:
  +d = S.digit(c, 0n)
  +p = U32.is_le(128, d)
  +q = U32.is_le(d, 191)
  bound.lower(U32.is_eq(b, 224), U32.is_eq(b, 240), d, B.eq_true_of_and_left(p, q, A.digit.ok(c)), a, z)

def default.upper(+b: U32, +c: U32,
    a: {U32.is_eq(b, 237) == True{} : Bool} -> {U32.is_le(S.digit(c, 0n), 159) == True{} : Bool},
    z: {U32.is_eq(b, 244) == True{} : Bool} -> {U32.is_le(S.digit(c, 0n), 143) == True{} : Bool}) ->
    {U32.is_le(S.digit(c, 0n), S.lead.upper(b)) == True{} : Bool}:
  +d = S.digit(c, 0n)
  +p = U32.is_le(128, d)
  +q = U32.is_le(d, 191)
  bound.upper(U32.is_eq(b, 237), U32.is_eq(b, 244), d, B.eq_true_of_and_right(p, q, A.digit.ok(c)), a, z)

def first.two(+b: U32, +c: U32, +h: {U32.is_le(b, 223) == True{} : Bool}) ->
    {Bool.and(U32.is_le(S.lead.lower(b), S.digit(c, 0n)), U32.is_le(S.digit(c, 0n), S.lead.upper(b))) == True{} : Bool}:
  +d = S.digit(c, 0n)
  A.le.and(S.lead.lower(b), d, S.lead.upper(b),
    default.lower(b, c,
      e => impossible({U32.is_le(160, d) == True{} : Bool}, U32.is_eq(b, 224), A.ne.lt(b, 224, A.le.under(b, 223, 224, h, {==})), e),
      e => impossible({U32.is_le(144, d) == True{} : Bool}, U32.is_eq(b, 240), A.ne.lt(b, 240, A.le.under(b, 223, 240, h, {==})), e)),
    default.upper(b, c,
      e => impossible({U32.is_le(d, 159) == True{} : Bool}, U32.is_eq(b, 237), A.ne.lt(b, 237, A.le.under(b, 223, 237, h, {==})), e),
      e => impossible({U32.is_le(d, 143) == True{} : Bool}, U32.is_eq(b, 244), A.ne.lt(b, 244, A.le.under(b, 223, 244, h, {==})), e)))

def two(+c: U32, +out: String, +tail: String,
    l: {U32.is_le(128, c) == True{} : Bool}, h: {U32.is_le(c, 2047) == True{} : Bool}) ->
    {S.decode.from(S.two(c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  +q = U32.shrn(c, 6n)
  +b = (192 + q : U32)
  +lo : {U32.is_le(2, q) == True{} : Bool} = A.shift6.le(128, c, l)
  +hi : {U32.is_le(q, 31) == True{} : Bool} = A.shift6.le(c, 2047, h)
  +add = A.tag.nat(192, q, 31, hi, {==})
  +bl = A.le.tag(192, q, 2, 194, lo, {==}, add)
  +bh = A.tag.le(192, q, 31, 223, hi, {==}, add)
  +ep : {S.lead.payload(1, b) == q : U32} = A.tag.payload(192, q, 5, 6n, 32n, {==}, {==}, {==}, A.lt.nat(q, 32, A.le.succ(q, 32, 31, {==}, {==}, hi)), add)
  +es = start(b, 1, q, out, bl, A.le.trans(b, 223, 244, bh, {==}), need.two(b, bh), ep)
  %Equal.sym(S.Decoder, S.step(S.idle(out), b), S.start(S.lead.lower(b), S.lead.upper(b), 1, q, out), es) :
    {S.decode.from(tail, S.step(_, S.digit(c, 0n))) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  Equal.cong(S.Decoder, String, s => S.decode.from(tail, s), S.step(S.start(S.lead.lower(b), S.lead.upper(b), 1, q, out), S.digit(c, 0n)),
    S.idle(S.emit(c, out)), take(1, S.lead.lower(b), S.lead.upper(b), c, out, {==}, first.two(b, c, bh)))

def take.next(+n: U32, +lo: U32, +hi: U32, +c: U32, +q: U32, +out: String,
    en: {U32.is_eq(n, 0) == False{} : Bool},
    eq: {U32.shrn(c, 6n) == q : U32},
    ok: {Bool.and(U32.is_le(lo, S.digit(c, 0n)), U32.is_le(S.digit(c, 0n), hi)) == True{} : Bool}) ->
    {S.step(S.start(lo, hi, n, q, out), S.digit(c, 0n)) == S.advance(U32.is_eq(n, 1), n, c, out) : S.Decoder}:
  %eq : {S.step(S.start(lo, hi, n, _, out), S.digit(c, 0n)) == S.advance(U32.is_eq(n, 1), n, c, out) : S.Decoder}
  take(n, lo, hi, c, out, en, ok)

def last(+c: U32, +out: String, +tail: String) ->
    {S.decode.from(S.emit(S.digit(c, 0n), tail), S.start(128, 191, 1, U32.shrn(c, 6n), out)) ==
      S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  +s = S.start(128, 191, 1, U32.shrn(c, 6n), out)
  Equal.cong(S.Decoder, String, x => S.decode.from(tail, x), S.step(s, S.digit(c, 0n)),
    S.idle(S.emit(c, out)), take(1, 128, 191, c, out, {==}, A.digit.ok(c)))

def shift.tag(+c: U32, +s: Nat, +q: U32, e: {U32.shrn(c, Nat.add(s, 6n)) == q : U32}) ->
    {U32.shrn(U32.shrn(c, s), 6n) == q : U32}:
  Equal.trans(U32, U32.shrn(U32.shrn(c, s), 6n), U32.shrn(c, Nat.add(s, 6n)), q, A.shifted(c, s, 6n), e)

def below.surrogate(hi: Bool, +c: U32, h: {U32.is_le(57344, c) == hi : Bool}, e: {U32.shrn(c, 12n) == 13 : U32}) ->
    {U32.is_le(57344, c) == False{} : Bool}:
  match hi:
    case True{}:
      +bad : {U32.is_le(14, 13) == True{} : Bool} = (
        %e : {U32.is_le(14, _) == True{} : Bool}
        A.shift12.le(57344, c, h))
      Empty.absurd({U32.is_le(57344, c) == False{} : Bool}, B.false_ne_true()(bad))
    case False{}:
      h

def first.three(+c: U32, +bl: {U32.is_le(224, (224 + U32.shrn(c, 12n) : U32)) == True{} : Bool},
    +bh: {U32.is_le((224 + U32.shrn(c, 12n) : U32), 239) == True{} : Bool},
    +lc: {U32.is_le(2048, c) == True{} : Bool},
    +ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool},
    +add: {U32.to_nat((224 + U32.shrn(c, 12n) : U32)) == Nat.add(224n, U32.to_nat(U32.shrn(c, 12n))) : Nat}) ->
    {Bool.and(U32.is_le(S.lead.lower((224 + U32.shrn(c, 12n) : U32)), S.digit(c, 6n)),
      U32.is_le(S.digit(c, 6n), S.lead.upper((224 + U32.shrn(c, 12n) : U32)))) == True{} : Bool}:
  +q = U32.shrn(c, 12n)
  +x = U32.shrn(c, 6n)
  +b = (224 + q : U32)
  +d = S.digit(x, 0n)
  A.le.and(S.lead.lower(b), d, S.lead.upper(b),
    default.lower(b, x,
      e => (
        +eq = A.untag(224, q, 224, 0, add, {==}, e)
        +hp = A.prefix.lower(x, 0n, 32, 32, A.prefix.split(x, 0, 0n, shift.tag(c, 6n, 0, eq), {==}), {==}, A.shift6.le(2048, c, lc))
        A.le.tag(128, A.payload(x), 32, 160, hp, {==}, A.digit.nat(x))),
      e => impossible({U32.is_le(144, d) == True{} : Bool}, U32.is_eq(b, 240), A.ne.lt(b, 240, A.le.under(b, 239, 240, bh, {==})), e)),
    default.upper(b, x,
      e => (
        +eq = A.untag(224, q, 237, 13, add, {==}, e)
        +small = B.eq_true_of_or_eq_false_right(U32.is_le(c, 55295), U32.is_le(57344, c), ns, below.surrogate(U32.is_le(57344, c), c, {==}, eq))
        +hp = A.prefix.upper(x, 832n, 31, 863, A.prefix.split(x, 13, 832n, shift.tag(c, 6n, 13, eq), {==}), {==}, A.shift6.le(c, 55295, small))
        A.tag.le(128, A.payload(x), 31, 159, hp, {==}, A.digit.nat(x))),
      e => impossible({U32.is_le(d, 143) == True{} : Bool}, U32.is_eq(b, 244), A.ne.lt(b, 244, A.le.under(b, 239, 244, bh, {==})), e)))

def three(+c: U32, +out: String, +tail: String,
    +l: {U32.is_le(2048, c) == True{} : Bool}, h: {U32.is_le(c, 65535) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}) ->
    {S.decode.from(S.three(c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  +q = U32.shrn(c, 12n)
  +x = U32.shrn(c, 6n)
  +b = (224 + q : U32)
  +lo : {U32.is_le(0, q) == True{} : Bool} = A.shift12.le(2048, c, l)
  +hi : {U32.is_le(q, 15) == True{} : Bool} = A.shift12.le(c, 65535, h)
  +add = A.tag.nat(224, q, 15, hi, {==})
  +bl = A.le.tag(224, q, 0, 224, lo, {==}, add)
  +bh = A.tag.le(224, q, 15, 239, hi, {==}, add)
  +ep : {S.lead.payload(2, b) == q : U32} = A.tag.payload(224, q, 4, 14n, 16n, {==}, {==}, {==}, A.lt.nat(q, 16, A.le.succ(q, 16, 15, {==}, {==}, hi)), add)
  +st = S.start(S.lead.lower(b), S.lead.upper(b), 2, q, out)
  +es = start(b, 2, q, out, A.le.trans(194, 224, b, {==}, bl), A.le.trans(b, 239, 244, bh, {==}), need.three(b, bl, bh), ep)
  +et = take.next(2, S.lead.lower(b), S.lead.upper(b), x, q, out, {==}, A.shifted(c, 6n, 6n), first.three(c, bl, bh, l, ns, add))
  %Equal.sym(S.Decoder, S.step(S.idle(out), b), st, es) :
    {S.decode.from(S.emit(S.digit(c, 0n), tail), S.step(_, S.digit(c, 6n))) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  %Equal.sym(S.Decoder, S.step(st, S.digit(c, 6n)), S.start(128, 191, 1, x, out), et) :
    {S.decode.from(S.emit(S.digit(c, 0n), tail), _) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  last(c, out, tail)

def first.four(+c: U32, +bl: {U32.is_le(240, (240 + U32.shrn(c, 18n) : U32)) == True{} : Bool},
    +lc: {U32.is_le(65536, c) == True{} : Bool},
    +hc: {U32.is_le(c, 1114111) == True{} : Bool},
    +add: {U32.to_nat((240 + U32.shrn(c, 18n) : U32)) == Nat.add(240n, U32.to_nat(U32.shrn(c, 18n))) : Nat}) ->
    {Bool.and(U32.is_le(S.lead.lower((240 + U32.shrn(c, 18n) : U32)), S.digit(c, 12n)),
      U32.is_le(S.digit(c, 12n), S.lead.upper((240 + U32.shrn(c, 18n) : U32)))) == True{} : Bool}:
  +q = U32.shrn(c, 18n)
  +x = U32.shrn(c, 12n)
  +b = (240 + q : U32)
  +d = S.digit(x, 0n)
  A.le.and(S.lead.lower(b), d, S.lead.upper(b),
    default.lower(b, x,
      e => impossible({U32.is_le(160, d) == True{} : Bool}, U32.is_eq(b, 224), A.ne.gt(b, 224, A.le.over(224, 240, b, {==}, bl)), e),
      e => (
        +eq = A.untag(240, q, 240, 0, add, {==}, e)
        +hp = A.prefix.lower(x, 0n, 16, 16, A.prefix.split(x, 0, 0n, shift.tag(c, 12n, 0, eq), {==}), {==}, A.shift12.le(65536, c, lc))
        A.le.tag(128, A.payload(x), 16, 144, hp, {==}, A.digit.nat(x)))),
    default.upper(b, x,
      e => impossible({U32.is_le(d, 159) == True{} : Bool}, U32.is_eq(b, 237), A.ne.gt(b, 237, A.le.over(237, 240, b, {==}, bl)), e),
      e => (
        +eq = A.untag(240, q, 244, 4, add, {==}, e)
        +hp = A.prefix.upper(x, 256n, 15, 271, A.prefix.split(x, 4, 256n, shift.tag(c, 12n, 4, eq), {==}), {==}, A.shift12.le(c, 1114111, hc))
        A.tag.le(128, A.payload(x), 15, 143, hp, {==}, A.digit.nat(x)))))

def four(+c: U32, +out: String, +tail: String,
    +l: {U32.is_le(65536, c) == True{} : Bool}, +h: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    {S.decode.from(S.four(c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  +q = U32.shrn(c, 18n)
  +x = U32.shrn(c, 12n)
  +y = U32.shrn(c, 6n)
  +b = (240 + q : U32)
  +lo : {U32.is_le(0, q) == True{} : Bool} = A.shift18.le(65536, c, l)
  +hi : {U32.is_le(q, 4) == True{} : Bool} = A.shift18.le(c, 1114111, h)
  +add = A.tag.nat(240, q, 4, hi, {==})
  +bl = A.le.tag(240, q, 0, 240, lo, {==}, add)
  +bh = A.tag.le(240, q, 4, 244, hi, {==}, add)
  +ep : {S.lead.payload(3, b) == q : U32} = A.tag.payload(240, q, 3, 30n, 8n, {==}, {==}, {==}, A.lt.nat(q, 8, A.le.under(q, 4, 8, hi, {==})), add)
  +st = S.start(S.lead.lower(b), S.lead.upper(b), 3, q, out)
  +st2 = S.start(128, 191, 2, x, out)
  +st1 = S.start(128, 191, 1, y, out)
  +r = S.emit(S.digit(c, 0n), tail)
  +es = start(b, 3, q, out, A.le.trans(194, 240, b, {==}, bl), bh, need.four(b, bl), ep)
  +et = take.next(3, S.lead.lower(b), S.lead.upper(b), x, q, out, {==}, A.shifted(c, 12n, 6n), first.four(c, bl, l, h, add))
  +eu = take.next(2, 128, 191, y, x, out, {==}, A.shifted(c, 6n, 6n), A.digit.ok(y))
  %Equal.sym(S.Decoder, S.step(S.idle(out), b), st, es) :
    {S.decode.from(r, S.step(S.step(_, S.digit(c, 12n)), S.digit(c, 6n))) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  %Equal.sym(S.Decoder, S.step(st, S.digit(c, 12n)), st2, et) :
    {S.decode.from(r, S.step(_, S.digit(c, 6n))) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  %Equal.sym(S.Decoder, S.step(st2, S.digit(c, 6n)), st1, eu) :
    {S.decode.from(r, _) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
  last(c, out, tail)

def point.three(small: Bool, +c: U32, +out: String, +tail: String,
    e: {U32.is_lt(c, 65536) == small : Bool}, l: {U32.is_le(2048, c) == True{} : Bool},
    h: {U32.is_le(c, 1114111) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}) ->
    {S.decode.from(S.point.three(small, c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  match small:
    case True{}:
      three(c, out, tail, l, A.lt.prev(c, 65536, 65535, {==}, {==}, e), ns)
    case False{}:
      four(c, out, tail, A.not.lt.le(c, 65536, e), h)

def point.two(small: Bool, +c: U32, +out: String, +tail: String,
    e: {U32.is_lt(c, 2048) == small : Bool}, l: {U32.is_le(128, c) == True{} : Bool},
    h: {U32.is_le(c, 1114111) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}) ->
    {S.decode.from(S.point.two(small, c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  match small:
    case True{}:
      two(c, out, tail, l, A.lt.prev(c, 2048, 2047, {==}, {==}, e))
    case False{}:
      point.three(U32.is_lt(c, 65536), c, out, tail, {==}, A.not.lt.le(c, 2048, e), h, ns)

def point(ascii: Bool, +c: U32, +out: String, +tail: String,
    e: {U32.is_lt(c, 128) == ascii : Bool}, valid: S.scalar(c)) ->
    {S.decode.from(S.point(ascii, c, tail), S.idle(out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}:
  match ascii:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, e) :
        {S.decode.from(tail, S.lead(_, c, out)) == S.decode.from(tail, S.idle(S.emit(c, out))) : String}
      {==}
    case False{}:
      (h, ns) = valid
      point.two(U32.is_lt(c, 2048), c, out, tail, {==}, A.not.lt.le(c, 128, e), h, ns)
