import Base
import ./netip.bend as Netip
import ./show-word-proof.bend as W
import ./show-string-proof.bend as S
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def hex.go(s: String, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{c}, t}:
      hex.go(t, Netip.hex.step(Netip.hexval(c), acc))

def hextet(s: String) -> Maybe<&2, U32>:
  Netip.hex(S.field(s))

def read.fits(+s: String, h: N.le(String.length(s), 4n), +p: Nat, e: {String.length(s) == 1n+p : Nat}) ->
  {hextet(s) == hex.go(s, Some{0}) : Maybe<&2, U32>}:
  match s:
    case SNil{}:
      Empty.absurd({None{} == Some{0} : Maybe<&2, U32>}, N.zero_ne_succ(p)(e))
    case SCon{Chr{a}, SNil{}}:
      {==}
    case SCon{Chr{a}, SCon{Chr{b}, SNil{}}}:
      {==}
    case SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SNil{}}}}:
      {==}
    case SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, SNil{}}}}}:
      {==}
    case SCon{+a, SCon{+b, SCon{+c, SCon{+d, SCon{+x, +t}}}}}:
      +s : String = SCon{a, SCon{b, SCon{c, SCon{d, SCon{x, t}}}}}
      Empty.absurd({hextet(s) == hex.go(s, Some{0}) : Maybe<&2, U32>}, B.false_ne_true()(h))

def code(+d: U32) -> U32:
  Bool.pick(U32, U32.is_lt(d, 10), U32.add(d, 48), U32.add(d, 87))

def lower.ascii(+c: U32) -> Bool:
  Bool.or(Bool.and(U32.is_le(48, c), U32.is_le(c, 57)), Bool.and(U32.is_le(97, c), U32.is_le(c, 102)))

def Glyph(+d: U32) -> Data:
  +Sigma<{Netip.hexval(code(d)) == d : U32}, _ =>
    +Sigma<{U32.is_eq(code(d), 46) == False{} : Bool}, _ =>
      +Sigma<{U32.is_eq(code(d), 47) == False{} : Bool}, _ =>
        +Sigma<{U32.is_eq(code(d), 58) == False{} : Bool}, _ => {lower.ascii(code(d)) == True{} : Bool}>>>>

def glyph.nat(n: Nat, h: N.lt(n, 16n)) -> Glyph(U32.from_nat(n)):
  match n:
    case 0n: ({==}, {==}, {==}, {==}, {==})
    case 1n: ({==}, {==}, {==}, {==}, {==})
    case 2n: ({==}, {==}, {==}, {==}, {==})
    case 3n: ({==}, {==}, {==}, {==}, {==})
    case 4n: ({==}, {==}, {==}, {==}, {==})
    case 5n: ({==}, {==}, {==}, {==}, {==})
    case 6n: ({==}, {==}, {==}, {==}, {==})
    case 7n: ({==}, {==}, {==}, {==}, {==})
    case 8n: ({==}, {==}, {==}, {==}, {==})
    case 9n: ({==}, {==}, {==}, {==}, {==})
    case 10n: ({==}, {==}, {==}, {==}, {==})
    case 11n: ({==}, {==}, {==}, {==}, {==})
    case 12n: ({==}, {==}, {==}, {==}, {==})
    case 13n: ({==}, {==}, {==}, {==}, {==})
    case 14n: ({==}, {==}, {==}, {==}, {==})
    case 15n: ({==}, {==}, {==}, {==}, {==})
    case 16n+p:
      Empty.absurd(Glyph(U32.from_nat(16n+p)), N.lt_zero(p)(h))

def glyph(+d: U32, h: N.lt(U32.to_nat(d), 16n)) -> Glyph(d):
  %L.u32_from_to_nat(d) : Glyph(_)
  glyph.nat(U32.to_nat(d), h)

def cons(+d: U32, tail: String) -> String:
  SCon{Chr{code(d)}, tail}

def fixed.go(f: Nat, +n: U32, tail: String) -> String:
  match f:
    case 0n:
      tail
    case 1n+p:
      fixed.go(p, W.hi(n, 4), cons(W.lo(n, 4), tail))

def fixed(+n: U32, +f: Nat, tail: String) -> String:
  fixed.go(f, n, tail)

def step.glyph(+n: U32, +q: U32, +d: U32, +tail: String, e: {U32.add(U32.mul(q, 16), d) == n : U32}, h: N.lt(U32.to_nat(d), 16n), g: Glyph(d)) ->
  {hex.go(cons(d, tail), Some{q}) == hex.go(tail, Some{n}) : Maybe<&2, U32>}:
  (rd, dot, slash, colon, lower) = g
  +ok = Equal.trans(Bool, U32.is_lt(d, 16), Nat.is_lt(U32.to_nat(d), 16n), True{}, L.u32_is_lt_nat(d, 16), h)
  %Equal.sym(U32, Netip.hexval(code(d)), d, rd) : {hex.go(tail, Netip.hex.step(_, Some{q})) == hex.go(tail, Some{n}) : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(d, 16), True{}, ok) :
    {hex.go(tail, Bool.pick(Maybe<&2, U32>, _, Some{U32.add(U32.mul(q, 16), d)}, None{})) == hex.go(tail, Some{n}) : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, w => hex.go(tail, Some{w}), U32.add(U32.mul(q, 16), d), n, e)

def step(+n: U32, +tail: String) -> {hex.go(cons(W.lo(n, 4), tail), Some{W.hi(n, 4)}) == hex.go(tail, Some{n}) : Maybe<&2, U32>}:
  +d = W.lo(n, 4)
  +h = F.mask_lt(n, 4)
  step.glyph(n, W.hi(n, 4), d, tail, W.join(n, 4, {==}), h, glyph(d, h))

def shift.go(f: Nat, +n: U32) -> U32:
  match f:
    case 0n:
      n
    case 1n+p:
      shift.go(p, W.hi(n, 4))

def shift(+n: U32, +f: Nat) -> U32:
  shift.go(f, n)

def round.fixed(+f: Nat, +n: U32, +tail: String) ->
  {hex.go(fixed(n, f, tail), Some{shift(n, f)}) == hex.go(tail, Some{n}) : Maybe<&2, U32>}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +q = W.hi(n, 4)
      +s = cons(W.lo(n, 4), tail)
      Equal.trans(Maybe<&2, U32>, hex.go(fixed(q, p, s), Some{shift(q, p)}), hex.go(s, Some{q}), hex.go(tail, Some{n}),
        round.fixed(p, q, s), step(n, tail))

def shift.total(+f: Nat, +n: U32) -> {shift(n, f) == U32.shrn(n, Nat.mul(f, 4n)) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +q = W.hi(n, 4)
      Equal.trans(U32, shift(q, p), U32.shrn(q, Nat.mul(p, 4n)), U32.shrn(n, Nat.add(4n, Nat.mul(p, 4n))),
        shift.total(p, q), (%N.add_comm(Nat.mul(p, 4n), 4n) : {U32.shrn(q, Nat.mul(p, 4n)) == U32.shrn(n, _) : U32}; P.shrn_add(n, 4n, Nat.mul(p, 4n))))

def round.fit(+n: U32, +f: Nat, h: N.lt(U32.to_nat(n), L.pow2(Nat.mul(f, 4n)))) ->
  {hex.go(fixed(n, f, SNil{}), Some{0}) == Some{n} : Maybe<&2, U32>}:
  +k = Nat.mul(f, 4n)
  +zero = Equal.trans(U32, shift(n, f), U32.shrn(n, k), 0, shift.total(f, n), W.hi.zero(n, k, h))
  %zero : {hex.go(fixed(n, f, SNil{}), Some{_}) == Some{n} : Maybe<&2, U32>}
  round.fixed(f, n, SNil{})

def fixed.len(+f: Nat, +n: U32, +tail: String) -> {String.length(fixed(n, f, tail)) == Nat.add(f, String.length(tail)) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.trans(Nat, String.length(fixed(W.hi(n, 4), p, cons(W.lo(n, 4), tail))), Nat.add(p, 1n+String.length(tail)), 1n+Nat.add(p, String.length(tail)),
        fixed.len(p, W.hi(n, 4), cons(W.lo(n, 4), tail)), N.add_succ(p, String.length(tail)))

def Split(+n: U32, +f: Nat, +k: U32, +tail: String) -> Type:
  {fixed(n, 1n+f, tail) == cons(W.lo(shift(n, f), 4), fixed(W.lo(n, k), f, tail)) : String}

def split.step(+n: U32, +q: Nat, +k: U32, +j: U32, +tail: String, room: N.le(4n, U32.to_nat(k)),
  e: {U32.to_nat(k) == Nat.add(4n, U32.to_nat(j)) : Nat},
  h: Split(W.hi(n, 4), q, j, cons(W.lo(n, 4), tail))) -> Split(n, 1n+q, k, tail):
  +v = W.hi(n, 4)
  +low = W.lo(n, k)
  %W.lo.shift(n, 4n, j, k, e) :
    {fixed(v, 1n+q, cons(W.lo(n, 4), tail)) == cons(W.lo(shift(v, q), 4), fixed(_, q, cons(W.lo(low, 4), tail))) : String}
  %Equal.sym(U32, W.lo(low, 4), W.lo(n, 4), W.lo.nested(n, 4, k, room)) :
    {fixed(v, 1n+q, cons(W.lo(n, 4), tail)) == cons(W.lo(shift(v, q), 4), fixed(W.lo(v, j), q, cons(_, tail))) : String}
  h

def rest.nat(+k: U32, +x: Nat, room: N.le(4n, U32.to_nat(k)), e: {U32.to_nat(k) == Nat.add(4n, x) : Nat}) ->
  {U32.to_nat(U32.sub(k, 4)) == x : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, 4)), Nat.sub(U32.to_nat(k), 4n), L.u32_sub_nat(k, 4, room)) : {_ == x : Nat}
  %Equal.sym(Nat, U32.to_nat(k), Nat.add(4n, x), e) : {Nat.sub(_, 4n) == x : Nat}
  N.add_sub_cancel_left(4n, x)

def split(+f: Nat, +n: U32, +k: U32, +tail: String, +e: {U32.to_nat(k) == Nat.mul(f, 4n) : Nat}) -> Split(n, f, k, tail):
  match f:
    case 0n:
      {==}
    case 1n+ +q:
      +x = Nat.mul(q, 4n)
      +j = U32.sub(k, 4)
      +room : N.le(4n, U32.to_nat(k)) = (%Equal.sym(Nat, U32.to_nat(k), Nat.add(4n, x), e) : N.le(4n, _); N.le_add_right(4n, x))
      +eq = rest.nat(k, x, room, e)
      +total : {U32.to_nat(k) == Nat.add(4n, U32.to_nat(j)) : Nat} =
        (%Equal.sym(Nat, U32.to_nat(j), x, eq) : {U32.to_nat(k) == Nat.add(4n, _) : Nat}; e)
      split.step(n, q, k, j, tail, room, total, split(q, W.hi(n, 4), j, cons(W.lo(n, 4), tail), eq))

def format.bits(+n: U32, +p: Nat, +k: U32, +eq: {U32.to_nat(k) == Nat.mul(p, 4n) : Nat},
  hk: N.lt(U32.to_nat(k), 32n), h: N.lt(U32.to_nat(n), L.pow2(Nat.mul(1n+p, 4n)))) ->
  {fixed(n, 1n+p, SNil{}) == Netip.hex.char(W.hi(n, k)) ++ fixed(W.lo(n, k), p, SNil{}) : String}:
  +s = U32.to_nat(k)
  +v = W.hi(n, k)
  +t = fixed(W.lo(n, k), p, SNil{})
  +xs : {shift(n, p) == v : U32} =
    (%Equal.sym(Nat, U32.to_nat(k), Nat.mul(p, 4n), eq) : {shift(n, p) == U32.shrn(n, _) : U32}; shift.total(p, n))
  +h4 = W.upper.fit(n, k, 4n, Nat.mul(1n+p, 4n), hk, Equal.cong(Nat, Nat, x => Nat.add(4n, x), s, Nat.mul(p, 4n), eq), h)
  +m = F.and_mask_small(v, 4, {==}, h4)
  Equal.trans(String, fixed(n, 1n+p, SNil{}), cons(W.lo(shift(n, p), 4), t), cons(v, t), split(p, n, k, SNil{}, eq),
    (%Equal.sym(U32, shift(n, p), v, xs) : {cons(W.lo(_, 4), t) == cons(v, t) : String};
     Equal.cong(U32, String, d => cons(d, t), W.lo(v, 4), v, m)))

def one(+n: U32, h: N.lt(U32.to_nat(n), L.pow2(4n))) -> {fixed(n, 1n, SNil{}) == Netip.hex.char(n) : String}:
  Equal.cong(U32, String, d => cons(d, SNil{}), W.lo(n, 4), n, F.and_mask_small(n, 4, {==}, h))

def two(+n: U32, h: N.lt(U32.to_nat(n), L.pow2(8n))) -> {fixed(n, 2n, SNil{}) == Netip.hex.two(n) : String}:
  +x = W.lo(n, 4)
  +top = Netip.hex.char(W.hi(n, 4))
  Equal.trans(String, fixed(n, 2n, SNil{}), top ++ fixed(x, 1n, SNil{}), Netip.hex.two(n),
    format.bits(n, 1n, 4, {==}, {==}, h),
    Equal.cong(String, String, rest => top ++ rest, fixed(x, 1n, SNil{}), Netip.hex.char(x), one(x, F.mask_lt(n, 4))))

def three(+n: U32, h: N.lt(U32.to_nat(n), L.pow2(12n))) -> {fixed(n, 3n, SNil{}) == Netip.hex.three(n) : String}:
  +x = W.lo(n, 8)
  +top = Netip.hex.char(W.hi(n, 8))
  Equal.trans(String, fixed(n, 3n, SNil{}), top ++ fixed(x, 2n, SNil{}), Netip.hex.three(n),
    format.bits(n, 2n, 8, {==}, {==}, h),
    Equal.cong(String, String, rest => top ++ rest, fixed(x, 2n, SNil{}), Netip.hex.two(x), two(x, F.mask_lt(n, 8))))

def width.fit(+n: U32, +k: Nat, +l: Nat, e: {k == l : Nat}, h: N.lt(U32.to_nat(n), L.pow2(l))) -> N.lt(U32.to_nat(n), L.pow2(k)):
  %Equal.sym(Nat, k, l, e) : N.lt(U32.to_nat(n), L.pow2(_))
  h

def four(+n: U32, h: N.lt(U32.to_nat(n), L.pow2(16n))) -> {fixed(n, 4n, SNil{}) == Netip.hex.four(n) : String}:
  +x = W.lo(n, 12)
  +top = Netip.hex.char(W.hi(n, 12))
  Equal.trans(String, fixed(n, 4n, SNil{}), top ++ fixed(x, 3n, SNil{}), Netip.hex.four(n),
    format.bits(n, 3n, 12, {==}, {==}, width.fit(n, Nat.mul(4n, 4n), 16n, {==}, h)),
    Equal.cong(String, String, rest => top ++ rest, fixed(x, 3n, SNil{}), Netip.hex.three(x), three(x, F.mask_lt(n, 12))))

def Clean3(+s: String) -> Data:
  +Sigma<S.Clean(Chr{46}, s), _ => +Sigma<S.Clean(Chr{47}, s), _ => S.Clean(Chr{58}, s)>>

def clean.cons(+d: U32, +s: String, g: Glyph(d), c: Clean3(s)) -> Clean3(cons(d, s)):
  (rd, dot, slash, colon, lower) = g
  (x, y, z) = c
  ((dot, x), (slash, y), (colon, z))

def clean.fixed(+f: Nat, +n: U32, +s: String, c: Clean3(s)) -> Clean3(fixed(n, f, s)):
  match f:
    case 0n:
      c
    case 1n+p:
      +d = W.lo(n, 4)
      clean.fixed(p, W.hi(n, 4), cons(d, s), clean.cons(d, s, glyph(d, F.mask_lt(n, 4)), c))



def Text(+n: U32, +s: String) -> Data:
  +Sigma<{hextet(s) == Some{n} : Maybe<&2, U32>}, _ => Clean3(s)>

def text.fixed(+n: U32, +p: Nat, hf: N.le(1n+p, 4n), h: N.lt(U32.to_nat(n), L.pow2(Nat.mul(1n+p, 4n)))) ->
  Text(n, fixed(n, 1n+p, SNil{})):
  +s = fixed(n, 1n+p, SNil{})
  +sz : {String.length(s) == 1n+p : Nat} =
    (%N.add_zero(p) : {String.length(s) == 1n+_ : Nat}; fixed.len(1n+p, n, SNil{}))
  +ok = read.fits(s, (%Equal.sym(Nat, String.length(s), 1n+p, sz) : N.le(_, 4n); hf), p, sz)
  +r = Equal.trans(Maybe<&2, U32>, hextet(s), hex.go(s, Some{0}), Some{n}, ok, round.fit(n, 1n+p, h))
  (r, clean.fixed(1n+p, n, SNil{}, (Unit{}, Unit{}, Unit{})))

def text.format(+n: U32, +p: Nat, +s: String, hf: N.le(1n+p, 4n), h: N.lt(U32.to_nat(n), L.pow2(Nat.mul(1n+p, 4n))),
  e: {fixed(n, 1n+p, SNil{}) == s : String}) -> Text(n, s):
  %e : Text(n, _)
  text.fixed(n, p, hf, h)

def lt.word(+n: U32, +k: U32, +p: Nat, e: {U32.to_nat(k) == L.pow2(p) : Nat}, b: {U32.is_lt(n, k) == True{} : Bool}) ->
  N.lt(U32.to_nat(n), L.pow2(p)):
  %e : N.lt(U32.to_nat(n), _)
  %L.u32_is_lt_nat(n, k) : {_ == True{} : Bool}
  b

def below16(+n: U32, h: {U32.is_lt(n, 16) == True{} : Bool}) -> N.lt(U32.to_nat(n), L.pow2(4n)):
  lt.word(n, 16, 4n, F.shln_one_nat(4n, {==}), h)

def below256(+n: U32, h: {U32.is_lt(n, 256) == True{} : Bool}) -> N.lt(U32.to_nat(n), L.pow2(8n)):
  lt.word(n, 256, 8n, F.shln_one_nat(8n, {==}), h)

def below4096(+n: U32, h: {U32.is_lt(n, 4096) == True{} : Bool}) -> N.lt(U32.to_nat(n), L.pow2(12n)):
  lt.word(n, 4096, 12n, F.shln_one_nat(12n, {==}), h)

def many(+n: U32, b: Bool, e: {U32.is_lt(n, 4096) == b : Bool}, +h: N.lt(U32.to_nat(n), L.pow2(16n))) -> Text(n, Netip.hex.many(n, b)):
  match b:
    case True{}:
      +fit = below4096(n, e)
      text.format(n, 2n, Netip.hex.three(n), {==}, fit, three(n, fit))
    case False{}:
      text.format(n, 3n, Netip.hex.four(n), {==}, width.fit(n, Nat.mul(4n, 4n), 16n, {==}, h), four(n, h))

def more(+n: U32, b: Bool, e: {U32.is_lt(n, 256) == b : Bool}, h: N.lt(U32.to_nat(n), L.pow2(16n))) -> Text(n, Netip.hex.more(n, b)):
  match b:
    case True{}:
      +fit = below256(n, e)
      text.format(n, 1n, Netip.hex.two(n), {==}, fit, two(n, fit))
    case False{}:
      many(n, U32.is_lt(n, 4096), {==}, h)

def group.case(+n: U32, b: Bool, e: {U32.is_lt(n, 16) == b : Bool}, h: N.lt(U32.to_nat(n), L.pow2(16n))) -> Text(n, Netip.hex.group.small(n, b)):
  match b:
    case True{}:
      +fit = below16(n, e)
      text.format(n, 0n, Netip.hex.char(n), {==}, fit, one(n, fit))
    case False{}:
      more(n, U32.is_lt(n, 256), {==}, h)

def group(+n: U32, h: N.lt(U32.to_nat(n), L.pow2(16n))) -> Text(n, Netip.hex.group(n)):
  group.case(n, U32.is_lt(n, 16), {==}, h)
