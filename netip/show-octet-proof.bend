import Base
import ./netip.bend as Netip
import ./show-decimal-proof.bend as D
import ../bytes/decimal-proof.bend as Dec
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def head(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, t}:
      Bool.not(U32.is_eq(c, 48))

def add.zero.go(f: Nat, +tail: String) -> {U32.show.go(f, 0, tail) == tail : String}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def zero.go(+f: Nat, +n: U32, +tail: String, eq: {n == 0 : U32}) -> {U32.show.go(f, n, tail) == tail : String}:
  %Equal.sym(U32, n, 0, eq) : {U32.show.go(f, _, tail) == tail : String}
  add.zero.go(f, tail)

def eq.of.word(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a, b, N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; h)))

def not.of.digit(+d: U32, test: Bool, e: {U32.is_eq(D.char.code(d), 48) == test : Bool}, h: N.lt(U32.to_nat(d), 10n), nz: {U32.is_zero(d) == False{} : Bool}) ->
  {Bool.not(test) == True{} : Bool}:
  match test:
    case False{}:
      {==}
    case True{}:
      +same = eq.of.word(D.char.code(d), 48, e)
      +sub = Equal.cong(U32, U32, w => U32.sub(w, 48), D.char.code(d), 48, same)
      +digit0 = Equal.trans(U32, d, U32.sub(D.char.code(d), 48), 0,
        Equal.sym(U32, U32.sub(D.char.code(d), 48), d, D.char.sub(d, h)), sub)
      +bad : {True{} == False{} : Bool} = (%digit0 : {U32.is_zero(_) == False{} : Bool}; nz)
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false()(bad))

def last.digit(+n: U32, +q: U32, +d: U32, eq: {U32.add(U32.mul(q, 10), d) == n : U32}, z: {q == 0 : U32}) -> {d == n : U32}:
  Equal.trans(U32, d, U32.add(U32.mul(q, 10), d), n,
    (%Equal.sym(U32, q, 0, z) : {d == U32.add(U32.mul(_, 10), d) : U32}; Equal.sym(U32, U32.add(0, d), d, Dec.add_zero(d))), eq)

def head.final(+f: Nat, +n: U32, +tail: String, +eq: {U32.div(n, 10) == 0 : U32}, nz: {U32.is_zero(n) == False{} : Bool}) ->
  {head(U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail))) == True{} : Bool}:
  +q = U32.div(n, 10)
  +d = U32.mod(n, 10)
  +s = D.text.cons(n, tail)
  +e = last.digit(n, q, d, L.u32_div_mul_add_mod(n, 10, {==}), eq)
  +dz : {U32.is_zero(d) == False{} : Bool} = (%Equal.sym(U32, d, n, e) : {U32.is_zero(_) == False{} : Bool}; nz)
  %Equal.sym(String, U32.show.go(f, q, s), s, zero.go(f, q, s, eq)) : {head(_) == True{} : Bool}
  not.of.digit(d, U32.is_eq(D.char.code(d), 48), {==}, D.digit.lt(n), dz)

def head.next(+f: Nat, +n: U32, +tail: String, z: Bool, eq: {U32.is_zero(U32.div(n, 10)) == z : Bool},
  nz: {U32.is_zero(n) == False{} : Bool}, rest: @h:{U32.is_zero(U32.div(n, 10)) == False{} : Bool} ->
    {head(U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail))) == True{} : Bool}) ->
  {head(U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail))) == True{} : Bool}:
  match z:
    case True{}:
      head.final(f, n, tail, D.zero.eq(U32.div(n, 10), eq), nz)
    case False{}:
      rest(eq)

def head.go(+f: Nat, +n: U32, +tail: String, +h: {Dec.divide(f, n) == 0 : U32}, +nz: {U32.is_zero(n) == False{} : Bool}) ->
  {head(U32.show.go(f, n, tail)) == True{} : Bool}:
  match f:
    case 0n:
      +bad : {True{} == False{} : Bool} = (%h : {U32.is_zero(_) == False{} : Bool}; nz)
      Empty.absurd({head(tail) == True{} : Bool}, B.true_ne_false()(bad))
    case 1n+ +p:
      +q = U32.div(n, 10)
      %Equal.sym(Bool, U32.is_zero(n), False{}, nz) : {head(U32.show.fin(p, tail, n, _)) == True{} : Bool}
      head.next(p, n, tail, U32.is_zero(q), {==}, nz, e => head.go(p, q, D.text.cons(n, tail), h, e))

def len.trim.fin(+f: Nat, +g: Nat, +n: U32, +tail: String, z: Bool,
  e: {U32.show.go(Nat.add(f, g), U32.div(n, 10), D.text.cons(n, tail)) == U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail)) : String}) ->
  {U32.show.fin(Nat.add(f, g), tail, n, z) == U32.show.fin(f, tail, n, z) : String}:
  match z:
    case True{}:
      {==}
    case False{}:
      e

def len.trim(+f: Nat, +g: Nat, +n: U32, +tail: String, h: {Dec.divide(f, n) == 0 : U32}) ->
  {U32.show.go(Nat.add(f, g), n, tail) == U32.show.go(f, n, tail) : String}:
  match f:
    case 0n:
      zero.go(g, n, tail, h)
    case 1n+ +p:
      len.trim.fin(p, g, n, tail, U32.is_zero(n), len.trim(p, g, U32.div(n, 10), D.text.cons(n, tail), h))

def len.bound.fin(+f: Nat, +n: U32, +tail: String, z: Bool,
  h: N.le(String.length(U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail))), Nat.add(f, 1n+String.length(tail)))) ->
  N.le(String.length(U32.show.fin(f, tail, n, z)), 1n+Nat.add(f, String.length(tail))):
  match z:
    case True{}:
      +k = String.length(tail)
      N.le_trans(k, Nat.add(f, k), 1n+Nat.add(f, k), N.le_add_left(k, f), N.le_succ(Nat.add(f, k)))
    case False{}:
      +k = String.length(tail)
      %N.add_succ(f, k) : N.le(String.length(U32.show.go(f, U32.div(n, 10), D.text.cons(n, tail))), _)
      h

def len.bound(+f: Nat, +n: U32, +tail: String) -> N.le(String.length(U32.show.go(f, n, tail)), Nat.add(f, String.length(tail))):
  match f:
    case 0n:
      N.le_refl(String.length(tail))
    case 1n+ +p:
      len.bound.fin(p, n, tail, U32.is_zero(n), len.bound(p, U32.div(n, 10), D.text.cons(n, tail)))

def lead.of.head(+s: String, hh: {head(s) == True{} : Bool}, hl: N.le(String.length(s), 3n)) ->
  {Netip.octet(s) == Netip.octet.max(D.dec.go(s, Some{0})) : Maybe<&2, U32>}:
  match s:
    case SNil{}:
      Empty.absurd({None{} == Netip.octet.max(Some{0}) : Maybe<&2, U32>}, B.false_ne_true()(hh))
    case SCon{Chr{a}, SNil{}}:
      {==}
    case SCon{Chr{+a}, SCon{Chr{+b}, SNil{}}}:
      +x = D.dec.go(SCon{Chr{a}, SCon{Chr{b}, SNil{}}}, Some{0})
      Equal.cong(Bool, Maybe<&2, U32>, ok => Netip.octet.ok(ok, x), Bool.not(U32.is_eq(a, 48)), True{}, hh)
    case SCon{Chr{+a}, SCon{Chr{+b}, SCon{Chr{+c}, SNil{}}}}:
      +x = D.dec.go(SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SNil{}}}}, Some{0})
      Equal.cong(Bool, Maybe<&2, U32>, ok => Netip.octet.ok(ok, x), Bool.not(U32.is_eq(a, 48)), True{}, hh)
    case SCon{Chr{+a}, SCon{Chr{+b}, SCon{Chr{+c}, SCon{+d, +t}}}}:
      +x = D.dec.go(SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{d, t}}}}, Some{0})
      Empty.absurd({None{} == Netip.octet.max(x) : Maybe<&2, U32>}, B.false_ne_true()(hl))

def show.lead(+n: U32, +z: Bool, eq: {U32.is_zero(n) == z : Bool}, bound: {U32.is_le(n, 255) == True{} : Bool}) ->
  {Netip.octet(U32.show.if(n, z)) == Netip.octet.max(D.dec.go(U32.show.if(n, z), Some{0})) : Maybe<&2, U32>}:
  match z:
    case True{}:
      {==}
    case False{}:
      +zero = Dec.zero_of_le(Dec.divide(3n, n), Dec.divide_le(3n, n, 255, bound))
      +len : N.le(String.length(U32.show.go(10n, n, SNil{})), 3n) =
        (%Equal.sym(String, U32.show.go(10n, n, SNil{}), U32.show.go(3n, n, SNil{}), len.trim(3n, 7n, n, SNil{}, zero)) : N.le(String.length(_), 3n);
         len.bound(3n, n, SNil{}))
      lead.of.head(U32.show.go(10n, n, SNil{}), head.go(10n, n, SNil{}, Dec.zero_of_le(Dec.divide(10n, n), Dec.divide_zero(n)), eq), len)

def parse(+n: U32, +bound: {U32.is_le(n, 255) == True{} : Bool}) -> {Netip.octet(U32.show(n)) == Some{n} : Maybe<&2, U32>}:
  +x = D.dec.go(U32.show(n), Some{0})
  %Equal.sym(Maybe<&2, U32>, Netip.octet(U32.show(n)), Netip.octet.max(x), show.lead(n, U32.is_zero(n), {==}, bound)) :
    {_ == Some{n} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, x, Some{n}, D.octet(n)) : {Netip.octet.max(_) == Some{n} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_le(n, 255), True{}, bound) : {Bool.pick(Maybe<&2, U32>, _, Some{n}, None{}) == Some{n} : Maybe<&2, U32>}
  {==}

def read.head(+n: U32, +s: String, h: {head(s) == True{} : Bool}, read: {U32.read.go(s, 0) == Some{n} : Maybe<&2, U32>}) ->
  {U32.read(s) == Some{n} : Maybe<&2, U32>}:
  match s:
    case SNil{}:
      Empty.absurd({U32.read(SNil{}) == Some{n} : Maybe<&2, U32>}, B.false_ne_true()(h))
    case SCon{c, t}:
      read

def read.show(+n: U32, z: Bool, e: {U32.is_zero(n) == z : Bool},
  read: {U32.read.go(U32.show.if(n, z), 0) == Some{n} : Maybe<&2, U32>}) -> {U32.read(U32.show.if(n, z)) == Some{n} : Maybe<&2, U32>}:
  match z:
    case True{}:
      read
    case False{}:
      read.head(n, U32.show.go(10n, n, SNil{}), head.go(10n, n, SNil{}, Dec.zero_of_le(Dec.divide(10n, n), Dec.divide_zero(n)), e), read)

def number(+n: U32) -> {U32.read(U32.show(n)) == Some{n} : Maybe<&2, U32>}:
  read.show(n, U32.is_zero(n), {==}, D.base(n))
