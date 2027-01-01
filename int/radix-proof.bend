import Base
import ./int.bend as Int
import ./word-model.bend as M
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./LAWS.bend as Laws
import bend-mathlib@0.8.0.0/u32.bend as MU32

def digit_props(+d: U32, c: Char, +t: String) -> Type:
  match c:
    case Chr{+x}:
      {Int.Radix.value(x) == d : U32} &
      {Int.Radix.sign(SCon{Chr{x}, t}) == (False{}, SCon{Chr{x}, t}) : Bool & String}

# The table covers exactly the digit alphabet admitted by supported radices.
def digit_nat(+d: Nat, +t: String, h: MNat.lt(d, 36n)) ->
  digit_props(U32.from_nat(d), Int.Radix.digit(U32.from_nat(d)), t):
  match d:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n:
      ({==}, {==})
    case 9n:
      ({==}, {==})
    case 10n:
      ({==}, {==})
    case 11n:
      ({==}, {==})
    case 12n:
      ({==}, {==})
    case 13n:
      ({==}, {==})
    case 14n:
      ({==}, {==})
    case 15n:
      ({==}, {==})
    case 16n:
      ({==}, {==})
    case 17n:
      ({==}, {==})
    case 18n:
      ({==}, {==})
    case 19n:
      ({==}, {==})
    case 20n:
      ({==}, {==})
    case 21n:
      ({==}, {==})
    case 22n:
      ({==}, {==})
    case 23n:
      ({==}, {==})
    case 24n:
      ({==}, {==})
    case 25n:
      ({==}, {==})
    case 26n:
      ({==}, {==})
    case 27n:
      ({==}, {==})
    case 28n:
      ({==}, {==})
    case 29n:
      ({==}, {==})
    case 30n:
      ({==}, {==})
    case 31n:
      ({==}, {==})
    case 32n:
      ({==}, {==})
    case 33n:
      ({==}, {==})
    case 34n:
      ({==}, {==})
    case 35n:
      ({==}, {==})
    case 36n+p:
      Empty.absurd(digit_props(U32.from_nat(36n+p), Int.Radix.digit(U32.from_nat(36n+p)), t),
        MNat.lt_irrefl(p)(MNat.lt_of_lt_of_le(p, 0n, p, h, MNat.zero_le(p))))

def digit(+d: U32, +t: String, h: MNat.lt(U32.to_nat(d), 36n)) ->
  digit_props(d, Int.Radix.digit(d), t):
  %Lemmas.u32_from_to_nat(d) : digit_props(_, Int.Radix.digit(_), t)
  digit_nat(U32.to_nat(d), t, h)

def quotient_fits(+r: Nat, +q: Nat, +d: Nat, +m: Nat,
  positive: MNat.lt(0n, r), fits: MNat.le(Nat.add(Nat.mul(q, r), d), m)) ->
  MNat.le(q, Nat.div(Nat.sub(m, d), r)):
  match r:
    case 0n:
      Empty.absurd(MNat.le(q, Nat.div(Nat.sub(m, d), 0n)), MNat.lt_irrefl(0n)(positive))
    case 1n+ +p:
      %Equal.sym(Bool, Nat.is_le(q, Nat.div(Nat.sub(m, d), 1n+p)),
        Nat.is_le(Nat.mul(q, 1n+p), Nat.sub(m, d)),
        MNat.le_div_iff_mul_le(q, Nat.sub(m, d), p)) : {_ == True{} : Bool}
      %MNat.add_sub_cancel(Nat.mul(q, 1n+p), d) : MNat.le(_, Nat.sub(m, d))
      MNat.sub_le_sub_right(Nat.add(Nat.mul(q, 1n+p), d), m, fits, d)

def parse_guard(+q: U32, +r: U32, +d: U32, +m: U32,
  +positive: MNat.lt(0n, U32.to_nat(r)),
  +fits: MNat.le(Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(r)), U32.to_nat(d)), U32.to_nat(m))) ->
  {U32.is_le(q, U32.div(U32.sub(m, d), r)) == True{} : Bool}:
  +nq = U32.to_nat(q)
  +nr = U32.to_nat(r)
  +nd = U32.to_nat(d)
  +nm = U32.to_nat(m)
  +prod = Nat.mul(nq, nr)
  +le = MNat.le_trans(nd, Nat.add(prod, nd), nm, MNat.le_add_left(nd, prod), fits)
  %Equal.sym(Bool, U32.is_le(q, U32.div(U32.sub(m, d), r)),
    Nat.is_le(nq, U32.to_nat(U32.div(U32.sub(m, d), r))),
    Lemmas.u32_is_le_nat(q, U32.div(U32.sub(m, d), r))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.div(U32.sub(m, d), r)),
    Nat.div(U32.to_nat(U32.sub(m, d)), nr),
    Lemmas.u32_div_nat(U32.sub(m, d), r, positive)) : MNat.le(nq, _)
  %Equal.sym(Nat, U32.to_nat(U32.sub(m, d)), Nat.sub(nm, nd),
    Lemmas.u32_sub_nat(m, d, le)) : MNat.le(nq, Nat.div(_, nr))
  quotient_fits(nr, nq, nd, nm, positive, fits)

def parse_valid(+q: U32, +r: U32, +d: U32, +m: U32,
  dl: MNat.lt(U32.to_nat(d), U32.to_nat(r)),
  positive: MNat.lt(0n, U32.to_nat(r)),
  fits: MNat.le(Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(r)), U32.to_nat(d)), U32.to_nat(m))) ->
  {Int.Nar.read.dig(Bool.and(U32.is_lt(d, r), U32.is_le(q, U32.div(U32.sub(m, d), r))), r, q, d) ==
    Some{U32.add(U32.mul(q, r), d)} : Maybe<&2, U32>}:
  +hlt = Equal.trans(Bool, U32.is_lt(d, r), Nat.is_lt(U32.to_nat(d), U32.to_nat(r)), True{},
    Lemmas.u32_is_lt_nat(d, r), dl)
  %Equal.sym(Bool, U32.is_lt(d, r), True{}, hlt) :
    {Int.Nar.read.dig(Bool.and(_, U32.is_le(q, U32.div(U32.sub(m, d), r))), r, q, d) ==
      Some{U32.add(U32.mul(q, r), d)} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_le(q, U32.div(U32.sub(m, d), r)), True{},
    parse_guard(q, r, d, m, positive, fits)) :
    {Int.Nar.read.dig(_, r, q, d) == Some{U32.add(U32.mul(q, r), d)} : Maybe<&2, U32>}
  {==}

def step_props(+r: U32, +m: U32, +q: U32, +a: U32, c: Char) -> Type:
  match c:
    case Chr{x}:
      {Int.Nar.read.step(r, m, Some{q}, x) == Some{a} : Maybe<&2, U32>}

def parse_digit(+r: U32, +m: U32, +q: U32, +d: U32, c: Char,
  decl: digit_props(d, c, SNil{}), dl: MNat.lt(U32.to_nat(d), U32.to_nat(r)),
  positive: MNat.lt(0n, U32.to_nat(r)),
  fits: MNat.le(Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(r)), U32.to_nat(d)), U32.to_nat(m))) ->
  step_props(r, m, q, U32.add(U32.mul(q, r), d), c):
  match c:
    case Chr{+x}:
      (decode, unused) = decl
      %Equal.sym(U32, Int.Radix.value(x), d, decode) :
        {Int.Nar.read.dig(Bool.and(U32.is_lt(_, r), U32.is_le(q, U32.div(U32.sub(m, _), r))), r, q, _) ==
          Some{U32.add(U32.mul(q, r), d)} : Maybe<&2, U32>}
      parse_valid(q, r, d, m, dl, positive, fits)

def parse_seed(+r: U32, +m: U32, +d: U32, c: Char, +t: String,
  sign: digit_props(d, c, t)) ->
  {Int.Nar.read.if(True{}, r, m, SCon{c, t}) ==
    Int.Nar.read.go(SCon{c, t}, r, m, Some{0}) : Maybe<&2, U32>}:
  match c:
    case Chr{+x}:
      (unused, e) = sign
      %Equal.sym(Bool & String, Int.Radix.sign(SCon{Chr{x}, t}), (False{}, SCon{Chr{x}, t}), e) :
        {Int.Nar.read.split(r, m, _) == Int.Nar.read.go(SCon{Chr{x}, t}, r, m, Some{0}) : Maybe<&2, U32>}
      {==}

def parse_peel(+r: U32, +m: U32, +q: U32, +a: U32, c: Char, +t: String,
  step: step_props(r, m, q, a, c)) ->
  {Int.Nar.read.go(SCon{c, t}, r, m, Some{q}) ==
    Int.Nar.read.go(t, r, m, Some{a}) : Maybe<&2, U32>}:
  match c:
    case Chr{x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, acc => Int.Nar.read.go(t, r, m, acc),
        Int.Nar.read.step(r, m, Some{q}, x), Some{a}, step)

def peel_divmod(+r: U32, +m: U32, +a: U32, +t: String,
  +positive: MNat.lt(0n, U32.to_nat(r)), small: MNat.le(U32.to_nat(r), 36n),
  fits: MNat.le(U32.to_nat(a), U32.to_nat(m)),
  spec: {Nat.add(Nat.mul(U32.to_nat(U32.div(a, r)), U32.to_nat(r)), U32.to_nat(U32.mod(a, r))) == U32.to_nat(a) : Nat} &
    MNat.lt(U32.to_nat(U32.mod(a, r)), U32.to_nat(r))) ->
  {Int.Nar.read.go(SCon{Int.Radix.digit(U32.mod(a, r)), t}, r, m, Some{U32.div(a, r)}) ==
    Int.Nar.read.go(t, r, m, Some{a}) : Maybe<&2, U32>}:
  (+eq, +hr) = spec
  +q = U32.div(a, r)
  +d = U32.mod(a, r)
  +c = Int.Radix.digit(d)
  +dn = U32.to_nat(d)
  +max = U32.to_nat(m)
  +val = Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(r)), dn)
  +hd = MNat.lt_of_lt_of_le(dn, U32.to_nat(r), 36n, hr, small)
  %Lemmas.div_mul_add_mod.go(a, r, eq) :
    {Int.Nar.read.go(SCon{c, t}, r, m, Some{q}) == Int.Nar.read.go(t, r, m, Some{_}) : Maybe<&2, U32>}
  parse_peel(r, m, q, U32.add(U32.mul(q, r), d), c, t,
    parse_digit(r, m, q, d, c, digit(d, SNil{}, hd), hr, positive,
      (%Equal.sym(Nat, val, U32.to_nat(a), eq) : MNat.le(_, max)
        fits)))

def quotient_le(+a: U32, +r: U32, positive: MNat.lt(0n, U32.to_nat(r))) ->
  MNat.le(U32.to_nat(U32.div(a, r)), U32.to_nat(a)):
  %Equal.sym(Nat, U32.to_nat(U32.div(a, r)), Nat.div(U32.to_nat(a), U32.to_nat(r)),
    Lemmas.u32_div_nat(a, r, positive)) : MNat.le(_, U32.to_nat(a))
  MNat.div_le_self(U32.to_nat(a), U32.to_nat(r))

def quotient_half_nat(+q: Nat, +r: Nat, +x: Nat, +lim: Nat,
  hr: MNat.le(2n, r), hx: MNat.lt(x, Nat.double(lim)),
  hq: MNat.le(Nat.mul(q, r), x)) -> MNat.lt(q, lim):
  Lemmas.lt_of_double_lt(q, lim,
    MNat.lt_of_le_of_lt(Nat.double(q), x, Nat.double(lim),
      (
        %MNat.double_eq_add_sym(q) : MNat.le(_, x)
        %MNat.mul_two(q) : MNat.le(_, x)
        MNat.le_trans(Nat.mul(q, 2n), Nat.mul(q, r), x, MNat.mul_le_mul_left(2n, r, q, hr), hq)
      ), hx))

def quotient_half(+a: U32, +r: U32, +lim: Nat,
  hr: MNat.le(2n, U32.to_nat(r)), hx: MNat.lt(U32.to_nat(a), Nat.double(lim)),
  spec: {Nat.add(Nat.mul(U32.to_nat(U32.div(a, r)), U32.to_nat(r)), U32.to_nat(U32.mod(a, r))) == U32.to_nat(a) : Nat} &
    MNat.lt(U32.to_nat(U32.mod(a, r)), U32.to_nat(r))) ->
  MNat.lt(U32.to_nat(U32.div(a, r)), lim):
  (e, unused) = spec
  +q = U32.to_nat(U32.div(a, r))
  +rn = U32.to_nat(r)
  +d = U32.to_nat(U32.mod(a, r))
  +x = U32.to_nat(a)
  quotient_half_nat(q, rn, x, lim, hr, hx,
    (%e : MNat.le(Nat.mul(q, rn), _)
      MNat.le_add_right(Nat.mul(q, rn), d)))

def zero_if(+x: U32, h: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  Lemmas.u32_to_nat_inj(x, 0,
    (
      +e : {Nat.is_eq(U32.to_nat(x), 0n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), 0n), U32.is_zero(x), True{},
          Equal.sym(Bool, U32.is_zero(x), Nat.is_eq(U32.to_nat(x), 0n), Lemmas.u32_is_eq_nat(x, 0)), h)
      MNat.eq_of_is_eq(U32.to_nat(x), 0n, e)
    ))

def no_digits(+x: U32, bound: MNat.lt(U32.to_nat(x), 1n)) -> {x == 0 : U32}:
  +a = U32.to_nat(x)
  Lemmas.u32_to_nat_inj(x, 0, MNat.le_antisymm(a, 0n, MNat.le_of_lt_succ(a, 0n, bound), MNat.zero_le(a)))

def remainder_small(+r: U32, +a: U32, small: MNat.le(U32.to_nat(r), 36n),
  spec: {Nat.add(Nat.mul(U32.to_nat(U32.div(a, r)), U32.to_nat(r)), U32.to_nat(U32.mod(a, r))) == U32.to_nat(a) : Nat} &
    MNat.lt(U32.to_nat(U32.mod(a, r)), U32.to_nat(r))) ->
  MNat.lt(U32.to_nat(U32.mod(a, r)), 36n):
  (unused, h) = spec
  MNat.lt_of_lt_of_le(U32.to_nat(U32.mod(a, r)), U32.to_nat(r), 36n, h, small)

# Peeling a digit preserves the parser state through its accumulated suffix.
def read_show(+f: Nat, z: Bool, +r: U32, +m: U32, +x: U32, +acc: String,
  +base: MNat.le(2n, U32.to_nat(r)), +small: MNat.le(U32.to_nat(r), 36n),
  +fits: MNat.le(U32.to_nat(x), U32.to_nat(m)),
  fuel: MNat.lt(U32.to_nat(x), Lemmas.pow2(f)),
  empty: {z == True{} : Bool} -> {x == 0 : U32},
  seed: {Int.Nar.read.if(True{}, r, m, acc) == Int.Nar.read.go(acc, r, m, Some{0}) : Maybe<&2, U32>}) ->
  {Int.Nar.read.if(True{}, r, m, Int.Nar.show.go(f, r, acc, z, x)) ==
    Int.Nar.read.go(acc, r, m, Some{x}) : Maybe<&2, U32>}:
  match f z:
    case 0n _:
      %Equal.sym(U32, x, 0, no_digits(x, fuel)) :
        {Int.Nar.read.if(True{}, r, m, acc) == Int.Nar.read.go(acc, r, m, Some{_}) : Maybe<&2, U32>}
      seed
    case 1n+p True{}:
      %Equal.sym(U32, x, 0, empty({==})) :
        {Int.Nar.read.if(True{}, r, m, acc) == Int.Nar.read.go(acc, r, m, Some{_}) : Maybe<&2, U32>}
      seed
    case 1n+ +p False{}:
      +positive = MNat.lt_of_lt_of_le(0n, 2n, U32.to_nat(r), {==}, base)
      +q = U32.div(x, r)
      +d = U32.mod(x, r)
      +c = Int.Radix.digit(d)
      +more = {SCon{c, acc} : String}
      +done = U32.is_zero(q)
      Equal.trans(Maybe<&2, U32>,
        Int.Nar.read.if(True{}, r, m, Int.Nar.show.go(p, r, more, done, q)),
        Int.Nar.read.go(more, r, m, Some{q}), Int.Nar.read.go(acc, r, m, Some{x}),
        read_show(p, done, r, m, q, more, base, small,
          MNat.le_trans(U32.to_nat(q), U32.to_nat(x), U32.to_nat(m), quotient_le(x, r, positive), fits),
          quotient_half(x, r, Lemmas.pow2(p), base, fuel, Lemmas.u32_divmod_nat(x, r, positive)),
          h => zero_if(q, h),
          parse_seed(r, m, d, c, acc, digit(d, acc, remainder_small(r, x, small, Lemmas.u32_divmod_nat(x, r, positive))))),
        peel_divmod(r, m, x, acc, positive, small, fits, Lemmas.u32_divmod_nat(x, r, positive)))

def narrow_round(+f: Nat, +r: U32, +m: U32, +x: U32,
  +base: MNat.le(2n, U32.to_nat(r)), +small: MNat.le(U32.to_nat(r), 36n),
  +fits: MNat.le(U32.to_nat(x), U32.to_nat(m)), fuel: MNat.lt(U32.to_nat(x), Lemmas.pow2(1n+f))) ->
  {Int.Nar.read.if(True{}, r, m, Int.Nar.show.go(1n+f, r, SNil{}, False{}, x)) == Some{x} : Maybe<&2, U32>}:
  +positive = MNat.lt_of_lt_of_le(0n, 2n, U32.to_nat(r), {==}, base)
  +q = U32.div(x, r)
  +d = U32.mod(x, r)
  +c = Int.Radix.digit(d)
  +acc = {SCon{c, SNil{}} : String}
  +done = U32.is_zero(q)
  Equal.trans(Maybe<&2, U32>, Int.Nar.read.if(True{}, r, m, Int.Nar.show.go(f, r, acc, done, q)),
    Int.Nar.read.go(acc, r, m, Some{q}), Some{x},
    read_show(f, done, r, m, q, acc, base, small,
      MNat.le_trans(U32.to_nat(q), U32.to_nat(x), U32.to_nat(m), quotient_le(x, r, positive), fits),
      quotient_half(x, r, Lemmas.pow2(f), base, fuel, Lemmas.u32_divmod_nat(x, r, positive)),
      h => zero_if(q, h),
      parse_seed(r, m, d, c, SNil{}, digit(d, SNil{}, remainder_small(r, x, small, Lemmas.u32_divmod_nat(x, r, positive))))),
    peel_divmod(r, m, x, SNil{}, positive, small, fits, Lemmas.u32_divmod_nat(x, r, positive)))

def radix_ok(+r: U32, lo: MNat.le(2n, U32.to_nat(r)), hi: MNat.le(U32.to_nat(r), 36n)) ->
  {Int.Radix.ok(r) == True{} : Bool}:
  +ge = Equal.trans(Bool, U32.is_ge(r, 2), Nat.is_le(2n, U32.to_nat(r)), True{}, Lemmas.u32_ge_le(r, 2), lo)
  +le = Equal.trans(Bool, U32.is_le(r, 36), Nat.is_le(U32.to_nat(r), 36n), True{}, Lemmas.u32_is_le_nat(r, 36), hi)
  %Equal.sym(Bool, U32.is_ge(r, 2), True{}, ge) : {Bool.and(_, U32.is_le(r, 36)) == True{} : Bool}
  le

def clamp_id(+r: U32, lo: MNat.le(2n, U32.to_nat(r)), hi: MNat.le(U32.to_nat(r), 36n)) ->
  {Int.Radix.clamp(r) == r : U32}:
  Lemmas.u32_to_nat_inj(Int.Radix.clamp(r), r,
    (
      +n = U32.to_nat(r)
      %MU32.u32_min_to_nat_sym(U32.max(r, 2), 36) : {_ == n : Nat}
      %MU32.u32_max_to_nat_sym(r, 2) : {Nat.min(_, 36n) == n : Nat}
      %Equal.sym(Nat, Nat.max(n, 2n), n, MNat.max_eq_left(n, 2n, lo)) : {Nat.min(_, 36n) == n : Nat}
      MNat.min_eq_left(n, 36n, hi)
    ))

def narrow_radix(+r: U32, +m: U32, +x: U32,
  +lo: MNat.le(2n, U32.to_nat(r)), +hi: MNat.le(U32.to_nat(r), 36n),
  fits: MNat.le(U32.to_nat(x), U32.to_nat(m))) ->
  {Int.Nar.read(r, m, Int.Nar.show(r, x)) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, Int.Radix.clamp(r), r, clamp_id(r, lo, hi)) :
    {Int.Nar.read(r, m, Int.Nar.show.go(32n, _, SNil{}, False{}, x)) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, Int.Radix.ok(r), True{}, radix_ok(r, lo, hi)) :
    {Int.Nar.read.if(_, r, m, Int.Nar.show.go(32n, r, SNil{}, False{}, x)) == Some{x} : Maybe<&2, U32>}
  narrow_round(31n, r, m, x, lo, hi, fits, Lemmas.u32_to_nat_lt(x))

def narrow_radix_in_range(+r: U32, +m: U32, +x: U32,
  lo: MNat.le(2n, U32.to_nat(r)), hi: MNat.le(U32.to_nat(r), 36n),
  valid: {U32.is_le(x, m) == True{} : Bool}) ->
  {Int.Nar.read(r, m, Int.Nar.show(r, x)) == Some{x} : Maybe<&2, U32>}:
  narrow_radix(r, m, x, lo, hi,
    (%Lemmas.u32_is_le_nat(x, m) : {_ == True{} : Bool}
      valid))

def Laws.u8_radix_inverse(r, a, lo, hi, valid):
  match a:
    case Int.U8{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Int.U8>, Int.U8.some,
        Int.Nar.read(r, 255, Int.Nar.show(r, x)), Some{x}, narrow_radix_in_range(r, 255, x, lo, hi, valid))

def Laws.u16_radix_inverse(r, a, lo, hi, valid):
  match a:
    case Int.U16{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Int.U16>, Int.U16.some,
        Int.Nar.read(r, 65535, Int.Nar.show(r, x)), Some{x}, narrow_radix_in_range(r, 65535, x, lo, hi, valid))

def high_bit_order(upper: Cmp, low: Bool, h: {Cmp.is_le(upper) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(low, True{}, upper)) == True{} : Bool}:
  match upper low:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      h

def word_fits_max(+n: Nat, x: Word(n)) ->
  {Cmp.is_le(Word.cmp(n, x, M.Int.ones(n))) == True{} : Bool}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{low, +t}:
      high_bit_order(Word.cmp(p, t, M.Int.ones(p)), low, word_fits_max(p, t))

def u32_fits_max(x: U32) -> {U32.is_le(x, 4294967295) == True{} : Bool}:
  match x:
    case U32{w}:
      word_fits_max(32n, w)

def Laws.u32_radix_inverse(r, a, lo, hi):
  narrow_radix_in_range(r, 4294967295, a, lo, hi, u32_fits_max(a))
