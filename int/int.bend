# Fixed-width integers U8, U16, U64, I32 and I64: wrapping, checked and saturating arithmetic, and text in radix 2 to 36.
import Base

# Digit d below 36 as '0'..'9', then 'a'..'z'.
def Radix.digit.if(lo: Bool, d: U32) -> Char:
  match lo:
    case True{}:
      Chr{U32.add(48, d)}
    case False{}:
      Chr{U32.add(87, d)}

def Radix.digit(+d: U32) -> Char:
  Radix.digit.if(U32.is_lt(d, 10), d)

def Radix.in(+c: U32, lo: U32, hi: U32) -> Bool:
  Bool.and(U32.is_ge(c, lo), U32.is_le(c, hi))

def Radix.value.lower(ok: Bool, c: U32) -> U32:
  match ok:
    case True{}:
      U32.sub(c, 87)
    case False{}:
      36

def Radix.value.upper(ok: Bool, +c: U32) -> U32:
  match ok:
    case True{}:
      U32.sub(c, 55)
    case False{}:
      Radix.value.lower(Radix.in(c, 97, 122), c)

def Radix.value.if(ok: Bool, +c: U32) -> U32:
  match ok:
    case True{}:
      U32.sub(c, 48)
    case False{}:
      Radix.value.upper(Radix.in(c, 65, 90), c)

# The value of a digit in either case, or 36 when c is not a digit.
def Radix.value(+c: U32) -> U32:
  Radix.value.if(Radix.in(c, 48, 57), c)

def Radix.clamp(r: U32) -> U32:
  U32.clamp(r, 2, 36)

def Radix.ok(+r: U32) -> Bool:
  Radix.in(r, 2, 36)

def Radix.sign.if(neg: Bool, pos: Bool, c: Char, t: String) -> Bool & String:
  match neg:
    case True{}:
      (True{}, t)
    case False{}:
      match pos:
        case True{}:
          (False{}, t)
        case False{}:
          (False{}, SCon{c, t})

# Splits one leading '-' or '+' off s: (negative, rest).
def Radix.sign(s: String) -> Bool & String:
  match s:
    case SNil{}:
      (False{}, SNil{})
    case SCon{Chr{x}, t}:
      +c = {x : U32}
      Radix.sign.if(U32.is_eq(c, 45), U32.is_eq(c, 43), Chr{c}, t)

# U8 and U16 hold their value in a U32 below 2^w, and m is 2^w - 1.
def Nar.opt(ov: Bool, r: U32) -> Maybe<&2, U32>:
  match ov:
    case True{}:
      None{}
    case False{}:
      Some{r}

def Nar.over(+m: U32, +r: U32) -> Maybe<&2, U32>:
  Nar.opt(U32.is_gt(r, m), r)

def Nar.checked_sub(+a: U32, +b: U32) -> Maybe<&2, U32>:
  Nar.opt(U32.is_lt(a, b), U32.sub(a, b))

def Nar.checked_div(a: U32, +b: U32) -> Maybe<&2, U32>:
  Nar.opt(U32.is_zero(b), U32.div(a, b))

def Nar.checked_mod(a: U32, +b: U32) -> Maybe<&2, U32>:
  Nar.opt(U32.is_zero(b), U32.mod(a, b))

def Nar.sat_sub(lt: Bool, a: U32, b: U32) -> U32:
  match lt:
    case True{}:
      0
    case False{}:
      U32.sub(a, b)

def Nar.saturating_sub(+a: U32, +b: U32) -> U32:
  Nar.sat_sub(U32.is_lt(a, b), a, b)

# Digits of x in radix r, most significant first; fuel f bounds them.
def Nar.show.go(f: Nat, +r: U32, acc: String, z: Bool, +x: U32) -> String:
  match f:
    case 0n:
      acc
    case 1n+g:
      match z:
        case True{}:
          acc
        case False{}:
          +q = {U32.div(x, r) : U32}
          Nar.show.go(g, r, SCon{Radix.digit(U32.mod(x, r)), acc},
            U32.is_zero(q), q)

def Nar.show(r: U32, x: U32) -> String:
  Nar.show.go(32n, Radix.clamp(r), SNil{}, False{}, x)

def Nar.read.dig(ok: Bool, +r: U32, acc: U32, d: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U32.add(U32.mul(acc, r), d)}
    case False{}:
      None{}

# acc * r + d stays at most m exactly when acc <= (m - d) / r.
def Nar.read.step(+r: U32, +m: U32, st: Maybe<&2, U32>, x: U32) ->
  Maybe<&2, U32>:
  match st:
    case None{}:
      None{}
    case Some{acc}:
      +a = {acc : U32}
      +d = {Radix.value(x) : U32}
      Nar.read.dig(Bool.and(U32.is_lt(d, r),
        U32.is_le(a, U32.div(U32.sub(m, d), r))), r, a, d)

def Nar.read.go(s: String, +r: U32, +m: U32, st: Maybe<&2, U32>) ->
  Maybe<&2, U32>:
  match s:
    case SNil{}:
      st
    case SCon{Chr{x}, t}:
      Nar.read.go(t, r, m, Nar.read.step(r, m, st, x))

# Digits in radix r, at most m; no sign.
def Nar.read.u(+r: U32, +m: U32, s: String) -> Maybe<&2, U32>:
  match s:
    case SNil{}:
      None{}
    case SCon{h, t}:
      Nar.read.go(SCon{h, t}, r, m, Some{0})

def Nar.read.split(+r: U32, +m: U32, p: Bool & String) -> Maybe<&2, U32>:
  (neg, t) = p
  match neg:
    case True{}:
      None{}
    case False{}:
      Nar.read.u(r, m, t)

def Nar.read.if(ok: Bool, +r: U32, +m: U32, s: String) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Nar.read.split(r, m, Radix.sign(s))
    case False{}:
      None{}

def Nar.read(+r: U32, +m: U32, s: String) -> Maybe<&2, U32>:
  Nar.read.if(Radix.ok(r), r, m, s)

# I32 holds its two's-complement bits in a U32.
def S32.MIN() -> U32:
  2147483648

def S32.is_neg(x: U32) -> Bool:
  U32.is_ge(x, S32.MIN())

def S32.neg(x: U32) -> U32:
  U32.sub(0, x)

def S32.neg_if(c: Bool, x: U32) -> U32:
  match c:
    case True{}:
      S32.neg(x)
    case False{}:
      x

def S32.abs(+x: U32) -> U32:
  S32.neg_if(S32.is_neg(x), x)

def S32.cmp(a: U32, b: U32) -> Cmp:
  U32.cmp(U32.xor(a, S32.MIN()), U32.xor(b, S32.MIN()))

# x / 0 is 0 and x % 0 is x, as in Base's U32. MIN / -1 wraps to MIN.
def S32.divmod.if(z: Bool, +a: U32, +b: U32) -> U32 & U32:
  match z:
    case True{}:
      (0, a)
    case False{}:
      (S32.neg_if(Bool.xor(S32.is_neg(a), S32.is_neg(b)),
        U32.div(S32.abs(a), S32.abs(b))),
        S32.neg_if(S32.is_neg(a), U32.mod(S32.abs(a), S32.abs(b))))

def S32.fst(p: U32 & U32) -> U32:
  (q, r) = p
  q

def S32.snd(p: U32 & U32) -> U32:
  (q, r) = p
  r

def S32.div(a: U32, +b: U32) -> U32:
  S32.fst(S32.divmod.if(U32.is_zero(b), a, b))

def S32.mod(a: U32, +b: U32) -> U32:
  S32.snd(S32.divmod.if(U32.is_zero(b), a, b))

# True for MIN and -1, the one quotient that overflows.
def S32.min_neg1(a: U32, b: U32) -> Bool:
  Bool.and(U32.is_eq(a, S32.MIN()), U32.is_eq(b, 4294967295))

def S32.div_ov(+a: U32, +b: U32) -> Bool:
  Bool.or(U32.is_zero(b), S32.min_neg1(a, b))

def S32.add_ov.go(a: U32, b: U32, +r: U32) -> Bool & U32:
  (S32.is_neg(U32.and(U32.xor(a, r), U32.xor(b, r))), r)

def S32.add_ov(+a: U32, +b: U32) -> Bool & U32:
  S32.add_ov.go(a, b, U32.add(a, b))

def S32.sub_ov.go(+a: U32, b: U32, +r: U32) -> Bool & U32:
  (S32.is_neg(U32.and(U32.xor(a, b), U32.xor(a, r))), r)

def S32.sub_ov(+a: U32, +b: U32) -> Bool & U32:
  S32.sub_ov.go(a, b, U32.sub(a, b))

def S32.mul_ov.go(+a: U32, +b: U32, +r: U32) -> Bool & U32:
  (Bool.or(Bool.and(Bool.not(U32.is_zero(b)),
    Bool.not(U32.is_eq(S32.div(r, b), a))), S32.min_neg1(a, b)), r)

def S32.mul_ov(+a: U32, +b: U32) -> Bool & U32:
  S32.mul_ov.go(a, b, U32.mul(a, b))

def S32.checked(o: Bool & U32) -> Maybe<&2, U32>:
  (ov, r) = o
  Nar.opt(ov, r)

def S32.checked_div(+a: U32, +b: U32) -> Maybe<&2, U32>:
  Nar.opt(S32.div_ov(a, b), S32.div(a, b))

def S32.checked_mod(+a: U32, +b: U32) -> Maybe<&2, U32>:
  Nar.opt(S32.div_ov(a, b), S32.mod(a, b))

def S32.sat(low: Bool) -> U32:
  match low:
    case True{}:
      S32.MIN()
    case False{}:
      2147483647

def S32.saturate(low: Bool, o: Bool & U32) -> U32:
  (ov, r) = o
  match ov:
    case True{}:
      S32.sat(low)
    case False{}:
      r

# Shifts right are arithmetic: the sign bit fills in from the top.
def S32.shr.if(neg: Bool, x: U32, k: Nat) -> U32:
  match neg:
    case True{}:
      U32.not(U32.shrn(U32.not(x), k))
    case False{}:
      U32.shrn(x, k)

def S32.show.if(neg: Bool, r: U32, x: U32) -> String:
  match neg:
    case True{}:
      SCon{Chr{45}, Nar.show(r, S32.neg(x))}
    case False{}:
      Nar.show(r, x)

def S32.read.neg(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{S32.neg(x)}

def S32.read.split(+r: U32, p: Bool & String) -> Maybe<&2, U32>:
  (neg, t) = p
  match neg:
    case True{}:
      S32.read.neg(Nar.read.u(r, S32.MIN(), t))
    case False{}:
      Nar.read.u(r, 2147483647, t)

def S32.read.if(ok: Bool, +r: U32, s: String) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      S32.read.split(r, Radix.sign(s))
    case False{}:
      None{}

def S32.read(+r: U32, s: String) -> Maybe<&2, U32>:
  S32.read.if(Radix.ok(r), r, s)

def S32.to_nat.if(neg: Bool, x: U32) -> Maybe<&2, Nat>:
  match neg:
    case True{}:
      None{}
    case False{}:
      Some{U32.to_nat(x)}

# r is the radix. Show clamps it into 2..36; read rejects one outside it.
def U32.show_radix(r: U32, x: U32) -> String:
  Nar.show(r, x)

def U32.read_radix(+r: U32, s: String) -> Maybe<&2, U32>:
  Nar.read(r, 4294967295, s)

type U8 is Data:
  U8{data: U32}

def U8.some(m: Maybe<&2, U32>) -> Maybe<&2, U8>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{U8{x}}

def U8.MIN() -> U8:
  U8{0}

def U8.MAX() -> U8:
  U8{255}

def U8.add(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.and(U32.add(x, y), 255)}

def U8.sub(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.and(U32.sub(x, y), 255)}

def U8.mul(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.and(U32.mul(x, y), 255)}

def U8.and(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.and(x, y)}

def U8.or(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.or(x, y)}

def U8.xor(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.xor(x, y)}

def U8.div(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.div(x, y)}

def U8.mod(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.mod(x, y)}

def U8.checked_add(a: U8, b: U8) -> Maybe<&2, U8>:
  match a b:
    case U8{x} U8{y}:
      U8.some(Nar.over(255, U32.add(x, y)))

def U8.checked_sub(a: U8, b: U8) -> Maybe<&2, U8>:
  match a b:
    case U8{x} U8{y}:
      U8.some(Nar.checked_sub(x, y))

def U8.checked_mul(a: U8, b: U8) -> Maybe<&2, U8>:
  match a b:
    case U8{x} U8{y}:
      U8.some(Nar.over(255, U32.mul(x, y)))

def U8.checked_div(a: U8, b: U8) -> Maybe<&2, U8>:
  match a b:
    case U8{x} U8{y}:
      U8.some(Nar.checked_div(x, y))

def U8.checked_mod(a: U8, b: U8) -> Maybe<&2, U8>:
  match a b:
    case U8{x} U8{y}:
      U8.some(Nar.checked_mod(x, y))

def U8.saturating_add(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.min(U32.add(x, y), 255)}

def U8.saturating_sub(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{Nar.saturating_sub(x, y)}

def U8.saturating_mul(a: U8, b: U8) -> U8:
  match a b:
    case U8{x} U8{y}:
      U8{U32.min(U32.mul(x, y), 255)}

def U8.cmp(a: U8, b: U8) -> Cmp:
  match a b:
    case U8{x} U8{y}:
      U32.cmp(x, y)

def U8.is_eq(a: U8, b: U8) -> Bool:
  Cmp.is_eq(U8.cmp(a, b))

def U8.is_lt(a: U8, b: U8) -> Bool:
  Cmp.is_lt(U8.cmp(a, b))

def U8.is_le(a: U8, b: U8) -> Bool:
  Cmp.is_le(U8.cmp(a, b))

def U8.is_gt(a: U8, b: U8) -> Bool:
  Cmp.is_gt(U8.cmp(a, b))

def U8.is_ge(a: U8, b: U8) -> Bool:
  Cmp.is_ge(U8.cmp(a, b))

def U8.is_ne(a: U8, b: U8) -> Bool:
  Bool.not(Cmp.is_eq(U8.cmp(a, b)))

def U8.is_zero(a: U8) -> Bool:
  match a:
    case U8{x}:
      U32.is_zero(x)

def U8.not(a: U8) -> U8:
  match a:
    case U8{x}:
      U8{U32.xor(x, 255)}

def U8.shl(a: U8, k: Nat) -> U8:
  match a:
    case U8{x}:
      U8{U32.and(U32.shln(x, k), 255)}

def U8.shr(a: U8, k: Nat) -> U8:
  match a:
    case U8{x}:
      U8{U32.shrn(x, k)}

def U8.show_radix(r: U32, a: U8) -> String:
  match a:
    case U8{x}:
      Nar.show(r, x)

def U8.show(a: U8) -> String:
  U8.show_radix(10, a)

def U8.read_radix(r: U32, s: String) -> Maybe<&2, U8>:
  U8.some(Nar.read(r, 255, s))

def U8.read(s: String) -> Maybe<&2, U8>:
  U8.read_radix(10, s)

def U8.to_u32(a: U8) -> U32:
  match a:
    case U8{x}:
      x

def U8.from_u32(a: U32) -> U8:
  U8{U32.and(a, 255)}

def U8.to_nat(a: U8) -> Nat:
  match a:
    case U8{x}:
      U32.to_nat(x)

def U8.from_nat(k: Nat) -> U8:
  U8{U32.and(U32.from_nat(k), 255)}

type U16 is Data:
  U16{data: U32}

def U16.some(m: Maybe<&2, U32>) -> Maybe<&2, U16>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{U16{x}}

def U16.MIN() -> U16:
  U16{0}

def U16.MAX() -> U16:
  U16{65535}

def U16.add(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.and(U32.add(x, y), 65535)}

def U16.sub(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.and(U32.sub(x, y), 65535)}

def U16.mul(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.and(U32.mul(x, y), 65535)}

def U16.and(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.and(x, y)}

def U16.or(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.or(x, y)}

def U16.xor(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.xor(x, y)}

def U16.div(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.div(x, y)}

def U16.mod(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.mod(x, y)}

def U16.checked_add(a: U16, b: U16) -> Maybe<&2, U16>:
  match a b:
    case U16{x} U16{y}:
      U16.some(Nar.over(65535, U32.add(x, y)))

def U16.checked_sub(a: U16, b: U16) -> Maybe<&2, U16>:
  match a b:
    case U16{x} U16{y}:
      U16.some(Nar.checked_sub(x, y))

def U16.checked_mul(a: U16, b: U16) -> Maybe<&2, U16>:
  match a b:
    case U16{x} U16{y}:
      U16.some(Nar.over(65535, U32.mul(x, y)))

def U16.checked_div(a: U16, b: U16) -> Maybe<&2, U16>:
  match a b:
    case U16{x} U16{y}:
      U16.some(Nar.checked_div(x, y))

def U16.checked_mod(a: U16, b: U16) -> Maybe<&2, U16>:
  match a b:
    case U16{x} U16{y}:
      U16.some(Nar.checked_mod(x, y))

def U16.saturating_add(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.min(U32.add(x, y), 65535)}

def U16.saturating_sub(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{Nar.saturating_sub(x, y)}

def U16.saturating_mul(a: U16, b: U16) -> U16:
  match a b:
    case U16{x} U16{y}:
      U16{U32.min(U32.mul(x, y), 65535)}

def U16.cmp(a: U16, b: U16) -> Cmp:
  match a b:
    case U16{x} U16{y}:
      U32.cmp(x, y)

def U16.is_eq(a: U16, b: U16) -> Bool:
  Cmp.is_eq(U16.cmp(a, b))

def U16.is_lt(a: U16, b: U16) -> Bool:
  Cmp.is_lt(U16.cmp(a, b))

def U16.is_le(a: U16, b: U16) -> Bool:
  Cmp.is_le(U16.cmp(a, b))

def U16.is_gt(a: U16, b: U16) -> Bool:
  Cmp.is_gt(U16.cmp(a, b))

def U16.is_ge(a: U16, b: U16) -> Bool:
  Cmp.is_ge(U16.cmp(a, b))

def U16.is_ne(a: U16, b: U16) -> Bool:
  Bool.not(Cmp.is_eq(U16.cmp(a, b)))

def U16.is_zero(a: U16) -> Bool:
  match a:
    case U16{x}:
      U32.is_zero(x)

def U16.not(a: U16) -> U16:
  match a:
    case U16{x}:
      U16{U32.xor(x, 65535)}

def U16.shl(a: U16, k: Nat) -> U16:
  match a:
    case U16{x}:
      U16{U32.and(U32.shln(x, k), 65535)}

def U16.shr(a: U16, k: Nat) -> U16:
  match a:
    case U16{x}:
      U16{U32.shrn(x, k)}

def U16.show_radix(r: U32, a: U16) -> String:
  match a:
    case U16{x}:
      Nar.show(r, x)

def U16.show(a: U16) -> String:
  U16.show_radix(10, a)

def U16.read_radix(r: U32, s: String) -> Maybe<&2, U16>:
  U16.some(Nar.read(r, 65535, s))

def U16.read(s: String) -> Maybe<&2, U16>:
  U16.read_radix(10, s)

def U16.to_u32(a: U16) -> U32:
  match a:
    case U16{x}:
      x

def U16.from_u32(a: U32) -> U16:
  U16{U32.and(a, 65535)}

def U16.to_nat(a: U16) -> Nat:
  match a:
    case U16{x}:
      U32.to_nat(x)

def U16.from_nat(k: Nat) -> U16:
  U16{U32.and(U32.from_nat(k), 65535)}

# U64 and I64 hold their 64 bits as two U32 halves: hi * 2^32 + lo.
# s selects the signed (two's-complement) reading of the bits.
type W64 is Data:
  W64{hi: U32, lo: U32}

def W64.bit(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def W64.min(s: Bool) -> W64:
  match s:
    case True{}:
      W64{2147483648, 0}
    case False{}:
      W64{0, 0}

def W64.max(s: Bool) -> W64:
  match s:
    case True{}:
      W64{2147483647, 4294967295}
    case False{}:
      W64{4294967295, 4294967295}

def W64.msb(w: W64) -> Bool:
  match w:
    case W64{hi, lo}:
      U32.is_ge(hi, 2147483648)

def W64.not(w: W64) -> W64:
  match w:
    case W64{hi, lo}:
      W64{U32.not(hi), U32.not(lo)}

def W64.and(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, al} W64{bh, bl}:
      W64{U32.and(ah, bh), U32.and(al, bl)}

def W64.or(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, al} W64{bh, bl}:
      W64{U32.or(ah, bh), U32.or(al, bl)}

def W64.xor(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, al} W64{bh, bl}:
      W64{U32.xor(ah, bh), U32.xor(al, bl)}

def W64.cmp.then(hi: Cmp, lo: Cmp) -> Cmp:
  match hi:
    case LT{}:
      LT{}
    case EQ{}:
      lo
    case GT{}:
      GT{}

def W64.ucmp(a: W64, b: W64) -> Cmp:
  match a b:
    case W64{ah, al} W64{bh, bl}:
      W64.cmp.then(U32.cmp(ah, bh), U32.cmp(al, bl))

def W64.cmp(s: Bool, a: W64, b: W64) -> Cmp:
  match s:
    case True{}:
      W64.ucmp(W64.xor(a, W64.min(True{})), W64.xor(b, W64.min(True{})))
    case False{}:
      W64.ucmp(a, b)

def W64.is_eq(a: W64, b: W64) -> Bool:
  Cmp.is_eq(W64.ucmp(a, b))

def W64.is_zero(w: W64) -> Bool:
  W64.is_eq(w, W64{0, 0})

def W64.add.go(+al: U32, ah: U32, bh: U32, +lo: U32) -> W64:
  W64{U32.add(U32.add(ah, bh), W64.bit(U32.is_lt(lo, al))), lo}

def W64.add(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, +al} W64{bh, bl}:
      W64.add.go(al, ah, bh, U32.add(al, bl))

# a - b is a + not b + 1; the low half carries when it does not borrow.
def W64.sub(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, +al} W64{bh, +bl}:
      W64{U32.add(U32.add(ah, U32.not(bh)), W64.bit(U32.is_ge(al, bl))), U32.sub(al, bl)}

def W64.neg(w: W64) -> W64:
  W64.sub(W64{0, 0}, w)

def W64.neg_if(c: Bool, w: W64) -> W64:
  match c:
    case True{}:
      W64.neg(w)
    case False{}:
      w

def W64.abs(+w: W64) -> W64:
  W64.neg_if(W64.msb(w), w)

# The high half of a * b, from the products of the digits of a and b in base m = 2^16.
def W64.mulhi.top(+m: U32, x1: U32, +y1: U32, x0: U32, +u: U32) -> U32:
  U32.add(U32.add(U32.mul(x1, y1), U32.div(u, m)), U32.div(U32.add(U32.mul(x0, y1), U32.mod(u, m)), m))

def W64.mulhi.go(+m: U32, +x1: U32, +x0: U32, y1: U32, +y0: U32) -> U32:
  W64.mulhi.top(m, x1, y1, x0, U32.add(U32.mul(x1, y0), U32.div(U32.mul(x0, y0), m)))

def W64.mulhi(+a: U32, +b: U32) -> U32:
  W64.mulhi.go(65536, U32.div(a, 65536), U32.mod(a, 65536), U32.div(b, 65536), U32.mod(b, 65536))

def W64.mul(a: W64, b: W64) -> W64:
  match a b:
    case W64{ah, +al} W64{bh, +bl}:
      W64{U32.add(W64.mulhi(al, bl), U32.add(U32.mul(ah, bl), U32.mul(al, bh))), U32.mul(al, bl)}

# w * 2 + c.
def W64.shl.put(c: Bool, w: W64) -> W64:
  match w:
    case W64{hi, +lo}:
      W64{U32.or(U32.shl(hi), W64.bit(U32.is_ge(lo, 2147483648))), U32.or(U32.shl(lo), W64.bit(c))}

def W64.shl(k: Nat, w: W64) -> W64:
  match k:
    case 0n:
      w
    case 1n+j:
      W64.shl(j, W64.shl.put(False{}, w))

def W64.top(b: Bool) -> U32:
  match b:
    case True{}:
      2147483648
    case False{}:
      0

def W64.odd(x: U32) -> Bool:
  U32.is_eq(U32.and(x, 1), 1)

# w / 2, with c as the new top bit.
def W64.shr.put(c: Bool, w: W64) -> W64:
  match w:
    case W64{+hi, lo}:
      W64{U32.or(U32.shr(hi), W64.top(c)), U32.or(U32.shr(lo), W64.top(W64.odd(hi)))}

# Signed shifts right are arithmetic: the sign bit fills in from the top.
def W64.shr(+s: Bool, k: Nat, w: W64) -> W64:
  match k:
    case 0n:
      w
    case 1n+j:
      +v = {w : W64}
      W64.shr(s, j, W64.shr.put(Bool.and(s, W64.msb(v)), v))

def W64.divmod.fin(g: Bool, q: W64, +s: W64, b: W64) -> W64 & W64:
  match g:
    case True{}:
      (W64.shl.put(True{}, q), W64.sub(s, b))
    case False{}:
      (W64.shl.put(False{}, q), s)

def W64.divmod.shl(t: Bool, q: W64, +s: W64, +b: W64) -> W64 & W64:
  W64.divmod.fin(Bool.or(t, Cmp.is_ge(W64.ucmp(s, b))), q, s, b)

def W64.divmod.rec(d: Bool, +b: W64, qr: W64 & W64) -> W64 & W64:
  (q, +r) = qr
  W64.divmod.shl(W64.msb(r), q, W64.shl.put(d, r), b)

def W64.low(w: W64) -> Bool:
  match w:
    case W64{hi, lo}:
      W64.odd(lo)

# Keep the pending bits in one reversed word instead of a call frame per bit.
def W64.consume(n: Nat, +src: W64, +b: W64, qr: W64 & W64) -> W64 & W64:
  match n:
    case 0n: qr
    case 1n+p: W64.consume(p, W64.shr.put(False{}, src), b, W64.divmod.rec(W64.low(src), b, qr))

def W64.collect(k: Nat, +wide: Bool, +a: W64, +b: W64, rev: W64, n: Nat) -> W64 & W64:
  match k:
    case 0n:
      W64.consume(n, rev, b, (W64{0, 0}, Bool.pick(W64, wide, a, W64{0, 0})))
    case 1n+p:
      W64.collect(p, wide, W64.shr.put(False{}, a), b, W64.shl.put(W64.low(a), rev), 1n+n)

def W64.bits(k: Nat, wide: Bool, a: W64, b: W64) -> W64 & W64:
  W64.collect(Nat.min(k, 64n), wide, a, b, W64{0, 0}, 0n)

# Long division of the low k bits of a, one bit per step from the top.
def W64.udivmod(k: Nat, a: W64, b: W64) -> W64 & W64:
  W64.bits(k, False{}, a, b)

# Divide by a nonzero 32-bit word. Bring down the low half in two
# base-65536 digits: (remainder * base + digit) fits in a native 48-bit Nat.
def W64.digits(+h: U32, +l: U32, +d: U32, +m: U32) -> W64 & W64:
  +b = U32.to_nat(d)
  +k = U32.to_nat(m)
  +x = Nat.add(Nat.mul(U32.to_nat(U32.mod(h, d)), k), U32.to_nat(U32.div(l, m)))
  +y = Nat.add(Nat.mul(Nat.mod(x, b), k), U32.to_nat(U32.mod(l, m)))
  (W64{U32.div(h, d), U32.from_nat(Nat.add(Nat.mul(Nat.div(x, b), k), Nat.div(y, b)))},
   W64{0, U32.from_nat(Nat.mod(y, b))})

def W64.short(small: Bool, m: U32, h: U32, +l: U32, +d: U32) -> W64 & W64:
  match small:
    case True{}:
      (W64{0, U32.div(l, d)}, W64{0, U32.mod(l, d)})
    case False{}:
      W64.digits(h, l, d, m)

def W64.route(short: Bool, zero: Bool, m: U32, +h: U32, l: U32, bh: U32, d: U32) -> W64 & W64:
  match short zero:
    case True{} False{}:
      W64.short(U32.is_eq(h, 0), m, h, l, d)
    case False{} _:
      W64.bits(32n, True{}, W64{h, l}, W64{bh, d})
    case True{} True{}:
      W64.udivmod(64n, W64{h, l}, W64{bh, d})

def W64.quotrem(a: W64, b: W64) -> W64 & W64:
  match a b:
    case W64{h, l} W64{+bh, +d}:
      W64.route(U32.is_eq(bh, 0), U32.is_eq(d, 0), 65536, h, l, bh, d)

def W64.sdivmod.fix(+na: Bool, nb: Bool, qr: W64 & W64) -> W64 & W64:
  (q, r) = qr
  (W64.neg_if(Bool.xor(na, nb), q), W64.neg_if(na, r))

# x / 0 is 0 and x % 0 is x, as in Base's U32. MIN / -1 wraps to MIN.
def W64.divmod.if(z: Bool, s: Bool, +a: W64, +b: W64) -> W64 & W64:
  match z:
    case True{}:
      (W64{0, 0}, a)
    case False{}:
      match s:
        case True{}:
          W64.sdivmod.fix(W64.msb(a), W64.msb(b), W64.quotrem(W64.abs(a), W64.abs(b)))
        case False{}:
          W64.quotrem(a, b)

def W64.divmod(s: Bool, a: W64, +b: W64) -> W64 & W64:
  W64.divmod.if(W64.is_zero(b), s, a, b)

def W64.fst(p: W64 & W64) -> W64:
  (q, r) = p
  q

def W64.snd(p: W64 & W64) -> W64:
  (q, r) = p
  r

def W64.div(s: Bool, a: W64, b: W64) -> W64:
  W64.fst(W64.divmod(s, a, b))

def W64.mod(s: Bool, a: W64, b: W64) -> W64:
  W64.snd(W64.divmod(s, a, b))

# True for signed MIN and -1, the one quotient that overflows.
def W64.min_neg1(s: Bool, a: W64, b: W64) -> Bool:
  match s:
    case True{}:
      Bool.and(W64.is_eq(a, W64.min(True{})), W64.is_eq(b, W64.max(False{})))
    case False{}:
      False{}

def W64.div_ov(s: Bool, a: W64, +b: W64) -> Bool:
  Bool.or(W64.is_zero(b), W64.min_neg1(s, a, b))

def W64.add_ov.go(s: Bool, a: W64, b: W64, +r: W64) -> Bool & W64:
  match s:
    case True{}:
      (W64.msb(W64.and(W64.xor(a, r), W64.xor(b, r))), r)
    case False{}:
      (Cmp.is_lt(W64.ucmp(r, a)), r)

def W64.add_ov(s: Bool, +a: W64, +b: W64) -> Bool & W64:
  W64.add_ov.go(s, a, b, W64.add(a, b))

def W64.sub_ov.go(s: Bool, +a: W64, b: W64, +r: W64) -> Bool & W64:
  match s:
    case True{}:
      (W64.msb(W64.and(W64.xor(a, b), W64.xor(a, r))), r)
    case False{}:
      (Cmp.is_lt(W64.ucmp(a, b)), r)

def W64.sub_ov(s: Bool, +a: W64, +b: W64) -> Bool & W64:
  W64.sub_ov.go(s, a, b, W64.sub(a, b))

# Does x * y + h reach 2^32?
def W64.mul_ov.part(+x: U32, +y: U32, +h: U32) -> Bool:
  Bool.or(Bool.not(U32.is_eq(W64.mulhi(x, y), 0)), U32.is_lt(U32.add(h, U32.mul(x, y)), h))

def W64.mul_ov.high(az: Bool, bz: Bool, +ah: U32, +al: U32, +bh: U32, +bl: U32) -> Bool:
  match az bz:
    case True{} True{}:
      False{}
    case True{} False{}:
      W64.mul_ov.part(al, bh, W64.mulhi(al, bl))
    case False{} True{}:
      W64.mul_ov.part(ah, bl, W64.mulhi(al, bl))
    case False{} False{}:
      True{}

def W64.mul_ov.u(a: W64, b: W64) -> Bool:
  match a b:
    case W64{+ah, +al} W64{+bh, +bl}:
      W64.mul_ov.high(U32.is_eq(ah, 0), U32.is_eq(bh, 0), ah, al, bh, bl)

def W64.mul_ov.go(s: Bool, +a: W64, +b: W64, +r: W64) -> Bool & W64:
  match s:
    case True{}:
      (Bool.or(Bool.and(Bool.not(W64.is_zero(b)), Bool.not(W64.is_eq(W64.div(True{}, r, b), a))),
        W64.min_neg1(True{}, a, b)), r)
    case False{}:
      (W64.mul_ov.u(a, b), r)

def W64.mul_ov(s: Bool, +a: W64, +b: W64) -> Bool & W64:
  W64.mul_ov.go(s, a, b, W64.mul(a, b))

def W64.checked(o: Bool & W64) -> Maybe<&2, W64>:
  (ov, r) = o
  match ov:
    case True{}:
      None{}
    case False{}:
      Some{r}

def W64.checked_div(+s: Bool, +a: W64, +b: W64) -> Maybe<&2, W64>:
  W64.checked((W64.div_ov(s, a, b), W64.div(s, a, b)))

def W64.checked_mod(+s: Bool, +a: W64, +b: W64) -> Maybe<&2, W64>:
  W64.checked((W64.div_ov(s, a, b), W64.mod(s, a, b)))

def W64.sat(low: Bool, s: Bool) -> W64:
  match low:
    case True{}:
      W64.min(s)
    case False{}:
      W64.max(s)

def W64.saturate(s: Bool, low: Bool, o: Bool & W64) -> W64:
  (ov, r) = o
  match ov:
    case True{}:
      W64.sat(low, s)
    case False{}:
      r

def W64.saturating_add(+s: Bool, +a: W64, b: W64) -> W64:
  W64.saturate(s, Bool.and(s, W64.msb(a)), W64.add_ov(s, a, b))

def W64.saturating_sub(+s: Bool, +a: W64, b: W64) -> W64:
  W64.saturate(s, Bool.or(Bool.not(s), W64.msb(a)), W64.sub_ov(s, a, b))

def W64.saturating_mul(+s: Bool, +a: W64, +b: W64) -> W64:
  W64.saturate(s, Bool.and(s, Bool.xor(W64.msb(a), W64.msb(b))), W64.mul_ov(s, a, b))

# n * 2^k.
def W64.scale(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+j:
      Nat.double(W64.scale(j, n))

def W64.to_nat(w: W64) -> Nat:
  match w:
    case W64{hi, lo}:
      Nat.add(U32.to_nat(lo), W64.scale(32n, U32.to_nat(hi)))

def W64.halve(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+j:
      W64.halve(j, Nat.div(n, 2n))

# n mod 2^64.
def W64.from_nat(+n: Nat) -> W64:
  W64{U32.from_nat(W64.halve(32n, n)), U32.from_nat(n)}

def W64.to_nat.s(neg: Bool, w: W64) -> Maybe<&2, Nat>:
  match neg:
    case True{}:
      None{}
    case False{}:
      Some{W64.to_nat(w)}

def W64.to_u32(w: W64) -> U32:
  match w:
    case W64{hi, lo}:
      lo

# z is set once the value left to print is zero; fuel f bounds the digits.
def W64.show.go(f: Nat, +b: W64, acc: String, z: Bool, qr: W64 & W64) -> String:
  match f:
    case 0n:
      acc
    case 1n+g:
      match z:
        case True{}:
          acc
        case False{}:
          (+q, r) = qr
          W64.show.go(g, b, SCon{Radix.digit(U32.from_nat(W64.to_nat(r))), acc},
            W64.is_zero(q), W64.quotrem(q, b))

def W64.show.u(+b: W64, w: W64) -> String:
  W64.show.go(64n, b, SNil{}, False{}, W64.quotrem(w, b))

def W64.show.if(neg: Bool, +b: W64, w: W64) -> String:
  match neg:
    case True{}:
      SCon{Chr{45}, W64.show.u(b, W64.neg(w))}
    case False{}:
      W64.show.u(b, w)

def W64.show(s: Bool, r: U32, +w: W64) -> String:
  match s:
    case True{}:
      W64.show.if(W64.msb(w), W64{0, Radix.clamp(r)}, w)
    case False{}:
      W64.show.u(W64{0, Radix.clamp(r)}, w)

def W64.read.add(d: W64, o: Bool & W64) -> Maybe<&2, W64>:
  (ov, m) = o
  match ov:
    case True{}:
      None{}
    case False{}:
      W64.checked(W64.add_ov(False{}, m, d))

def W64.read.dig(ok: Bool, +b: W64, acc: W64, d: U32) -> Maybe<&2, W64>:
  match ok:
    case True{}:
      W64.read.add(W64{0, d}, W64.mul_ov(False{}, acc, b))
    case False{}:
      None{}

def W64.read.step(+b: W64, +r: U32, st: Maybe<&2, W64>, x: U32) -> Maybe<&2, W64>:
  match st:
    case None{}:
      None{}
    case Some{acc}:
      +d = {Radix.value(x) : U32}
      W64.read.dig(U32.is_lt(d, r), b, acc, d)

def W64.read.go(s: String, +b: W64, +r: U32, st: Maybe<&2, W64>) -> Maybe<&2, W64>:
  match s:
    case SNil{}:
      st
    case SCon{Chr{x}, t}:
      W64.read.go(t, b, r, W64.read.step(b, r, st, x))

def W64.read.u(+b: W64, +r: U32, s: String) -> Maybe<&2, W64>:
  match s:
    case SNil{}:
      None{}
    case SCon{h, t}:
      W64.read.go(SCon{h, t}, b, r, Some{W64{0, 0}})

def W64.read.fit(bad: Bool, w: W64) -> Maybe<&2, W64>:
  match bad:
    case True{}:
      None{}
    case False{}:
      Some{w}

def W64.read.pos(m: Maybe<&2, W64>) -> Maybe<&2, W64>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      +v = {w : W64}
      W64.read.fit(W64.msb(v), v)

def W64.read.neg(m: Maybe<&2, W64>) -> Maybe<&2, W64>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      +v = {w : W64}
      W64.read.fit(Cmp.is_gt(W64.ucmp(v, W64.min(True{}))), W64.neg(v))

def W64.read.sign(s: Bool, neg: Bool, +b: W64, +r: U32, t: String) -> Maybe<&2, W64>:
  match s:
    case True{}:
      match neg:
        case True{}:
          W64.read.neg(W64.read.u(b, r, t))
        case False{}:
          W64.read.pos(W64.read.u(b, r, t))
    case False{}:
      match neg:
        case True{}:
          None{}
        case False{}:
          W64.read.u(b, r, t)

def W64.read.split(s: Bool, +r: U32, p: Bool & String) -> Maybe<&2, W64>:
  (neg, t) = p
  W64.read.sign(s, neg, W64{0, r}, r, t)

def W64.read.if(ok: Bool, s: Bool, +r: U32, str: String) -> Maybe<&2, W64>:
  match ok:
    case True{}:
      W64.read.split(s, r, Radix.sign(str))
    case False{}:
      None{}

def W64.read(s: Bool, +r: U32, str: String) -> Maybe<&2, W64>:
  W64.read.if(Radix.ok(r), s, r, str)

type U64 is Data:
  U64{data: W64}

def U64.some(m: Maybe<&2, W64>) -> Maybe<&2, U64>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{U64{x}}

def U64.MIN() -> U64:
  U64{W64.min(False{})}

def U64.MAX() -> U64:
  U64{W64.max(False{})}

def U64.add(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.add(x, y)}

def U64.sub(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.sub(x, y)}

def U64.mul(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.mul(x, y)}

def U64.and(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.and(x, y)}

def U64.or(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.or(x, y)}

def U64.xor(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.xor(x, y)}

def U64.div(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.div(False{}, x, y)}

def U64.mod(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.mod(False{}, x, y)}

def U64.checked_add(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(W64.checked(W64.add_ov(False{}, x, y)))

def U64.checked_sub(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(W64.checked(W64.sub_ov(False{}, x, y)))

def U64.checked_mul(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(W64.checked(W64.mul_ov(False{}, x, y)))

def U64.checked_div(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(W64.checked_div(False{}, x, y))

def U64.checked_mod(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(W64.checked_mod(False{}, x, y))

def U64.saturating_add(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.saturating_add(False{}, x, y)}

def U64.saturating_sub(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.saturating_sub(False{}, x, y)}

def U64.saturating_mul(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{W64.saturating_mul(False{}, x, y)}

def U64.cmp(a: U64, b: U64) -> Cmp:
  match a b:
    case U64{x} U64{y}:
      W64.cmp(False{}, x, y)

def U64.is_eq(a: U64, b: U64) -> Bool:
  Cmp.is_eq(U64.cmp(a, b))

def U64.is_lt(a: U64, b: U64) -> Bool:
  Cmp.is_lt(U64.cmp(a, b))

def U64.is_le(a: U64, b: U64) -> Bool:
  Cmp.is_le(U64.cmp(a, b))

def U64.is_gt(a: U64, b: U64) -> Bool:
  Cmp.is_gt(U64.cmp(a, b))

def U64.is_ge(a: U64, b: U64) -> Bool:
  Cmp.is_ge(U64.cmp(a, b))

def U64.is_ne(a: U64, b: U64) -> Bool:
  Bool.not(Cmp.is_eq(U64.cmp(a, b)))

def U64.is_zero(a: U64) -> Bool:
  match a:
    case U64{x}:
      W64.is_zero(x)

def U64.not(a: U64) -> U64:
  match a:
    case U64{x}:
      U64{W64.not(x)}

def U64.shl(a: U64, k: Nat) -> U64:
  match a:
    case U64{x}:
      U64{W64.shl(k, x)}

def U64.shr(a: U64, k: Nat) -> U64:
  match a:
    case U64{x}:
      U64{W64.shr(False{}, k, x)}

def U64.show_radix(r: U32, a: U64) -> String:
  match a:
    case U64{x}:
      W64.show(False{}, r, x)

def U64.show(a: U64) -> String:
  U64.show_radix(10, a)

def U64.read_radix(r: U32, s: String) -> Maybe<&2, U64>:
  U64.some(W64.read(False{}, r, s))

def U64.read(s: String) -> Maybe<&2, U64>:
  U64.read_radix(10, s)

def U64.to_u32(a: U64) -> U32:
  match a:
    case U64{x}:
      W64.to_u32(x)

def U64.from_u32(a: U32) -> U64:
  U64{W64{0, a}}

# A native build stops on a Nat past 2^48 - 1, so large U64 values have no native Nat.
def U64.to_nat(a: U64) -> Nat:
  match a:
    case U64{x}:
      W64.to_nat(x)

def U64.from_nat(k: Nat) -> U64:
  U64{W64.from_nat(k)}

type I32 is Data:
  I32{data: U32}

def I32.some(m: Maybe<&2, U32>) -> Maybe<&2, I32>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{I32{x}}

def I32.MIN() -> I32:
  I32{S32.MIN()}

def I32.MAX() -> I32:
  I32{2147483647}

def I32.add(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.add(x, y)}

def I32.sub(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.sub(x, y)}

def I32.mul(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.mul(x, y)}

def I32.and(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.and(x, y)}

def I32.or(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.or(x, y)}

def I32.xor(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{U32.xor(x, y)}

def I32.div(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{S32.div(x, y)}

def I32.mod(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      I32{S32.mod(x, y)}

def I32.checked_add(a: I32, b: I32) -> Maybe<&2, I32>:
  match a b:
    case I32{x} I32{y}:
      I32.some(S32.checked(S32.add_ov(x, y)))

def I32.checked_sub(a: I32, b: I32) -> Maybe<&2, I32>:
  match a b:
    case I32{x} I32{y}:
      I32.some(S32.checked(S32.sub_ov(x, y)))

def I32.checked_mul(a: I32, b: I32) -> Maybe<&2, I32>:
  match a b:
    case I32{x} I32{y}:
      I32.some(S32.checked(S32.mul_ov(x, y)))

def I32.checked_div(a: I32, b: I32) -> Maybe<&2, I32>:
  match a b:
    case I32{x} I32{y}:
      I32.some(S32.checked_div(x, y))

def I32.checked_mod(a: I32, b: I32) -> Maybe<&2, I32>:
  match a b:
    case I32{x} I32{y}:
      I32.some(S32.checked_mod(x, y))

def I32.cmp(a: I32, b: I32) -> Cmp:
  match a b:
    case I32{x} I32{y}:
      S32.cmp(x, y)

def I32.saturating_add(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      +v = {x : U32}
      I32{S32.saturate(S32.is_neg(v), S32.add_ov(v, y))}

def I32.saturating_sub(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      +v = {x : U32}
      I32{S32.saturate(S32.is_neg(v), S32.sub_ov(v, y))}

def I32.saturating_mul(a: I32, b: I32) -> I32:
  match a b:
    case I32{x} I32{y}:
      +v = {x : U32}
      +w = {y : U32}
      I32{S32.saturate(Bool.xor(S32.is_neg(v), S32.is_neg(w)), S32.mul_ov(v, w))}

def I32.is_eq(a: I32, b: I32) -> Bool:
  Cmp.is_eq(I32.cmp(a, b))

def I32.is_lt(a: I32, b: I32) -> Bool:
  Cmp.is_lt(I32.cmp(a, b))

def I32.is_le(a: I32, b: I32) -> Bool:
  Cmp.is_le(I32.cmp(a, b))

def I32.is_gt(a: I32, b: I32) -> Bool:
  Cmp.is_gt(I32.cmp(a, b))

def I32.is_ge(a: I32, b: I32) -> Bool:
  Cmp.is_ge(I32.cmp(a, b))

def I32.is_ne(a: I32, b: I32) -> Bool:
  Bool.not(Cmp.is_eq(I32.cmp(a, b)))

def I32.is_zero(a: I32) -> Bool:
  match a:
    case I32{x}:
      U32.is_zero(x)

def I32.not(a: I32) -> I32:
  match a:
    case I32{x}:
      I32{U32.not(x)}

def I32.shl(a: I32, k: Nat) -> I32:
  match a:
    case I32{x}:
      I32{U32.shln(x, k)}

def I32.shr(a: I32, k: Nat) -> I32:
  match a:
    case I32{x}:
      +v = {x : U32}
      I32{S32.shr.if(S32.is_neg(v), v, k)}

def I32.neg(a: I32) -> I32:
  match a:
    case I32{x}:
      I32{S32.neg(x)}

def I32.abs(a: I32) -> I32:
  match a:
    case I32{x}:
      I32{S32.abs(x)}

def I32.is_neg(a: I32) -> Bool:
  match a:
    case I32{x}:
      S32.is_neg(x)

def I32.show_radix(r: U32, a: I32) -> String:
  match a:
    case I32{x}:
      +v = {x : U32}
      S32.show.if(S32.is_neg(v), r, v)

def I32.show(a: I32) -> String:
  I32.show_radix(10, a)

def I32.read_radix(r: U32, s: String) -> Maybe<&2, I32>:
  I32.some(S32.read(r, s))

def I32.read(s: String) -> Maybe<&2, I32>:
  I32.read_radix(10, s)

def I32.to_u32(a: I32) -> U32:
  match a:
    case I32{x}:
      x

def I32.from_u32(a: U32) -> I32:
  I32{a}

def I32.to_nat(a: I32) -> Maybe<&2, Nat>:
  match a:
    case I32{x}:
      +v = {x : U32}
      S32.to_nat.if(S32.is_neg(v), v)

def I32.from_nat(k: Nat) -> I32:
  I32{U32.from_nat(k)}

type I64 is Data:
  I64{data: W64}

def I64.some(m: Maybe<&2, W64>) -> Maybe<&2, I64>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{I64{x}}

def I64.MIN() -> I64:
  I64{W64.min(True{})}

def I64.MAX() -> I64:
  I64{W64.max(True{})}

def I64.add(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.add(x, y)}

def I64.sub(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.sub(x, y)}

def I64.mul(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.mul(x, y)}

def I64.and(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.and(x, y)}

def I64.or(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.or(x, y)}

def I64.xor(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.xor(x, y)}

def I64.div(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.div(True{}, x, y)}

def I64.mod(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.mod(True{}, x, y)}

def I64.checked_add(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(W64.checked(W64.add_ov(True{}, x, y)))

def I64.checked_sub(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(W64.checked(W64.sub_ov(True{}, x, y)))

def I64.checked_mul(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(W64.checked(W64.mul_ov(True{}, x, y)))

def I64.checked_div(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(W64.checked_div(True{}, x, y))

def I64.checked_mod(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(W64.checked_mod(True{}, x, y))

def I64.saturating_add(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.saturating_add(True{}, x, y)}

def I64.saturating_sub(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.saturating_sub(True{}, x, y)}

def I64.saturating_mul(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{W64.saturating_mul(True{}, x, y)}

def I64.cmp(a: I64, b: I64) -> Cmp:
  match a b:
    case I64{x} I64{y}:
      W64.cmp(True{}, x, y)

def I64.is_eq(a: I64, b: I64) -> Bool:
  Cmp.is_eq(I64.cmp(a, b))

def I64.is_lt(a: I64, b: I64) -> Bool:
  Cmp.is_lt(I64.cmp(a, b))

def I64.is_le(a: I64, b: I64) -> Bool:
  Cmp.is_le(I64.cmp(a, b))

def I64.is_gt(a: I64, b: I64) -> Bool:
  Cmp.is_gt(I64.cmp(a, b))

def I64.is_ge(a: I64, b: I64) -> Bool:
  Cmp.is_ge(I64.cmp(a, b))

def I64.is_ne(a: I64, b: I64) -> Bool:
  Bool.not(Cmp.is_eq(I64.cmp(a, b)))

def I64.is_zero(a: I64) -> Bool:
  match a:
    case I64{x}:
      W64.is_zero(x)

def I64.not(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{W64.not(x)}

def I64.shl(a: I64, k: Nat) -> I64:
  match a:
    case I64{x}:
      I64{W64.shl(k, x)}

def I64.shr(a: I64, k: Nat) -> I64:
  match a:
    case I64{x}:
      I64{W64.shr(True{}, k, x)}

def I64.neg(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{W64.neg(x)}

def I64.abs(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{W64.abs(x)}

def I64.is_neg(a: I64) -> Bool:
  match a:
    case I64{x}:
      W64.msb(x)

def I64.show_radix(r: U32, a: I64) -> String:
  match a:
    case I64{x}:
      W64.show(True{}, r, x)

def I64.show(a: I64) -> String:
  I64.show_radix(10, a)

def I64.read_radix(r: U32, s: String) -> Maybe<&2, I64>:
  I64.some(W64.read(True{}, r, s))

def I64.read(s: String) -> Maybe<&2, I64>:
  I64.read_radix(10, s)

def I64.to_u32(a: I64) -> U32:
  match a:
    case I64{x}:
      W64.to_u32(x)

def I64.from_u32(a: U32) -> I64:
  I64{W64{0, a}}

def I64.to_nat(a: I64) -> Maybe<&2, Nat>:
  match a:
    case I64{+x}:
      W64.to_nat.s(W64.msb(x), x)

def I64.from_nat(k: Nat) -> I64:
  I64{W64.from_nat(k)}

# The same value, sign-extended.
def I64.from_i32(a: I32) -> I64:
  match a:
    case I32{x}:
      +v = {x : U32}
      I64{W64{Bool.pick(U32, S32.is_neg(v), 4294967295, 0), v}}
