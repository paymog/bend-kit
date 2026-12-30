# Text formatting: a string builder, format, padding, and shortest F32 printing.
import Base

# A builder holds its chunks newest first, so add is O(1) and build joins once.
type Builder is Data:
  Builder{rev: List<&2, String>}

def Builder.new() -> Builder:
  Builder{Nil{}}

def Builder.add(b: Builder, s: String) -> Builder:
  match b:
    case Builder{r}:
      Builder{s <> r}

def Builder.build(b: Builder) -> String:
  match b:
    case Builder{r}:
      String.concat(List.reverse(&2, String, r))

def Fmt.fill(n: Nat, +c: Char) -> String:
  String.repeat(SCon{c, SNil{}}, n)

# Pads s with c to w chars; a string at least w long stays as is.
def Fmt.pad_left(+s: String, w: Nat, +c: Char) -> String:
  String.append(Fmt.fill(Nat.sub(w, String.length(s)), c), s)

def Fmt.pad_right(+s: String, w: Nat, +c: Char) -> String:
  String.append(s, Fmt.fill(Nat.sub(w, String.length(s)), c))

def Fmt.center.go(+pad: Nat, s: String, +c: Char) -> String:
  +l = {Nat.div(pad, 2n) : Nat}
  Fmt.fill(l, c) ++ s ++ Fmt.fill(Nat.sub(pad, l), c)

# The odd pad char goes on the right.
def Fmt.center(+s: String, w: Nat, +c: Char) -> String:
  Fmt.center.go(Nat.sub(w, String.length(s)), s, c)

type Tok is Data:
  TChr{c: Char}
  THole{}
  TEnd{}

def Fmt.next.open.if(esc: Bool, hole: Bool, c: Char, u: String) ->
  Tok & String:
  match esc:
    case True{}:
      (TChr{'{'}, u)
    case False{}:
      match hole:
        case True{}:
          (THole{}, u)
        case False{}:
          (TChr{'{'}, SCon{c, u})

def Fmt.next.open(t: String) -> Tok & String:
  match t:
    case SNil{}:
      (TChr{'{'}, SNil{})
    case SCon{Chr{y}, u}:
      +c = {y : U32}
      Fmt.next.open.if(U32.is_eq(c, 123), U32.is_eq(c, 125), Chr{c}, u)

def Fmt.next.close.if(esc: Bool, c: Char, u: String) -> Tok & String:
  match esc:
    case True{}:
      (TChr{'}'}, u)
    case False{}:
      (TChr{'}'}, SCon{c, u})

def Fmt.next.close(t: String) -> Tok & String:
  match t:
    case SNil{}:
      (TChr{'}'}, SNil{})
    case SCon{Chr{y}, u}:
      +c = {y : U32}
      Fmt.next.close.if(U32.is_eq(c, 125), Chr{c}, u)

def Fmt.next.pick(open: Bool, close: Bool, c: Char, t: String) -> Tok & String:
  match open:
    case True{}:
      Fmt.next.open(t)
    case False{}:
      match close:
        case True{}:
          Fmt.next.close(t)
        case False{}:
          (TChr{c}, t)

def Fmt.next(s: String) -> Tok & String:
  match s:
    case SNil{}:
      (TEnd{}, SNil{})
    case SCon{Chr{x}, t}:
      +c = {x : U32}
      Fmt.next.pick(U32.is_eq(c, 123), U32.is_eq(c, 125), Chr{c}, t)

# Each token eats at least one char, so fuel f is the template length.
def Fmt.format.go(f: Nat, p: Tok & String, args: List<&2, String>) -> String:
  match f:
    case 0n:
      SNil{}
    case 1n+g:
      (tok, rest) = p
      match tok:
        case TEnd{}:
          SNil{}
        case TChr{c}:
          SCon{c, Fmt.format.go(g, Fmt.next(rest), args)}
        case THole{}:
          match args:
            case Nil{}:
              "{}" ++ Fmt.format.go(g, Fmt.next(rest), Nil{})
            case Con{a, more}:
              a ++ Fmt.format.go(g, Fmt.next(rest), more)

# "{}" takes the next argument, "{{" and "}}" print one brace, and a "{}"
# past the last argument prints as is.
def Fmt.format(+tpl: String, args: List<&2, String>) -> String:
  Fmt.format.go(String.length(tpl), Fmt.next(tpl), args)

# Schubfach: scale the two rounding boundaries and the value into an
# interval at least one and less than ten decimal units wide.
# For i = k + 45, l = floor(log2(10^-k)), store ceil(10^-k * 2^(74-l))
# in five 15-bit words, low first, and 150-l. Here -45 <= k <= 31.
type Scale is Data:
  Scale{a: U32, b: U32, c: U32, d: U32, e: U32}

def Short.scale(i: U32) -> Scale & U32:
  match i:
    case 0: (Scale{24301, 20280, 17244, 28640, 22958}, 1)
    case 1: (Scale{32548, 9670, 20349, 3251, 18367}, 4)
    case 2: (Scale{19308, 15473, 6344, 11756, 29387}, 8)
    case 3: (Scale{28554, 12378, 24736, 29065, 23509}, 11)
    case 4: (Scale{29397, 29563, 6681, 29806, 18807}, 14)
    case 5: (Scale{27374, 21087, 17244, 21475, 30092}, 18)
    case 6: (Scale{2238, 3763, 7242, 4073, 24074}, 21)
    case 7: (Scale{8344, 22671, 5793, 9812, 19259}, 24)
    case 8: (Scale{244, 3506, 22377, 28806, 30814}, 28)
    case 9: (Scale{6748, 29019, 31008, 29598, 24651}, 31)
    case 10: (Scale{25059, 16661, 18253, 17125, 19721}, 34)
    case 11: (Scale{13881, 444, 22652, 14293, 31554}, 38)
    case 12: (Scale{11105, 20016, 18121, 17988, 25243}, 41)
    case 13: (Scale{28545, 2905, 1390, 27498, 20194}, 44)
    case 14: (Scale{12904, 4649, 2224, 24336, 32311}, 48)
    case 15: (Scale{29984, 29933, 8332, 12915, 25849}, 51)
    case 16: (Scale{10880, 4286, 26327, 16885, 20679}, 54)
    case 17: (Scale{8704, 16536, 7954, 20062, 16543}, 57)
    case 18: (Scale{20480, 243, 32388, 25545, 26469}, 61)
    case 19: (Scale{16384, 6748, 12803, 26990, 21175}, 64)
    case 20: (Scale{0, 18506, 10242, 21592, 16940}, 67)
    case 21: (Scale{0, 23056, 22941, 1779, 27105}, 71)
    case 22: (Scale{0, 31552, 24906, 1423, 21684}, 74)
    case 23: (Scale{0, 18688, 19925, 7692, 17347}, 77)
    case 24: (Scale{0, 10240, 25327, 18861, 27755}, 81)
    case 25: (Scale{0, 8192, 13708, 15089, 22204}, 84)
    case 26: (Scale{0, 0, 4413, 18625, 17763}, 87)
    case 27: (Scale{0, 0, 20168, 23246, 28421}, 91)
    case 28: (Scale{0, 0, 22688, 12043, 22737}, 94)
    case 29: (Scale{0, 0, 24704, 29295, 18189}, 97)
    case 30: (Scale{0, 0, 13312, 27212, 29103}, 101)
    case 31: (Scale{0, 0, 4096, 2109, 23283}, 104)
    case 32: (Scale{0, 0, 16384, 14794, 18626}, 107)
    case 33: (Scale{0, 0, 0, 10564, 29802}, 111)
    case 34: (Scale{0, 0, 0, 28112, 23841}, 114)
    case 35: (Scale{0, 0, 0, 15936, 19073}, 117)
    case 36: (Scale{0, 0, 0, 18944, 30517}, 121)
    case 37: (Scale{0, 0, 0, 2048, 24414}, 124)
    case 38: (Scale{0, 0, 0, 8192, 19531}, 127)
    case 39: (Scale{0, 0, 0, 0, 31250}, 131)
    case 40: (Scale{0, 0, 0, 0, 25000}, 134)
    case 41: (Scale{0, 0, 0, 0, 20000}, 137)
    case 42: (Scale{0, 0, 0, 0, 32000}, 141)
    case 43: (Scale{0, 0, 0, 0, 25600}, 144)
    case 44: (Scale{0, 0, 0, 0, 20480}, 147)
    case 45: (Scale{0, 0, 0, 0, 16384}, 150)
    case 46: (Scale{26215, 19660, 6553, 13107, 26214}, 154)
    case 47: (Scale{20972, 15728, 11796, 17039, 20971}, 157)
    case 48: (Scale{23331, 32243, 29097, 7077, 16777}, 160)
    case 49: (Scale{24223, 5714, 7235, 17878, 26843}, 164)
    case 50: (Scale{6271, 30786, 25448, 27409, 21474}, 167)
    case 51: (Scale{11570, 18075, 13805, 28481, 17179}, 170)
    case 52: (Scale{25066, 9259, 15535, 25909, 27487}, 174)
    case 53: (Scale{26607, 7407, 12428, 7620, 21990}, 177)
    case 54: (Scale{14732, 19033, 9942, 6096, 17592}, 180)
    case 55: (Scale{30124, 23899, 22461, 16307, 28147}, 184)
    case 56: (Scale{30653, 19119, 31076, 32706, 22517}, 187)
    case 57: (Scale{24522, 2188, 11754, 13058, 18014}, 190)
    case 58: (Scale{6468, 16609, 18806, 1232, 28823}, 194)
    case 59: (Scale{31389, 19840, 8491, 14093, 23058}, 197)
    case 60: (Scale{18557, 2765, 26454, 24381, 18446}, 200)
    case 61: (Scale{23138, 24085, 22665, 25903, 29514}, 204)
    case 62: (Scale{18510, 19268, 18132, 27276, 23611}, 207)
    case 63: (Scale{14808, 21968, 21059, 15267, 18889}, 210)
    case 64: (Scale{10586, 22042, 14034, 4767, 30223}, 214)
    case 65: (Scale{21576, 4526, 4674, 16921, 24178}, 217)
    case 66: (Scale{30368, 10174, 3739, 26644, 19342}, 220)
    case 67: (Scale{2714, 29387, 5982, 16416, 30948}, 224)
    case 68: (Scale{15278, 10402, 4786, 26240, 24758}, 227)
    case 69: (Scale{5669, 21429, 10382, 1331, 19807}, 230)
    case 70: (Scale{2517, 27733, 23165, 8683, 31691}, 234)
    case 71: (Scale{21674, 2525, 11979, 393, 25353}, 237)
    case 72: (Scale{17339, 2020, 29244, 13421, 20282}, 240)
    case 73: (Scale{27743, 3232, 20576, 28028, 32451}, 244)
    case 74: (Scale{28748, 9139, 9907, 15869, 25961}, 247)
    case 75: (Scale{3338, 20419, 27586, 6141, 20769}, 250)
    case _: (Scale{9224, 16335, 2408, 11467, 16615}, 253)

# Multiply the shifted quarter-ulp count m (< 2^29) by the cached power.
# Two 15-bit products plus carry fit in U32. Keep the top bits above
# bit 73, rounding to odd: only an exact even integer may stay even.
# The cached power adds less than 2^29 to the product. Dropping its low
# 30 bits hides that error at exact integers. For inexact products the
# remaining fraction is nonzero (checked for the binary32 exponent range).
def Short.odd(+m: U32, p: Scale) -> U32:
  match p:
    case Scale{a, b, c, d, e}:
      +x = U32.and(m, 32767)
      +y = U32.shrn(m, 15n)
      +aa = {a : U32}
      +bb = {b : U32}
      +cc = {c : U32}
      +dd = {d : U32}
      +ee = {e : U32}
      t = (x * bb + y * aa + U32.shrn(U32.mul(x, aa), 15n) : U32)
      +u = (x * cc + y * bb + U32.shrn(t, 15n) : U32)
      +v = (x * dd + y * cc + U32.shrn(u, 15n) : U32)
      +w = (x * ee + y * dd + U32.shrn(v, 15n) : U32)
      n = (2 * y * ee + U32.shrn(w, 14n) : U32)
      frac = U32.or(U32.and(U32.or(u, v), 32767), U32.and(w, 16383))
      U32.or(n, Bool.pick(U32, U32.is_zero(frac), 0, 1))

def Short.exp.if(small: Bool, +e: U32) -> String:
  match small:
    case True{}:
      SCon{'0', U32.show(e)}
    case False{}:
      U32.show(e)

def Short.exp(neg: Bool, +e: U32) -> String:
  match neg:
    case True{}:
      SCon{'-', Short.exp.if(U32.is_lt(e, 10), e)}
    case False{}:
      SCon{'+', Short.exp.if(U32.is_lt(e, 10), e)}

def Short.frac(ds: String) -> String:
  match ds:
    case SNil{}:
      SNil{}
    case SCon{h, t}:
      SCon{'.', SCon{h, t}}

def Short.sci(ds: String, +k: U32) -> String:
  match ds:
    case SNil{}:
      SNil{}
    case SCon{h, t}:
      SCon{h, Short.frac(t) ++ "e" ++
        Short.exp(U32.is_lt(k, 65), U32.sub(U32.max(k, 65), U32.min(k, 65)))}

def Short.fixed.big(ge: Bool, +ds: String, +kn: Nat) -> String:
  match ge:
    case True{}:
      ds ++ Fmt.fill(Nat.sub(kn, String.length(ds)), '0') ++ ".0"
    case False{}:
      String.take(ds, kn) ++ "." ++ String.drop(ds, kn)

def Short.fixed(pos: Bool, +ds: String, +k: U32) -> String:
  match pos:
    case True{}:
      +kn = {U32.to_nat(U32.sub(k, 64)) : Nat}
      Short.fixed.big(Nat.is_ge(kn, String.length(ds)), ds, kn)
    case False{}:
      "0." ++ Fmt.fill(U32.to_nat(U32.sub(64, k)), '0') ++ ds

def Short.show.if(sci: Bool, +ds: String, +k: U32) -> String:
  match sci:
    case True{}:
      Short.sci(ds, k)
    case False{}:
      Short.fixed(U32.is_gt(k, 64), ds, k)

# Like Python's repr: plain from 1e-4 up to 1e16, scientific outside.
def Short.show(ds: String, +k: U32) -> String:
  Short.show.if(Bool.or(U32.is_lt(k, 61), U32.is_ge(k, 81)), ds, k)

# Prefer a multiple of ten in the interval. Otherwise take the nearest
# integer (ties to even), constrained to the interval. An odd significand
# excludes both endpoints. All three inputs are in quarter units.
def Short.choose(left: U32, +mid: U32, right: U32, +odd: U32) -> U32:
  +lo = U32.shrn((left + 3 + odd : U32), 2n)
  +hi = U32.shrn(U32.sub(right, odd), 2n)
  near = U32.shrn((mid + 1 + U32.and(U32.shrn(mid, 2n), 1) : U32), 2n)
  +ten = U32.mul(U32.div(hi, 10), 10)
  Bool.pick(U32, U32.is_ge(ten, lo), ten, U32.max(lo, U32.min(near, hi)))

# Drop trailing zeros while building the digits from right to left.
# k starts at the decimal exponent plus 64 and ends at the point position.
def Short.push(zero: Bool, d: U32, ds: String) -> String:
  match zero:
    case True{}:
      match ds:
        case SNil{}:
          SNil{}
        case SCon{h, t}:
          SCon{'0', SCon{h, t}}
    case False{}:
      SCon{Chr{U32.add(48, d)}, ds}

def Short.digits(fuel: Nat, done: Bool, +n: U32, k: U32, ds: String) -> String:
  match fuel done:
    case 0n _:
      Short.show(ds, k)
    case 1n+g True{}:
      Short.show(ds, k)
    case 1n+g False{}:
      +q = U32.div(n, 10)
      +d = (n - q * 10 : U32)
      Short.digits(g, U32.is_zero(q), q, U32.inc(k), Short.push(U32.is_zero(d), d, ds))

def Short.interval(+f: U32, be: U32, edge: U32, k: U32, p: Scale & U32) -> String:
  (s, bias) = p
  +power = {s : Scale}
  +step = U32.shln(1, U32.to_nat(U32.sub(be, bias)))
  +m = (4 * f * step : U32)
  left = Short.odd((m - (2 - edge) * step : U32), power)
  mid = Short.odd(m, power)
  right = Short.odd((m + 2 * step : U32), power)
  n = Short.choose(left, mid, right, U32.and(f, 1))
  Short.digits(9n, False{}, n, k, SNil{})

# v = f * 2^(be-150). At a power of two above the smallest normal the
# lower gap halves, so the rounding interval is only 3/4 as wide.
# k = 64 + floor((be-150) log10(2) + edge log10(3/4)).
def Short.finite(+ex: U32, +mant: U32) -> String:
  +be = U32.max(ex, 1)
  f = U32.or(mant, U32.shln(U32.min(ex, 1), 23n))
  +edge = Bool.pick(U32, Bool.and(U32.is_zero(mant), U32.is_gt(ex, 1)), 1, 0)
  +k = U32.shrn((be * 78913 + 4940266 - edge * 32752 : U32), 18n)
  Short.interval(f, be, edge, k, Short.scale(U32.sub(k, 19)))

def Short.sign(neg: Bool, s: String) -> String:
  match neg:
    case True{}:
      SCon{'-', s}
    case False{}:
      s

def Short.special(inf: Bool, neg: Bool) -> String:
  match inf:
    case True{}:
      Short.sign(neg, "inf")
    case False{}:
      "nan"

def Short.go(inf: Bool, zero: Bool, +neg: Bool, +ex: U32, +mant: U32) ->
  String:
  match inf:
    case True{}:
      Short.special(U32.is_zero(mant), neg)
    case False{}:
      match zero:
        case True{}:
          Short.sign(neg, "0.0")
        case False{}:
          Short.sign(neg, Short.finite(ex, mant))

# Base's F32.bits does not reduce in the checker, so proofs could not run it.
def Short.bits(x: F32) -> U32:
  match x:
    case F32{w}:
      U32{w}

# The shortest decimal that reads back to x, with ".0" on whole numbers.
def F32.shortest(x: F32) -> String:
  +b = {Short.bits(x) : U32}
  +ex = {U32.and(U32.shrn(b, 23n), 255) : U32}
  +mant = {U32.and(b, 8388607) : U32}
  Short.go(U32.is_eq(ex, 255), Bool.and(U32.is_zero(ex), U32.is_zero(mant)),
    U32.is_ge(b, 2147483648), ex, mant)
