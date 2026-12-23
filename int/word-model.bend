# The bit-list integers that int.bend replaced. The proofs show that the two-U32 operations equal these.
import Base
import ./int.bend as New

def Int.bits.go(n: Nat, qr: Nat & Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      (q, r) = qr
      WCon{Nat.is_eq(r, 1n), Int.bits.go(p, Nat.divmod(q, 2n))}

# The low n bits of k: k mod 2^n.
def Int.bits(n: Nat, k: Nat) -> Word(n):
  Int.bits.go(n, Nat.divmod(k, 2n))

def Int.msb.go(n: Nat, b: Bool, w: Word(n)) -> Bool:
  match n:
    case 0n:
      b
    case 1n+p:
      match w:
        case WCon{h, t}:
          Int.msb.go(p, h, t)

def Int.msb(n: Nat, w: Word(n)) -> Bool:
  Int.msb.go(n, False{}, w)

def Int.put_msb.bit(p: Nat, v: Bool, b: Bool) -> Bool:
  match p:
    case 0n:
      v
    case 1n+q:
      b

def Int.put_msb(+n: Nat, +v: Bool, w: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{Int.put_msb.bit(p, v, b), Int.put_msb(p, v, t)}

def Int.ext(m: Nat, n: Nat, +fill: Bool, w: Word(n)) -> Word(m):
  match m:
    case 0n:
      WNil{}
    case 1n+p:
      match n:
        case 0n:
          WCon{fill, Int.ext(p, 0n, fill, WNil{})}
        case 1n+q:
          match w:
            case WCon{b, t}:
              WCon{b, Int.ext(p, q, fill, t)}

def Int.ones(+n: Nat) -> Word(n):
  Word.not(n, Word.zero(n))

def Int.min(+n: Nat, s: Bool) -> Word(n):
  match s:
    case True{}:
      Int.put_msb(n, True{}, Word.zero(n))
    case False{}:
      Word.zero(n)

def Int.max(+n: Nat, s: Bool) -> Word(n):
  match s:
    case True{}:
      Int.put_msb(n, False{}, Int.ones(n))
    case False{}:
      Int.ones(n)

def Int.is_eq(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_eq(Word.cmp(n, a, b))

def Int.is_zero(+n: Nat, w: Word(n)) -> Bool:
  Int.is_eq(n, w, Word.zero(n))

def Int.cmp(+n: Nat, s: Bool, a: Word(n), b: Word(n)) -> Cmp:
  match s:
    case True{}:
      Word.cmp(n, Word.xor(n, a, Int.min(n, True{})),
        Word.xor(n, b, Int.min(n, True{})))
    case False{}:
      Word.cmp(n, a, b)

def Int.neg(+n: Nat, w: Word(n)) -> Word(n):
  Word.sub(n, Word.zero(n), w)

def Int.neg_if(+n: Nat, c: Bool, w: Word(n)) -> Word(n):
  match c:
    case True{}:
      Int.neg(n, w)
    case False{}:
      w

def Int.abs(+n: Nat, +w: Word(n)) -> Word(n):
  Int.neg_if(n, Int.msb(n, w), w)

def Int.udivmod.fin(-p: Nat, q: Word(p), +n: Nat, s: Word(n), b: Word(n),
  g: Bool) -> Word(1n+p) & Word(n):
  match g:
    case True{}:
      (WCon{True{}, q}, Word.sub(n, s, b))
    case False{}:
      (WCon{False{}, q}, s)

def Int.udivmod.shl(-p: Nat, q: Word(p), +n: Nat, +b: Word(n),
  ts: Bool & Word(n)) -> Word(1n+p) & Word(n):
  (t, s) = ts
  +s2 = {s : Word(n)}
  Int.udivmod.fin(p, q, n, s2, b, Bool.or(t, Cmp.is_ge(Word.cmp(n, s2, b))))

def Int.udivmod.rec(-p: Nat, a0: Bool, +n: Nat, +b: Word(n),
  qr: Word(p) & Word(n)) -> Word(1n+p) & Word(n):
  (q, r) = qr
  Int.udivmod.shl(p, q, n, b, Word.shl.out(n, a0, r))

def Int.udivmod.go(m: Nat, a: Word(m), +n: Nat, +b: Word(n)) ->
  Word(m) & Word(n):
  match m a:
    case 0n WNil{}:
      (WNil{}, Word.zero(n))
    case 1n+p WCon{a0, hi}:
      Int.udivmod.rec(p, a0, n, b, Int.udivmod.go(p, hi, n, b))

def Int.sdivmod.fix(+n: Nat, +na: Bool, nb: Bool, qr: Word(n) & Word(n)) ->
  Word(n) & Word(n):
  (q, r) = qr
  (Int.neg_if(n, Bool.xor(na, nb), q), Int.neg_if(n, na, r))

# x / 0 is 0 and x % 0 is x, as in Base's U32. MIN / -1 wraps to MIN.
def Int.divmod.if(z: Bool, s: Bool, +n: Nat, +a: Word(n), +b: Word(n)) ->
  Word(n) & Word(n):
  match z:
    case True{}:
      (Word.zero(n), a)
    case False{}:
      match s:
        case True{}:
          Int.sdivmod.fix(n, Int.msb(n, a), Int.msb(n, b),
            Int.udivmod.go(n, Int.abs(n, a), n, Int.abs(n, b)))
        case False{}:
          Int.udivmod.go(n, a, n, b)

def Int.divmod(+n: Nat, s: Bool, a: Word(n), +b: Word(n)) ->
  Word(n) & Word(n):
  Int.divmod.if(Int.is_zero(n, b), s, n, a, b)

def Int.fst(-n: Nat, p: Word(n) & Word(n)) -> Word(n):
  (q, r) = p
  q

def Int.snd(-n: Nat, p: Word(n) & Word(n)) -> Word(n):
  (q, r) = p
  r

def Int.div(+n: Nat, s: Bool, a: Word(n), b: Word(n)) -> Word(n):
  Int.fst(n, Int.divmod(n, s, a, b))

def Int.mod(+n: Nat, s: Bool, a: Word(n), b: Word(n)) -> Word(n):
  Int.snd(n, Int.divmod(n, s, a, b))

# True for signed MIN and -1, the one quotient that overflows.
def Int.min_neg1(+n: Nat, s: Bool, a: Word(n), b: Word(n)) -> Bool:
  match s:
    case True{}:
      Bool.and(Int.is_eq(n, a, Int.min(n, True{})),
        Int.is_eq(n, b, Int.ones(n)))
    case False{}:
      False{}

def Int.div_ov(+n: Nat, s: Bool, a: Word(n), +b: Word(n)) -> Bool:
  Bool.or(Int.is_zero(n, b), Int.min_neg1(n, s, a, b))

def Int.add_ov.go(+n: Nat, s: Bool, a: Word(n), b: Word(n), +r: Word(n)) ->
  Bool & Word(n):
  match s:
    case True{}:
      (Int.msb(n, Word.and(n, Word.xor(n, a, r), Word.xor(n, b, r))), r)
    case False{}:
      (Cmp.is_lt(Word.cmp(n, r, a)), r)

def Int.add_ov(+n: Nat, s: Bool, +a: Word(n), +b: Word(n)) -> Bool & Word(n):
  Int.add_ov.go(n, s, a, b, Word.add(n, a, b))

def Int.sub_ov.go(+n: Nat, s: Bool, +a: Word(n), b: Word(n), +r: Word(n)) ->
  Bool & Word(n):
  match s:
    case True{}:
      (Int.msb(n, Word.and(n, Word.xor(n, a, b), Word.xor(n, a, r))), r)
    case False{}:
      (Cmp.is_lt(Word.cmp(n, a, b)), r)

def Int.sub_ov(+n: Nat, s: Bool, +a: Word(n), +b: Word(n)) -> Bool & Word(n):
  Int.sub_ov.go(n, s, a, b, Word.sub(n, a, b))

def Int.mul_ov.go(+n: Nat, +s: Bool, +a: Word(n), +b: Word(n), +r: Word(n)) ->
  Bool & Word(n):
  (Bool.or(Bool.and(Bool.not(Int.is_zero(n, b)),
    Bool.not(Int.is_eq(n, Int.div(n, s, r, b), a))),
    Int.min_neg1(n, s, a, b)), r)

def Int.mul_ov(+n: Nat, s: Bool, +a: Word(n), +b: Word(n)) -> Bool & Word(n):
  Int.mul_ov.go(n, s, a, b, Word.mul(n, a, b))

def Int.checked(-n: Nat, o: Bool & Word(n)) -> Maybe<&2, Word(n)>:
  (ov, r) = o
  match ov:
    case True{}:
      None{}
    case False{}:
      Some{r}

def Int.checked_div(+n: Nat, +s: Bool, +a: Word(n), +b: Word(n)) ->
  Maybe<&2, Word(n)>:
  Int.checked(n, (Int.div_ov(n, s, a, b), Int.div(n, s, a, b)))

def Int.checked_mod(+n: Nat, +s: Bool, +a: Word(n), +b: Word(n)) ->
  Maybe<&2, Word(n)>:
  Int.checked(n, (Int.div_ov(n, s, a, b), Int.mod(n, s, a, b)))

def Int.sat(low: Bool, +n: Nat, s: Bool) -> Word(n):
  match low:
    case True{}:
      Int.min(n, s)
    case False{}:
      Int.max(n, s)

def Int.saturate(+n: Nat, s: Bool, low: Bool, o: Bool & Word(n)) -> Word(n):
  (ov, r) = o
  match ov:
    case True{}:
      Int.sat(low, n, s)
    case False{}:
      r

def Int.saturating_add(+n: Nat, +s: Bool, +a: Word(n), b: Word(n)) -> Word(n):
  Int.saturate(n, s, Bool.and(s, Int.msb(n, a)), Int.add_ov(n, s, a, b))

def Int.saturating_sub(+n: Nat, +s: Bool, +a: Word(n), b: Word(n)) -> Word(n):
  Int.saturate(n, s, Bool.or(Bool.not(s), Int.msb(n, a)),
    Int.sub_ov(n, s, a, b))

def Int.saturating_mul(+n: Nat, +s: Bool, +a: Word(n), +b: Word(n)) ->
  Word(n):
  Int.saturate(n, s, Bool.and(s, Bool.xor(Int.msb(n, a), Int.msb(n, b))),
    Int.mul_ov(n, s, a, b))

def Int.shl(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+j:
      Int.shl(n, j, Word.shl(n, w))

# Signed shifts right are arithmetic: the sign bit fills in from the top.
def Int.shr1(+n: Nat, s: Bool, +w: Word(n)) -> Word(n):
  match s:
    case True{}:
      Int.put_msb(n, Int.msb(n, w), Word.shr(n, w))
    case False{}:
      Word.shr(n, w)

def Int.shr(+n: Nat, +s: Bool, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+j:
      Int.shr(n, s, j, Int.shr1(n, s, w))

# z is set once the value left to print is zero; fuel n bounds the digits.
def Int.show.go(f: Nat, +n: Nat, +b: Word(n), acc: String, z: Bool,
  qr: Word(n) & Word(n)) -> String:
  match f:
    case 0n:
      acc
    case 1n+g:
      match z:
        case True{}:
          acc
        case False{}:
          (q, r) = qr
          +q2 = {q : Word(n)}
          Int.show.go(g, n, b,
            SCon{New.Radix.digit(U32.from_nat(Word.to_nat(n, r))), acc},
            Int.is_zero(n, q2), Int.udivmod.go(n, q2, n, b))

def Int.show.u(+n: Nat, +b: Word(n), w: Word(n)) -> String:
  Int.show.go(n, n, b, SNil{}, False{}, Int.udivmod.go(n, w, n, b))

def Int.show.if(neg: Bool, +n: Nat, +b: Word(n), w: Word(n)) -> String:
  match neg:
    case True{}:
      SCon{Chr{45}, Int.show.u(n, b, Int.neg(n, w))}
    case False{}:
      Int.show.u(n, b, w)

def Int.show(+n: Nat, s: Bool, r: U32, +w: Word(n)) -> String:
  match s:
    case True{}:
      Int.show.if(Int.msb(n, w), n, Int.bits(n, U32.to_nat(New.Radix.clamp(r))), w)
    case False{}:
      Int.show.u(n, Int.bits(n, U32.to_nat(New.Radix.clamp(r))), w)

def Int.read.add(+n: Nat, d: Word(n), o: Bool & Word(n)) -> Maybe<&2, Word(n)>:
  (ov, m) = o
  match ov:
    case True{}:
      None{}
    case False{}:
      Int.checked(n, Int.add_ov(n, False{}, m, d))

def Int.read.dig(ok: Bool, +n: Nat, +b: Word(n), acc: Word(n), d: U32) ->
  Maybe<&2, Word(n)>:
  match ok:
    case True{}:
      Int.read.add(n, Int.bits(n, U32.to_nat(d)), Int.mul_ov(n, False{}, acc, b))
    case False{}:
      None{}

def Int.read.step(+n: Nat, +b: Word(n), +r: U32, st: Maybe<&2, Word(n)>,
  x: U32) -> Maybe<&2, Word(n)>:
  match st:
    case None{}:
      None{}
    case Some{acc}:
      +d = {New.Radix.value(x) : U32}
      Int.read.dig(U32.is_lt(d, r), n, b, acc, d)

def Int.read.go(s: String, +n: Nat, +b: Word(n), +r: U32,
  st: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match s:
    case SNil{}:
      st
    case SCon{Chr{x}, t}:
      Int.read.go(t, n, b, r, Int.read.step(n, b, r, st, x))

def Int.read.u(+n: Nat, +b: Word(n), +r: U32, s: String) -> Maybe<&2, Word(n)>:
  match s:
    case SNil{}:
      None{}
    case SCon{h, t}:
      Int.read.go(SCon{h, t}, n, b, r, Some{Word.zero(n)})

def Int.read.fit(bad: Bool, -n: Nat, w: Word(n)) -> Maybe<&2, Word(n)>:
  match bad:
    case True{}:
      None{}
    case False{}:
      Some{w}

def Int.read.pos(+n: Nat, m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      +v = {w : Word(n)}
      Int.read.fit(Int.msb(n, v), n, v)

def Int.read.neg(+n: Nat, m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      +v = {w : Word(n)}
      Int.read.fit(Cmp.is_gt(Word.cmp(n, v, Int.min(n, True{}))), n,
        Int.neg(n, v))

def Int.read.sign(s: Bool, neg: Bool, +n: Nat, +b: Word(n), +r: U32,
  t: String) -> Maybe<&2, Word(n)>:
  match s:
    case True{}:
      match neg:
        case True{}:
          Int.read.neg(n, Int.read.u(n, b, r, t))
        case False{}:
          Int.read.pos(n, Int.read.u(n, b, r, t))
    case False{}:
      match neg:
        case True{}:
          None{}
        case False{}:
          Int.read.u(n, b, r, t)

def Int.read.split(s: Bool, +n: Nat, +r: U32, p: Bool & String) ->
  Maybe<&2, Word(n)>:
  (neg, t) = p
  Int.read.sign(s, neg, n, Int.bits(n, U32.to_nat(r)), r, t)

def Int.read.if(ok: Bool, +n: Nat, s: Bool, +r: U32, str: String) ->
  Maybe<&2, Word(n)>:
  match ok:
    case True{}:
      Int.read.split(s, n, r, New.Radix.sign(str))
    case False{}:
      None{}

def Int.read(+n: Nat, s: Bool, +r: U32, str: String) -> Maybe<&2, Word(n)>:
  Int.read.if(New.Radix.ok(r), n, s, r, str)

def Int.to_nat.s(neg: Bool, n: Nat, w: Word(n)) -> Maybe<&2, Nat>:
  match neg:
    case True{}:
      None{}
    case False{}:
      Some{Word.to_nat(n, w)}

# Signed values below zero have no Nat.
def Int.to_nat(+n: Nat, +w: Word(n)) -> Maybe<&2, Nat>:
  Int.to_nat.s(Int.msb(n, w), n, w)

def Int.sext(m: Nat, +n: Nat, +w: Word(n)) -> Word(m):
  Int.ext(m, n, Int.msb(n, w), w)

type U64 is Data:
  U64{data: Word(64n)}

def U64.some(m: Maybe<&2, Word(64n)>) -> Maybe<&2, U64>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{U64{x}}

def U64.MIN() -> U64:
  U64{Int.min(64n, False{})}

def U64.MAX() -> U64:
  U64{Int.max(64n, False{})}

def U64.add(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.add(64n, x, y)}

def U64.sub(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.sub(64n, x, y)}

def U64.mul(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.mul(64n, x, y)}

def U64.and(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.and(64n, x, y)}

def U64.or(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.or(64n, x, y)}

def U64.xor(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Word.xor(64n, x, y)}

def U64.div(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Int.div(64n, False{}, x, y)}

def U64.mod(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Int.mod(64n, False{}, x, y)}

def U64.checked_add(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(Int.checked(64n, Int.add_ov(64n, False{}, x, y)))

def U64.checked_sub(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(Int.checked(64n, Int.sub_ov(64n, False{}, x, y)))

def U64.checked_mul(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(Int.checked(64n, Int.mul_ov(64n, False{}, x, y)))

def U64.checked_div(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(Int.checked_div(64n, False{}, x, y))

def U64.checked_mod(a: U64, b: U64) -> Maybe<&2, U64>:
  match a b:
    case U64{x} U64{y}:
      U64.some(Int.checked_mod(64n, False{}, x, y))

def U64.saturating_add(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Int.saturating_add(64n, False{}, x, y)}

def U64.saturating_sub(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Int.saturating_sub(64n, False{}, x, y)}

def U64.saturating_mul(a: U64, b: U64) -> U64:
  match a b:
    case U64{x} U64{y}:
      U64{Int.saturating_mul(64n, False{}, x, y)}

def U64.cmp(a: U64, b: U64) -> Cmp:
  match a b:
    case U64{x} U64{y}:
      Int.cmp(64n, False{}, x, y)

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
      Int.is_zero(64n, x)

def U64.not(a: U64) -> U64:
  match a:
    case U64{x}:
      U64{Word.not(64n, x)}

def U64.shl(a: U64, k: Nat) -> U64:
  match a:
    case U64{x}:
      U64{Int.shl(64n, k, x)}

def U64.shr(a: U64, k: Nat) -> U64:
  match a:
    case U64{x}:
      U64{Int.shr(64n, False{}, k, x)}

def U64.show_radix(r: U32, a: U64) -> String:
  match a:
    case U64{x}:
      Int.show(64n, False{}, r, x)

def U64.show(a: U64) -> String:
  U64.show_radix(10, a)

def U64.read_radix(r: U32, s: String) -> Maybe<&2, U64>:
  U64.some(Int.read(64n, False{}, r, s))

def U64.read(s: String) -> Maybe<&2, U64>:
  U64.read_radix(10, s)

def U64.to_u32(a: U64) -> U32:
  match a:
    case U64{x}:
      U32{Int.ext(32n, 64n, False{}, x)}

def U64.from_u32(a: U32) -> U64:
  match a:
    case U32{x}:
      U64{Int.ext(64n, 32n, False{}, x)}

# A native build stops on a Nat past 2^48 - 1, so large U64 values have no native Nat.
def U64.to_nat(a: U64) -> Nat:
  match a:
    case U64{x}:
      Word.to_nat(64n, x)

def U64.from_nat(k: Nat) -> U64:
  U64{Int.bits(64n, k)}

type I64 is Data:
  I64{data: Word(64n)}

def I64.some(m: Maybe<&2, Word(64n)>) -> Maybe<&2, I64>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{I64{x}}

def I64.MIN() -> I64:
  I64{Int.min(64n, True{})}

def I64.MAX() -> I64:
  I64{Int.max(64n, True{})}

def I64.add(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.add(64n, x, y)}

def I64.sub(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.sub(64n, x, y)}

def I64.mul(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.mul(64n, x, y)}

def I64.and(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.and(64n, x, y)}

def I64.or(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.or(64n, x, y)}

def I64.xor(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Word.xor(64n, x, y)}

def I64.div(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Int.div(64n, True{}, x, y)}

def I64.mod(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Int.mod(64n, True{}, x, y)}

def I64.checked_add(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(Int.checked(64n, Int.add_ov(64n, True{}, x, y)))

def I64.checked_sub(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(Int.checked(64n, Int.sub_ov(64n, True{}, x, y)))

def I64.checked_mul(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(Int.checked(64n, Int.mul_ov(64n, True{}, x, y)))

def I64.checked_div(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(Int.checked_div(64n, True{}, x, y))

def I64.checked_mod(a: I64, b: I64) -> Maybe<&2, I64>:
  match a b:
    case I64{x} I64{y}:
      I64.some(Int.checked_mod(64n, True{}, x, y))

def I64.saturating_add(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Int.saturating_add(64n, True{}, x, y)}

def I64.saturating_sub(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Int.saturating_sub(64n, True{}, x, y)}

def I64.saturating_mul(a: I64, b: I64) -> I64:
  match a b:
    case I64{x} I64{y}:
      I64{Int.saturating_mul(64n, True{}, x, y)}

def I64.cmp(a: I64, b: I64) -> Cmp:
  match a b:
    case I64{x} I64{y}:
      Int.cmp(64n, True{}, x, y)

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
      Int.is_zero(64n, x)

def I64.not(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{Word.not(64n, x)}

def I64.shl(a: I64, k: Nat) -> I64:
  match a:
    case I64{x}:
      I64{Int.shl(64n, k, x)}

def I64.shr(a: I64, k: Nat) -> I64:
  match a:
    case I64{x}:
      I64{Int.shr(64n, True{}, k, x)}

def I64.neg(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{Int.neg(64n, x)}

def I64.abs(a: I64) -> I64:
  match a:
    case I64{x}:
      I64{Int.abs(64n, x)}

def I64.is_neg(a: I64) -> Bool:
  match a:
    case I64{x}:
      Int.msb(64n, x)

def I64.show_radix(r: U32, a: I64) -> String:
  match a:
    case I64{x}:
      Int.show(64n, True{}, r, x)

def I64.show(a: I64) -> String:
  I64.show_radix(10, a)

def I64.read_radix(r: U32, s: String) -> Maybe<&2, I64>:
  I64.some(Int.read(64n, True{}, r, s))

def I64.read(s: String) -> Maybe<&2, I64>:
  I64.read_radix(10, s)

def I64.to_u32(a: I64) -> U32:
  match a:
    case I64{x}:
      U32{Int.sext(32n, 64n, x)}

def I64.from_u32(a: U32) -> I64:
  match a:
    case U32{x}:
      I64{Int.ext(64n, 32n, False{}, x)}

def I64.to_nat(a: I64) -> Maybe<&2, Nat>:
  match a:
    case I64{x}:
      Int.to_nat(64n, x)

def I64.from_nat(k: Nat) -> I64:
  I64{Int.bits(64n, k)}
