# IPv4 and IPv6 address values: strict parsing, RFC 5952 text, and CIDR prefixes. Source: https://github.com/paymog/bend-kit/tree/main/netip
import Base

# V4: the address as one big-endian word. V6: four network-order words, a first.
type Addr is Data:
  V4{word: U32}
  V6{a: U32, b: U32, c: U32, d: U32}

# A hex digit's value, or 16 when c is not one.
def hexval(+c: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_le(48, c), U32.is_le(c, 57)), (c - 48 : U32),
    Bool.pick(U32, Bool.and(U32.is_le(97, c), U32.is_le(c, 102)), (c - 87 : U32),
      Bool.pick(U32, Bool.and(U32.is_le(65, c), U32.is_le(c, 70)), (c - 55 : U32), 16)))

def hex.step(+d: U32, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match acc:
    case None{}:
      None{}
    case Some{v}:
      Bool.pick(Maybe<&2, U32>, U32.is_lt(d, 16), Some{(v * 16 + d : U32)}, None{})

# A non-digit wraps past 9 in (c - 48), so it fails the digit test.
def dec.step(+d: U32, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match acc:
    case None{}:
      None{}
    case Some{v}:
      Bool.pick(Maybe<&2, U32>, U32.is_lt(d, 10), Some{(v * 10 + d : U32)}, None{})

def octet.max(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{+v}:
      Bool.pick(Maybe<&2, U32>, U32.is_le(v, 255), Some{v}, None{})

def octet.ok(ok: Bool, x: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      octet.max(x)
    case False{}:
      None{}

# A dot or colon decides the radix of the preceding field.
type Field is Data:
  Blank{}
  One{a: U32}
  Two{a: U32, b: U32}
  Three{a: U32, b: U32, c: U32}
  Four{a: U32, b: U32, c: U32, d: U32}
  Long{}

def digit(f: Field, x: U32) -> Field:
  match f:
    case Blank{}:
      One{x}
    case One{a}:
      Two{a, x}
    case Two{a, b}:
      Three{a, b, x}
    case Three{a, b, c}:
      Four{a, b, c, x}
    case _:
      Long{}

def decimal(f: Field) -> Maybe<&2, U32>:
  match f:
    case One{a}:
      octet.max(dec.step((a - 48 : U32), Some{0}))
    case Two{+a, b}:
      octet.ok(Bool.not(U32.is_eq(a, 48)), dec.step((b - 48 : U32), dec.step((a - 48 : U32), Some{0})))
    case Three{+a, b, c}:
      octet.ok(Bool.not(U32.is_eq(a, 48)), dec.step((c - 48 : U32), dec.step((b - 48 : U32), dec.step((a - 48 : U32), Some{0}))))
    case _:
      None{}

def hex(f: Field) -> Maybe<&2, U32>:
  match f:
    case One{a}:
      hex.step(hexval(a), Some{0})
    case Two{a, b}:
      hex.step(hexval(b), hex.step(hexval(a), Some{0}))
    case Three{a, b, c}:
      hex.step(hexval(c), hex.step(hexval(b), hex.step(hexval(a), Some{0})))
    case Four{a, b, c, d}:
      hex.step(hexval(d), hex.step(hexval(c), hex.step(hexval(b), hex.step(hexval(a), Some{0}))))
    case _:
      None{}

# The newest group is first. A gap records how many groups follow it.
type Slots is Data:
  Slots{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}

def push(s: Slots, x: U32) -> Slots:
  Slots{a, b, c, d, e, f, g, h} = s
  Slots{x, a, b, c, d, e, f, g}

def zeros(n: Nat, s: Slots) -> Slots:
  match n:
    case 0n:
      s
    case 1n+p:
      zeros(p, push(s, 0))

def pad(n: Nat, k: Nat, s: Slots) -> Slots:
  match n s:
    case 0n x:
      zeros(k, x)
    case 1n+p Slots{a, b, c, d, e, f, g, h}:
      push(pad(p, k, Slots{b, c, d, e, f, g, h, 0}), a)

def pack(s: Slots) -> Maybe<&2, Addr>:
  Slots{h, g, f, e, d, c, b, a} = s
  Some{V6{(a * 65536 + b : U32), (c * 65536 + d : U32), (e * 65536 + f : U32), (g * 65536 + h : U32)}}

type Walk is Data:
  Walk{count: Nat, gap: Maybe<&2, Nat>, slots: Slots}

def start() -> Walk:
  Walk{0n, None{}, Slots{0, 0, 0, 0, 0, 0, 0, 0}}

def advance(gap: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match gap:
    case None{}:
      None{}
    case Some{n}:
      Some{1n+n}

def add(w: Walk, x: U32) -> Walk:
  Walk{n, g, s} = w
  Walk{1n+n, advance(g), push(s, x)}

def compress(ok: Bool, p: Nat, k: Nat, s: Slots) -> Maybe<&2, Addr>:
  match ok:
    case True{}:
      pack(pad(p, k, s))
    case False{}:
      None{}

def fill(w: Walk) -> Maybe<&2, Addr>:
  match w:
    case Walk{+n, Some{p}, s}:
      compress(Nat.is_le(n, 7n), p, Nat.sub(8n, n), s)
    case Walk{n, None{}, s}:
      Bool.pick(Maybe<&2, Addr>, Nat.is_eq(n, 8n), pack(s), None{})

type State is Data:
  Groups{w: Walk}
  Leading{}
  Dots{w: Walk, n: Nat, a: U32, b: U32, c: U32}
  Width{addr: State, end: Field}
  Bad{}

def group(w: Walk, m: Maybe<&2, U32>) -> State:
  match m:
    case None{}:
      Bad{}
    case Some{x}:
      Groups{add(w, x)}

def gap(st: State) -> State:
  match st:
    case Leading{}:
      Groups{Walk{0n, Some{0n}, Slots{0, 0, 0, 0, 0, 0, 0, 0}}}
    case Groups{Walk{0n, None{}, s}}:
      Leading{}
    case Groups{Walk{1n+n, None{}, s}}:
      Groups{Walk{1n+n, Some{0n}, s}}
    case _:
      Bad{}

def colon(f: Field, st: State) -> State:
  match f st:
    case Blank{} s:
      gap(s)
    case x Groups{w}:
      group(w, hex(x))
    case _ _:
      Bad{}

def dot(st: State, m: Maybe<&2, U32>) -> State:
  match st m:
    case Groups{w} Some{x}:
      Dots{w, 1n, 0, 0, x}
    case Dots{w, n, a, b, c} Some{x}:
      Dots{w, 1n+n, b, c, x}
    case _ _:
      Bad{}

def dotted(w: Walk, +x: U32) -> Maybe<&2, Addr>:
  match w:
    case Walk{0n, None{}, s}:
      Some{V4{x}}
    case other:
      fill(add(add(other, (x / 65536 : U32)), (x % 65536 : U32)))

def last(w: Walk, a: U32, b: U32, c: U32, m: Maybe<&2, U32>) -> Maybe<&2, Addr>:
  match m:
    case None{}:
      None{}
    case Some{d}:
      dotted(w, (a * 16777216 + b * 65536 + c * 256 + d : U32))

def finish.group(w: Walk, m: Maybe<&2, U32>) -> Maybe<&2, Addr>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      fill(add(w, x))

def trail(w: Walk) -> Maybe<&2, Addr>:
  match w:
    case Walk{n, Some{0n}, s}:
      fill(Walk{n, Some{0n}, s})
    case _:
      None{}

def finish.hex(f: Field, w: Walk) -> Maybe<&2, Addr>:
  match f:
    case Blank{}:
      trail(w)
    case x:
      finish.group(w, hex(x))

def finish(st: State, f: Field) -> Maybe<&2, Addr>:
  match st:
    case Groups{w}:
      finish.hex(f, w)
    case Dots{w, 3n, a, b, c}:
      last(w, a, b, c, decimal(f))
    case _:
      None{}

def slash(st: State, f: Field) -> State:
  match st:
    case Width{prev, last}:
      Bad{}
    case Bad{}:
      Bad{}
    case x:
      Width{x, f}

def Cursor() -> Data:
  +Sigma<State, _ => Field>

def step(st: State, f: Field, c: U32, is_dot: Bool, is_slash: Bool, is_colon: Bool) -> Cursor():
  match is_dot is_slash is_colon:
    case True{} _ _:
      (dot(st, decimal(f)), Blank{})
    case _ True{} _:
      (slash(st, f), Blank{})
    case _ _ True{}:
      (colon(f, st), Blank{})
    case _ _ _:
      (st, digit(f, c))

def next(cursor: Cursor(), +c: U32) -> Cursor():
  (st, f) = cursor
  step(st, f, c, U32.is_eq(c, 46), U32.is_eq(c, 47), U32.is_eq(c, 58))

def scan(s: String, cursor: Cursor()) -> Cursor():
  match s:
    case SNil{}:
      cursor
    case SCon{Chr{c}, t}:
      scan(t, next(cursor, c))

def read(s: String) -> Cursor():
  scan(s, (Groups{start()}, Blank{}))

def address(cursor: Cursor()) -> Maybe<&2, Addr>:
  (st, f) = cursor
  finish(st, f)

def parse(s: String) -> Maybe<&2, Addr>:
  address(read(s))

def only.v4(m: Maybe<&2, Addr>) -> Maybe<&2, Addr>:
  match m:
    case Some{V4{x}}:
      Some{V4{x}}
    case _:
      None{}

def v4(s: String) -> Maybe<&2, Addr>:
  only.v4(parse(s))

# Hex fields contain no leading zeros.
def hex.cons(+n: U32, t: String) -> String:
  SCon{Chr{Bool.pick(U32, U32.is_lt(n, 10), (n + 48 : U32), (n + 87 : U32))}, t}

def hex.char(n: U32) -> String:
  hex.cons(n, SNil{})

def hex.two(+n: U32) -> String:
  hex.cons((n >> 4n : U32), hex.char((n .&. 15 : U32)))

def hex.three(+n: U32) -> String:
  hex.cons((n >> 8n : U32), hex.two((n .&. 255 : U32)))

def hex.four(+n: U32) -> String:
  hex.cons((n >> 12n : U32), hex.three((n .&. 4095 : U32)))

def hex.many(n: U32, small: Bool) -> String:
  match small:
    case True{}:
      hex.three(n)
    case False{}:
      hex.four(n)

def hex.more(+n: U32, small: Bool) -> String:
  match small:
    case True{}:
      hex.two(n)
    case False{}:
      hex.many(n, U32.is_lt(n, 4096))

def hex.group.small(+n: U32, small: Bool) -> String:
  match small:
    case True{}:
      hex.char(n)
    case False{}:
      hex.more(n, U32.is_lt(n, 256))

def hex.group(+n: U32) -> String:
  hex.group.small(n, U32.is_lt(n, 16))

def groups(+a: U32, +b: U32, +c: U32, +d: U32) -> List<&2, U32>:
  [(a >> 16n : U32), (a .&. 65535 : U32), (b >> 16n : U32), (b .&. 65535 : U32),
   (c >> 16n : U32), (c .&. 65535 : U32), (d >> 16n : U32), (d .&. 65535 : U32)]

# Keep the first run when two longest zero runs tie.
def zeros.best(xs: List<&2, U32>, +i: U32, +run: U32, +start: U32, +best: U32, +length: U32) -> U32 & U32:
  match xs:
    case Nil{}:
      (best, length)
    case Con{h, t}:
      +next = Bool.pick(U32, U32.is_zero(h), (run + 1 : U32), 0)
      +begin = Bool.pick(U32, U32.is_zero(run), i, start)
      +longer = U32.is_gt(next, length)
      zeros.best(t, (i + 1 : U32), next, begin, Bool.pick(U32, longer, begin, best),
        Bool.pick(U32, longer, next, length))

def v6.field.if(inside: Bool, n: U32, +i: U32, start: U32, end: U32) -> String:
  match inside:
    case True{}:
      Bool.pick(String, U32.is_eq(i, start), "::", "")
    case False{}:
      Bool.pick(String, Bool.or(U32.is_zero(i), U32.is_eq(i, end)), "", ":") ++ hex.group(n)

def v6.field(n: U32, +i: U32, +start: U32, +length: U32) -> String:
  +end = (start + length : U32)
  v6.field.if(Bool.and(U32.is_ge(i, start), U32.is_lt(i, end)), n, i, start, end)

def v6.render(xs: List<&2, U32>, +i: U32, +start: U32, +length: U32) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      v6.field(h, i, start, length) ++ v6.render(t, (i + 1 : U32), start, length)

def v6.show.run(+a: U32, +b: U32, +c: U32, +d: U32, run: U32 & U32) -> String:
  (+start, +length) = run
  v6.render(groups(a, b, c, d), 0, Bool.pick(U32, U32.is_ge(length, 2), start, 8),
    Bool.pick(U32, U32.is_ge(length, 2), length, 0))

def v4.show(+w: U32) -> String:
  U32.show((w >> 24n : U32)) ++ "." ++ U32.show(((w >> 16n : U32) .&. 255 : U32)) ++ "." ++
  U32.show(((w >> 8n : U32) .&. 255 : U32)) ++ "." ++ U32.show((w .&. 255 : U32))

def v6.show.mapped(mapped: Bool, +a: U32, +b: U32, +c: U32, +d: U32) -> String:
  match mapped:
    case True{}:
      "::ffff:" ++ v4.show(d)
    case False{}:
      v6.show.run(a, b, c, d, zeros.best(groups(a, b, c, d), 0, 0, 0, 0, 0))

# RFC 5952: lowercase, shortest hex groups, longest leftmost "::" run.
def show(addr: Addr) -> String:
  match addr:
    case V4{w}:
      v4.show(w)
    case V6{+a, +b, +c, +d}:
      v6.show.mapped(Bool.and(U32.is_zero(a), Bool.and(U32.is_zero(b), U32.is_eq(c, 65535))), a, b, c, d)

def eq(x: Addr, y: Addr) -> Bool:
  match x y:
    case V4{a} V4{b}:
      U32.is_eq(a, b)
    case V6{a, b, c, d} V6{e, f, g, h}:
      Bool.and(U32.is_eq(a, e), Bool.and(U32.is_eq(b, f), Bool.and(U32.is_eq(c, g), U32.is_eq(d, h))))
    case _ _:
      False{}

type Prefix is Data:
  Prefix{addr: Addr, bits: U32}

def prefix.limit(addr: Addr, +bits: U32) -> Maybe<&2, Prefix>:
  match addr:
    case V4{w}:
      Bool.pick(Maybe<&2, Prefix>, U32.is_le(bits, 32), Some{Prefix{V4{w}, bits}}, None{})
    case V6{a, b, c, d}:
      Bool.pick(Maybe<&2, Prefix>, U32.is_le(bits, 128), Some{Prefix{V6{a, b, c, d}, bits}}, None{})

def prefix.number(addr: Addr, m: Maybe<&2, U32>) -> Maybe<&2, Prefix>:
  match m:
    case None{}:
      None{}
    case Some{bits}:
      prefix.limit(addr, bits)

def prefix.addr(m: Maybe<&2, Addr>, f: Field) -> Maybe<&2, Prefix>:
  match m:
    case None{}:
      None{}
    case Some{addr}:
      prefix.number(addr, decimal(f))

def prefix.finish(cursor: Cursor()) -> Maybe<&2, Prefix>:
  match cursor:
    case (Width{st, end}, f):
      prefix.addr(finish(st, end), f)
    case _:
      None{}

def prefix.parse(s: String) -> Maybe<&2, Prefix>:
  prefix.finish(read(s))

def prefix.show(p: Prefix) -> String:
  Prefix{addr, bits} = p
  show(addr) ++ "/" ++ U32.show(bits)

def mask(bits: U32) -> U32:
  U32.not(U32.shrn(4294967295, U32.to_nat(U32.min(bits, 32))))

def leading(+bits: U32, +offset: U32) -> U32:
  Bool.pick(U32, U32.is_ge(bits, offset), U32.min((bits - offset : U32), 32), 0)

def word.contains(+a: U32, +b: U32, bits: U32) -> Bool:
  +m = mask(bits)
  U32.is_eq((a .&. m : U32), (b .&. m : U32))

# Address and prefix families must match. The supplied prefix address keeps its host bits.
def contains(p: Prefix, addr: Addr) -> Bool:
  match p addr:
    case Prefix{V4{a}, +bits} V4{b}:
      Bool.and(U32.is_le(bits, 32), word.contains(a, b, bits))
    case Prefix{V6{a, b, c, d}, +bits} V6{e, f, g, h}:
      Bool.and(U32.is_le(bits, 128), Bool.and(word.contains(a, e, leading(bits, 0)),
        Bool.and(word.contains(b, f, leading(bits, 32)),
          Bool.and(word.contains(c, g, leading(bits, 64)), word.contains(d, h, leading(bits, 96))))))
    case _ _:
      False{}
