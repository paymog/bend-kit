# JSON values, parsed and encoded as RFC 8259. Source: https://github.com/paymog/bend-kit/tree/main/json
import Base
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes
import bend-kit-f64@0.1.4.3/f64.bend as F64

# JSON (RFC 8259) as UTF-8 in Bytes. Strings, numbers and object keys are
# UTF-8 Bytes too. The shared parser keeps its own stack. parse.bytes preserves
# the RFC §8.2 replacement contract; parse.strict.bytes rejects lone surrogates
# and limits open arrays/objects before parsing their contents.

# Num keeps the number's exact text, so no precision is lost. Obj keeps its
# fields in document order, repeated keys included.
type Val is Type:
  Null{}
  Flag{on: Bool}
  Num{s: Bytes.Bytes}
  Str{s: Bytes.Bytes}
  Arr{xs: List<&1, Val>}
  Obj{kvs: List<&1, Bytes.Bytes & Val>}

# An open container: array items so far, object fields so far, or those fields
# and the key whose value comes next. Items and fields are reversed.
type Open is Type:
  OArr{xs: List<&1, Val>}
  OObj{kvs: List<&1, Bytes.Bytes & Val>}
  OKey{kvs: List<&1, Bytes.Bytes & Val>, key: Bytes.Bytes}

# Writer
# ------
# Octets being written: the buffer, its depth and size in words, the count so
# far, and the word being filled. Bytes enter at the top of w and fill the same
# words as Bytes.from_string.
type W is Type:
  W{buf: Array<U32>, d: Nat, cap: U32, n: U32, w: U32}

# The buffer doubles when word k does not fit: its words stay first, zeros follow.
def w.room(grow: Bool, buf: Array<U32>, +d: Nat) -> Array<U32>:
  match grow:
    case True{}:
      ANode{buf, Array.new(U32, d, 0)}
    case False{}:
      buf

def w.store(full: Bool, buf: Array<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> W:
  match full:
    case True{}:
      +k = (n >> 2n : U32)
      +g = U32.is_eq(k, cap)
      W{Array.set(U32, w.room(g, buf, d), k, w), Bool.pick(Nat, g, 1n+d, d), Bool.pick(U32, g, U32.shl(cap), cap), (n + 1 : U32), 0}
    case False{}:
      W{buf, d, cap, (n + 1 : U32), w}

def w.put(o: W, +b: U32) -> W:
  W{buf, +d, +cap, +n, +w} = o
  w.store(U32.is_eq((n .&. 3 : U32), 3), buf, d, cap, n, ((w >> 8n) .|. (b << 24n) : U32))

# Zeros after buf until it has m more levels.
def w.pad(m: Nat, buf: Array<U32>, +d: Nat) -> Array<U32>:
  match m:
    case 0n:
      buf
    case 1n+p:
      w.pad(p, ANode{buf, Array.new(U32, d, 0)}, 1n+d)

# Stores the last partial word, in the fewest 2^d words, as Bytes requires.
def w.done(o: W) -> Bytes.Bytes:
  W{buf, +d, +cap, +n, +w} = o
  +r = (n .&. 3 : U32)
  +k = (n >> 2n : U32)
  +g = U32.is_ne(r, 0) && U32.is_eq(k, cap)
  +top = Bool.pick(Nat, g, 1n+d, d)
  out = Bytes.flush(U32.is_ne(r, 0), w.room(g, buf, d), k, U32.shrn(w, U32.to_nat((((4 - r) .&. 3) * 8 : U32))))
  Bytes.Bytes{n, w.pad(Nat.sub(Bytes.depth(Bytes.words(n)), top), out, top)}

def w.cont(+c: U32, +k: Nat) -> U32:
  (128 + (U32.shrn(c, k) .&. 63) : U32)

def w.cp.of(+n: U32, +c: U32, o: W) -> W:
  match n:
    case 1:
      w.put(o, c)
    case 2:
      w.put(w.put(o, (192 + U32.shrn(c, 6n) : U32)), w.cont(c, 0n))
    case 3:
      w.put(w.put(w.put(o, (224 + U32.shrn(c, 12n) : U32)), w.cont(c, 6n)), w.cont(c, 0n))
    case _:
      w.put(w.put(w.put(w.put(o, (240 + U32.shrn(c, 18n) : U32)), w.cont(c, 12n)), w.cont(c, 6n)), w.cont(c, 0n))

# One code point in UTF-8.
def w.cp(+c: U32, o: W) -> W:
  w.cp.of(Bool.pick(U32, U32.is_lt(c, 128), 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))), c, o)

def w.hex(+n: U32) -> U32:
  Bool.pick(U32, U32.is_lt(n, 10), (48 + n : U32), (87 + n : U32))

def w.new() -> W:
  W{Array.new(U32, 0n, 0), 0n, 1, 0, 0}

# The n bytes from i, written after o.
def w.span.go(n: Nat, r: Array<U32> & U32, +i: U32, o: W) -> Array<U32> & W:
  match n:
    case 0n:
      (a, v) = r
      (a, o)
    case 1n+k:
      (a, +c) = r
      w.span.go(k, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), w.put(o, c))

def w.text(s: String, o: W) -> W:
  match s:
    case SNil{}:
      o
    case SCon{Chr{+c}, t}:
      w.text(t, w.cp(c, o))

# Text, one Char per code point, as UTF-8.
def utf8(s: String) -> Bytes.Bytes:
  w.done(w.text(s, w.new()))

# Numbers (§6)
# ------------
# States: 0 start, 1 after "-", 2 after a leading "0", 3 int digits, 4 after
# ".", 5 fraction digits, 6 after "e", 7 after the exponent sign, 8 exponent
# digits. 99 means the char does not continue the number.

def digit(+c: U32) -> Bool:
  Bool.and(U32.is_le(48, c), U32.is_le(c, 57))

def num.trans(+st: U32, +c: U32) -> U32:
  +d = digit(c)
  +z = U32.is_eq(c, 48)
  +dot = U32.is_eq(c, 46)
  +e = Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69))
  +sign = Bool.or(U32.is_eq(c, 43), U32.is_eq(c, 45))
  Bool.pick(U32, U32.is_eq(st, 0), Bool.pick(U32, U32.is_eq(c, 45), 1, Bool.pick(U32, z, 2, Bool.pick(U32, d, 3, 99))),
  Bool.pick(U32, U32.is_eq(st, 1), Bool.pick(U32, z, 2, Bool.pick(U32, d, 3, 99)),
  Bool.pick(U32, Bool.or(U32.is_eq(st, 2), U32.is_eq(st, 3)), Bool.pick(U32, Bool.and(d, U32.is_eq(st, 3)), 3, Bool.pick(U32, dot, 4, Bool.pick(U32, e, 6, 99))),
  Bool.pick(U32, Bool.or(U32.is_eq(st, 4), U32.is_eq(st, 5)), Bool.pick(U32, d, 5, Bool.pick(U32, Bool.and(e, U32.is_eq(st, 5)), 6, 99)),
  Bool.pick(U32, U32.is_eq(st, 6), Bool.pick(U32, sign, 7, Bool.pick(U32, d, 8, 99)),
  Bool.pick(U32, Bool.or(U32.is_eq(st, 7), U32.is_eq(st, 8)), Bool.pick(U32, d, 8, 99), 99))))))

def num.accepts(+st: U32) -> Bool:
  Bool.or(Bool.or(U32.is_eq(st, 2), U32.is_eq(st, 3)), Bool.or(U32.is_eq(st, 5), U32.is_eq(st, 8)))

# Strings (§7)
# ------------

def hexd(+c: U32) -> U32:
  Bool.pick(U32, digit(c), (c - 48 : U32), Bool.pick(U32, Bool.and(U32.is_le(97, c), U32.is_le(c, 102)), (c - 87 : U32), Bool.pick(U32, Bool.and(U32.is_le(65, c), U32.is_le(c, 70)), (c - 55 : U32), 99)))

def is_hi(+v: U32) -> Bool:
  Bool.and(U32.is_le(55296, v), U32.is_le(v, 56319))

def is_lo(+v: U32) -> Bool:
  Bool.and(U32.is_le(56320, v), U32.is_le(v, 57343))

def esc.simple(+e: U32) -> U32:
  Bool.pick(U32, U32.is_eq(e, 34), 34, Bool.pick(U32, U32.is_eq(e, 92), 92, Bool.pick(U32, U32.is_eq(e, 47), 47,
  Bool.pick(U32, U32.is_eq(e, 98), 8, Bool.pick(U32, U32.is_eq(e, 102), 12, Bool.pick(U32, U32.is_eq(e, 110), 10,
  Bool.pick(U32, U32.is_eq(e, 114), 13, Bool.pick(U32, U32.is_eq(e, 116), 9, 99))))))))

# Parse
# -----
# A state holds the offset of its next byte; the buffer goes beside it. A
# string's bytes go into a writer as they are read.

type Sb is Type:
  BValue{i: U32, stack: List<&1, Open>}
  BFirst{i: U32, open: Open, stack: List<&1, Open>}
  BKey{i: U32, stack: List<&1, Open>}
  BColon{key: Bytes.Bytes, i: U32, stack: List<&1, Open>}
  BEsc{i: U32, acc: W, key: Bool, stack: List<&1, Open>}
  BNum{i: U32, start: U32, st: U32, stack: List<&1, Open>}
  BAfter{v: Val, i: U32, stack: List<&1, Open>}
  BSep{i: U32, open: Open, stack: List<&1, Open>}
  BEnd{v: Val, i: U32}
  BOk{v: Val}
  BFail{}

type Cp is Data:
  Cp{c: U32, w: U32}

def pk.if(ok: Bool, a: Array<U32>, +i: U32) -> Array<U32> & U32:
  match ok:
    case True{}:
      Bytes.peek(a, i)
    case False{}:
      (a, 256)

# Byte i, or 256 at the end, which no rule accepts.
def pk(a: Array<U32>, +len: U32, +i: U32) -> Array<U32> & U32:
  pk.if(U32.is_lt(i, len), a, i)

def is_ws(+c: U32) -> Bool:
  U32.is_eq(c, 32) || U32.is_eq(c, 9) || U32.is_eq(c, 10) || U32.is_eq(c, 13)

# A string byte that needs no check: ASCII, not a control, quote or backslash.
def plain(+c: U32) -> Bool:
  U32.is_le(32, c) && U32.is_lt(c, 128) && U32.is_ne(c, 34) && U32.is_ne(c, 92)

def pos.of(+i: U32, r: Array<U32> & U32) -> Array<U32> & U32 & U32:
  (a, +c) = r
  (a, i, c)

# The offset i and its byte.
def pos(a: Array<U32>, +len: U32, +i: U32) -> Array<U32> & U32 & U32:
  pos.of(i, pk(a, len, i))

def run.cls(~ok: @+c: U32 -> Bool, r: Array<U32> & U32) -> Array<U32> & U32 & Bool:
  (a, +c) = r
  (a, c, ok(c))

# g bounds the loop; it is the parser's fuel, shared, so no count is built per run.
def run.go(~ok: @+c: U32 -> Bool, g: Nat, r: Array<U32> & U32 & Bool, +len: U32, +i: U32) -> Array<U32> & U32 & U32:
  match g:
    case 0n:
      (a, +c, more) = r
      (a, i, c)
    case 1n+h:
      (a, +c, more) = r
      match more:
        case True{}:
          run.go(~ok, h, run.cls(~ok, pk(a, len, (i + 1 : U32))), len, (i + 1 : U32))
        case False{}:
          (a, i, c)

# The first offset from i whose byte is not ok, and that byte.
def run(~ok: @+c: U32 -> Bool, +g: Nat, a: Array<U32>, +len: U32, +i: U32) -> Array<U32> & U32 & U32:
  run.go(~ok, g, run.cls(~ok, pk(a, len, i)), len, i)

def word.go(w: String, ok: Bool, r: Array<U32> & U32, +len: U32, +j: U32) -> Array<U32> & Bool:
  match w:
    case SNil{}:
      (a, b) = r
      (a, ok)
    case SCon{Chr{+c}, t}:
      (a, +b) = r
      word.go(t, ok && U32.is_eq(b, c), pk(a, len, (j + 1 : U32)), len, (j + 1 : U32))

# Do the bytes from j spell w?
def word(a: Array<U32>, +len: U32, w: String, +j: U32) -> Array<U32> & Bool:
  word.go(w, True{}, pk(a, len, j), len, j)

def hex4.b.go(n: Nat, r: Array<U32> & U32, +len: U32, +j: U32, +acc: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (a, b) = r
      (a, acc)
    case 1n+k:
      (a, +b) = r
      +h = hexd(b)
      hex4.b.go(k, pk(a, len, (j + 1 : U32)), len, (j + 1 : U32), Bool.pick(U32, U32.is_eq(h, 99) || U32.is_eq(acc, 65536), 65536, (acc * 16 + h : U32)))

# Four hex digits from byte j, or 65536 if one is not a hex digit.
def hex4.b(a: Array<U32>, +len: U32, +j: U32) -> Array<U32> & U32:
  hex4.b.go(4n, pk(a, len, j), len, j, 0)

def cont(+b: U32) -> Bool:
  U32.is_eq((b .&. 192 : U32), 128)

def utf8.c2(+b0: U32, +b1: U32) -> U32:
  (((b0 .&. 31) << 6n) .|. (b1 .&. 63) : U32)

def utf8.c3(+b0: U32, +b1: U32, +b2: U32) -> U32:
  ((((b0 .&. 15) << 12n) .|. ((b1 .&. 63) << 6n)) .|. (b2 .&. 63) : U32)

def utf8.c4(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> U32:
  (((((b0 .&. 7) << 18n) .|. ((b1 .&. 63) << 12n)) .|. ((b2 .&. 63) << 6n)) .|. (b3 .&. 63) : U32)

def utf8.ok2(+b0: U32, +b1: U32) -> Bool:
  U32.is_le(192, b0) && U32.is_lt(b0, 224) && cont(b1) && U32.is_le(128, utf8.c2(b0, b1))

# The later continuation bytes are tested first, so a sequence cut short is rejected at once.
def utf8.ok3(+b0: U32, +b1: U32, +b2: U32) -> Bool:
  +c3 = utf8.c3(b0, b1, b2)
  cont(b2) && U32.is_le(224, b0) && U32.is_lt(b0, 240) && cont(b1) && U32.is_le(2048, c3) && (U32.is_lt(c3, 55296) || U32.is_lt(57343, c3))

def utf8.ok4(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> Bool:
  +c4 = utf8.c4(b0, b1, b2, b3)
  cont(b3) && cont(b2) && U32.is_le(240, b0) && U32.is_lt(b0, 248) && cont(b1) && U32.is_le(65536, c4) && U32.is_le(c4, 1114111)

# RFC 3629 §4: overlong forms, surrogates, and code points past U+10FFFF are invalid, width 0.
def utf8.n(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> Cp:
  Bool.pick(Cp, utf8.ok2(b0, b1), Cp{utf8.c2(b0, b1), 2}, Bool.pick(Cp, utf8.ok3(b0, b1, b2), Cp{utf8.c3(b0, b1, b2), 3}, Bool.pick(Cp, utf8.ok4(b0, b1, b2, b3), Cp{utf8.c4(b0, b1, b2, b3), 4}, Cp{0, 0})))

def utf8.b3(+b0: U32, +b1: U32, +b2: U32, r: Array<U32> & U32) -> Array<U32> & Cp:
  (a, +b3) = r
  (a, utf8.n(b0, b1, b2, b3))

def utf8.b2(+len: U32, +i: U32, +b0: U32, +b1: U32, r: Array<U32> & U32) -> Array<U32> & Cp:
  (a, +b2) = r
  utf8.b3(b0, b1, b2, pk(a, len, (i + 3 : U32)))

def utf8.b1(+len: U32, +i: U32, +b0: U32, r: Array<U32> & U32) -> Array<U32> & Cp:
  (a, +b1) = r
  utf8.b2(len, i, b0, b1, pk(a, len, (i + 2 : U32)))

# The code point whose lead byte b0 is at i.
def utf8.at(a: Array<U32>, +len: U32, +i: U32, +b0: U32) -> Array<U32> & Cp:
  utf8.b1(len, i, b0, pk(a, len, (i + 1 : U32)))

def slice.of(r: Array<U32> & W) -> Array<U32> & Bytes.Bytes:
  (a, o) = r
  (a, w.done(o))

# The n bytes from start, copied.
def slice(+n: U32, +start: U32, a: Array<U32>) -> Array<U32> & Bytes.Bytes:
  slice.of(w.span.go(U32.to_nat(n), Bytes.peek(a, start), start, w.new()))

def str.b.done(key: Bool, s: Bytes.Bytes, +i: U32, stack: List<&1, Open>) -> Sb:
  match key:
    case True{}:
      BColon{s, i, stack}
    case False{}:
      BAfter{Str{s}, i, stack}

def esc.b.lone(strict: Bool, +i: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Sb:
  match strict:
    case True{}:
      BFail{}
    case False{}:
      BEsc{(i + 6 : U32), w.cp(65533, acc), key, stack}

def esc.b.lo.if(ok: Bool, strict: Bool, +i: U32, +hi: U32, +lo: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Sb:
  match ok:
    case True{}:
      BEsc{(i + 12 : U32), w.cp((65536 + (hi - 55296 : U32) * 1024 + (lo - 56320 : U32) : U32), acc), key, stack}
    case False{}:
      esc.b.lone(strict, i, acc, key, stack)

def esc.b.lo(strict: Bool, +i: U32, +hi: U32, acc: W, key: Bool, stack: List<&1, Open>, r: Array<U32> & U32) -> Array<U32> & Sb:
  (a, +lo) = r
  (a, esc.b.lo.if(is_lo(lo), strict, i, hi, lo, acc, key, stack))

# A high surrogate must pair in strict mode; RFC §8.2 mode replaces a lone one.
def esc.b.pair(+strict: Bool, +len: U32, +i: U32, +hi: U32, acc: W, key: Bool, stack: List<&1, Open>, r: Array<U32> & Bool) -> Array<U32> & Sb:
  (a, ok) = r
  match ok:
    case True{}:
      esc.b.lo(strict, i, hi, acc, key, stack, hex4.b(a, len, (i + 8 : U32)))
    case False{}:
      (a, esc.b.lone(strict, i, acc, key, stack))

# 0: not four hex digits; 1: high surrogate; 2: low surrogate; 3: other.
def u.class(+v: U32) -> U32:
  Bool.pick(U32, U32.is_eq(v, 65536), 0, Bool.pick(U32, is_hi(v), 1, Bool.pick(U32, is_lo(v), 2, 3)))

def esc.b.u.of(+k: U32, strict: Bool, a: Array<U32>, +len: U32, +i: U32, +v: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Array<U32> & Sb:
  match k:
    case 0:
      (a, BFail{})
    case 1:
      esc.b.pair(strict, len, i, v, acc, key, stack, word(a, len, "\\u", (i + 6 : U32)))
    case 2:
      (a, esc.b.lone(strict, i, acc, key, stack))
    case _:
      (a, BEsc{(i + 6 : U32), w.cp(v, acc), key, stack})

def esc.b.u(strict: Bool, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>, r: Array<U32> & U32) -> Array<U32> & Sb:
  (a, +v) = r
  esc.b.u.of(u.class(v), strict, a, len, i, v, acc, key, stack)

# The escape whose backslash is at i.
def esc.b.one(strict: Bool, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>, r: Array<U32> & U32) -> Array<U32> & Sb:
  (a, +e) = r
  match e:
    case 117:
      esc.b.u(strict, len, i, acc, key, stack, hex4.b(a, len, (i + 2 : U32)))
    case _:
      +v = esc.simple(e)
      (a, Bool.pick(Sb, U32.is_eq(v, 99), BFail{}, BEsc{(i + 2 : U32), w.put(acc, v), key, stack}))

def esc.b.raw(+i: U32, +n: U32, key: Bool, stack: List<&1, Open>, r: Array<U32> & W) -> Array<U32> & Sb:
  (a, acc) = r
  (a, BEsc{(i + n : U32), acc, key, stack})

def esc.b.cp.if(ok: Bool, a: Array<U32>, +i: U32, +n: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Array<U32> & Sb:
  match ok:
    case True{}:
      esc.b.raw(i, n, key, stack, w.span.go(U32.to_nat(n), Bytes.peek(a, i), i, acc))
    case False{}:
      (a, BFail{})

# A valid UTF-8 sequence is already its shortest form, so its n bytes are kept.
def esc.b.cp(acc: W, key: Bool, stack: List<&1, Open>, +i: U32, r: Array<U32> & Cp) -> Array<U32> & Sb:
  (a, Cp{+c, +n}) = r
  esc.b.cp.if(U32.is_ne(n, 0), a, i, n, acc, key, stack)

# §7: unescaped chars below U+0020 are not allowed in a string.
def esc.b.ascii(strict: Bool, +c: U32, a: Array<U32>, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Array<U32> & Sb:
  match c:
    case 34:
      (a, str.b.done(key, w.done(acc), (i + 1 : U32), stack))
    case 92:
      esc.b.one(strict, len, i, acc, key, stack, pk(a, len, (i + 1 : U32)))
    case _:
      (a, Bool.pick(Sb, U32.is_lt(c, 32), BFail{}, BEsc{(i + 1 : U32), w.put(acc, c), key, stack}))

# Bytes from 128 start UTF-8 sequences; 256, the end of input, decodes to width 0.
def esc.b.at(ascii: Bool, strict: Bool, +c: U32, a: Array<U32>, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Array<U32> & Sb:
  match ascii:
    case True{}:
      esc.b.ascii(strict, c, a, len, i, acc, key, stack)
    case False{}:
      esc.b.cp(acc, key, stack, i, utf8.at(a, len, i, c))

# A string's bytes after its opening quote.
def esc.b(strict: Bool, r: Array<U32> & U32, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  esc.b.at(U32.is_lt(c, 128), strict, c, a, len, i, acc, key, stack)

def num.b.fin(+i: U32, stack: List<&1, Open>, r: Array<U32> & Bytes.Bytes) -> Array<U32> & Sb:
  (a, s) = r
  (a, BAfter{Num{s}, i, stack})

def num.b.stop(ok: Bool, a: Array<U32>, +i: U32, +start: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  match ok:
    case True{}:
      num.b.fin(i, stack, slice((i - start : U32), start, a))
    case False{}:
      (a, BFail{})

def num.b.if(stop: Bool, a: Array<U32>, +i: U32, +start: U32, +st: U32, +n: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  match stop:
    case True{}:
      num.b.stop(num.accepts(st), a, i, start, stack)
    case False{}:
      (a, BNum{(i + 1 : U32), start, n, stack})

def num.b(r: Array<U32> & U32, +i: U32, +start: U32, +st: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  +n = num.trans(st, c)
  num.b.if(U32.is_eq(n, 99), a, i, start, st, n, stack)

def lit.b(+i: U32, +n: U32, v: Val, stack: List<&1, Open>, r: Array<U32> & Bool) -> Array<U32> & Sb:
  (a, ok) = r
  match ok:
    case True{}:
      (a, BAfter{v, (i + n : U32), stack})
    case False{}:
      (a, BFail{})

def value.b(r: Array<U32> & U32, +len: U32, +i: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BValue{(i + 1 : U32), stack})
    case 9:
      (a, BValue{(i + 1 : U32), stack})
    case 10:
      (a, BValue{(i + 1 : U32), stack})
    case 13:
      (a, BValue{(i + 1 : U32), stack})
    case 91:
      (a, BFirst{(i + 1 : U32), OArr{Nil{}}, stack})
    case 123:
      (a, BFirst{(i + 1 : U32), OObj{Nil{}}, stack})
    case 34:
      (a, BEsc{(i + 1 : U32), w.new(), False{}, stack})
    case 116:
      lit.b(i, 4, Flag{True{}}, stack, word(a, len, "true", i))
    case 102:
      lit.b(i, 5, Flag{False{}}, stack, word(a, len, "false", i))
    case 110:
      lit.b(i, 4, Null{}, stack, word(a, len, "null", i))
    case _:
      (a, BNum{i, i, 0, stack})

# After "[" or "{": the closing bracket, or the first item.
def first.b.end(open: Open, +c: U32, +i: U32, stack: List<&1, Open>) -> Sb:
  match open:
    case OArr{xs}:
      Bool.pick(Sb, U32.is_eq(c, 93), BAfter{Arr{xs}, (i + 1 : U32), stack}, BFail{})
    case OObj{kvs}:
      Bool.pick(Sb, U32.is_eq(c, 125), BAfter{Obj{kvs}, (i + 1 : U32), stack}, BFail{})
    case OKey{kvs, k}:
      BFail{}

def first.b.open(open: Open, +i: U32, stack: List<&1, Open>) -> Sb:
  match open:
    case OArr{xs}:
      BValue{i, Con{OArr{xs}, stack}}
    case OObj{kvs}:
      BKey{i, Con{OObj{kvs}, stack}}
    case OKey{kvs, k}:
      BFail{}

def first.b(r: Array<U32> & U32, +i: U32, open: Open, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BFirst{(i + 1 : U32), open, stack})
    case 9:
      (a, BFirst{(i + 1 : U32), open, stack})
    case 10:
      (a, BFirst{(i + 1 : U32), open, stack})
    case 13:
      (a, BFirst{(i + 1 : U32), open, stack})
    case 93:
      (a, first.b.end(open, c, i, stack))
    case 125:
      (a, first.b.end(open, c, i, stack))
    case _:
      (a, first.b.open(open, i, stack))

def key.b(r: Array<U32> & U32, +i: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BKey{(i + 1 : U32), stack})
    case 9:
      (a, BKey{(i + 1 : U32), stack})
    case 10:
      (a, BKey{(i + 1 : U32), stack})
    case 13:
      (a, BKey{(i + 1 : U32), stack})
    case 34:
      (a, BEsc{(i + 1 : U32), w.new(), True{}, stack})
    case _:
      (a, BFail{})

def colon.b.top(k: Bytes.Bytes, +i: U32, stack: List<&1, Open>) -> Sb:
  match stack:
    case Nil{}:
      BFail{}
    case Con{OArr{xs}, up}:
      BFail{}
    case Con{OObj{kvs}, up}:
      BValue{i, Con{OKey{kvs, k}, up}}
    case Con{OKey{kvs, old}, up}:
      BFail{}

def colon.b(r: Array<U32> & U32, k: Bytes.Bytes, +i: U32, stack: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BColon{k, (i + 1 : U32), stack})
    case 9:
      (a, BColon{k, (i + 1 : U32), stack})
    case 10:
      (a, BColon{k, (i + 1 : U32), stack})
    case 13:
      (a, BColon{k, (i + 1 : U32), stack})
    case 58:
      (a, colon.b.top(k, (i + 1 : U32), stack))
    case _:
      (a, BFail{})

# A finished value joins its container.
def after.b(v: Val, +i: U32, stack: List<&1, Open>) -> Sb:
  match stack:
    case Nil{}:
      BEnd{v, i}
    case Con{OArr{xs}, up}:
      BSep{i, OArr{Con{v, xs}}, up}
    case Con{OObj{kvs}, up}:
      BFail{}
    case Con{OKey{kvs, k}, up}:
      BSep{i, OObj{Con{(k, v), kvs}}, up}

def sep.b.comma(open: Open, +i: U32, up: List<&1, Open>) -> Sb:
  match open:
    case OArr{xs}:
      BValue{i, Con{OArr{xs}, up}}
    case OObj{kvs}:
      BKey{i, Con{OObj{kvs}, up}}
    case OKey{kvs, k}:
      BFail{}

def sep.b.close(open: Open, +c: U32, +i: U32, up: List<&1, Open>) -> Sb:
  match open:
    case OArr{xs}:
      Bool.pick(Sb, U32.is_eq(c, 93), BAfter{Arr{List.reverse(&1, Val, xs)}, i, up}, BFail{})
    case OObj{kvs}:
      Bool.pick(Sb, U32.is_eq(c, 125), BAfter{Obj{List.reverse(&1, Bytes.Bytes & Val, kvs)}, i, up}, BFail{})
    case OKey{kvs, k}:
      BFail{}

# After an item: "," or the closing bracket.
def sep.b(r: Array<U32> & U32, +i: U32, open: Open, up: List<&1, Open>) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BSep{(i + 1 : U32), open, up})
    case 9:
      (a, BSep{(i + 1 : U32), open, up})
    case 10:
      (a, BSep{(i + 1 : U32), open, up})
    case 13:
      (a, BSep{(i + 1 : U32), open, up})
    case 44:
      (a, sep.b.comma(open, (i + 1 : U32), up))
    case _:
      (a, sep.b.close(open, c, (i + 1 : U32), up))

def end.b(r: Array<U32> & U32, v: Val, +i: U32) -> Array<U32> & Sb:
  (a, +c) = r
  match c:
    case 32:
      (a, BEnd{v, (i + 1 : U32)})
    case 9:
      (a, BEnd{v, (i + 1 : U32)})
    case 10:
      (a, BEnd{v, (i + 1 : U32)})
    case 13:
      (a, BEnd{v, (i + 1 : U32)})
    case 256:
      (a, BOk{v})
    case _:
      (a, BFail{})

# A run's end (a, i, c) to each step. The parts bind without + (bendlang/bend#1077).
def value.r(+len: U32, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, i, c) = r
  value.b((a, c), len, i, stack)

def level.r(depth: U32, r: Array<U32> & Sb) -> Array<U32> & Sb & U32:
  (a, sb) = r
  (a, sb, depth)

def first.at(a: Array<U32>, +c: U32, i: U32, +depth: U32, open: Open, stack: List<&1, Open>) -> Array<U32> & Sb & U32:
  level.r(Bool.pick(U32, U32.is_eq(c, 93) || U32.is_eq(c, 125), depth, (depth + 1 : U32)), first.b((a, c), i, open, stack))

def first.r(ok: Bool, +depth: U32, open: Open, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb & U32:
  match ok:
    case False{}:
      (a, i, c) = r
      (a, BFail{}, depth)
    case True{}:
      (a, i, c) = r
      first.at(a, c, i, depth, open, stack)

def first.limit(cap: U32, +depth: U32, open: Open, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb & U32:
  first.r(U32.is_lt(depth, cap), depth, open, stack, r)

def key.r(stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, i, c) = r
  key.b((a, c), i, stack)

def colon.r(k: Bytes.Bytes, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, i, c) = r
  colon.b((a, c), k, i, stack)

def num.r(+s: U32, +st: U32, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, i, c) = r
  num.b((a, c), i, s, st, stack)

def sep.at(a: Array<U32>, +c: U32, i: U32, +depth: U32, open: Open, up: List<&1, Open>) -> Array<U32> & Sb & U32:
  level.r(Bool.pick(U32, U32.is_eq(c, 93) || U32.is_eq(c, 125), (depth - 1 : U32), depth), sep.b((a, c), i, open, up))

def sep.r(+depth: U32, open: Open, up: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb & U32:
  (a, i, c) = r
  sep.at(a, c, i, depth, open, up)

def end.r(v: Val, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, i, c) = r
  end.b((a, c), v, i)

def esc.r.go(strict: Bool, +len: U32, +j: U32, c: U32, key: Bool, stack: List<&1, Open>, r: Array<U32> & W) -> Array<U32> & Sb:
  (a, acc) = r
  esc.b(strict, (a, c), len, j, acc, key, stack)

# The plain bytes from i to the run's end go onto acc in one loop.
def esc.r(strict: Bool, +len: U32, +i: U32, acc: W, key: Bool, stack: List<&1, Open>, r: Array<U32> & U32 & U32) -> Array<U32> & Sb:
  (a, +j, c) = r
  esc.r.go(strict, len, j, c, key, stack, w.span.go(U32.to_nat((j - i : U32)), Bytes.peek(a, i), i, acc))

# States 3, 5 and 8 take digits until the number's part ends.
def num.run(loop: Bool, +g: Nat, a: Array<U32>, +len: U32, +i: U32) -> Array<U32> & U32 & U32:
  match loop:
    case True{}:
      run(~digit, g, a, len, i)
    case False{}:
      pos(a, len, i)

# fuel: a step eats a byte, or ends a number, a value, or an opening bracket, so 4 * len + 4 steps are enough.
# g bounds each run of bytes; a run is at most len long.
def runb(+fuel: Nat, +g: Nat, r: Array<U32> & Sb & U32, +len: U32, +strict: Bool, +cap: U32) -> Maybe<&1, Val>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      (a, sb, depth) = r
      match sb:
        case BOk{v}:
          Some{v}
        case BFail{}:
          None{}
        case BValue{+i, stack}:
          runb(f, g, level.r(depth, value.r(len, stack, run(~is_ws, g, a, len, i))), len, strict, cap)
        case BFirst{+i, open, stack}:
          runb(f, g, first.limit(cap, depth, open, stack, run(~is_ws, g, a, len, i)), len, strict, cap)
        case BKey{+i, stack}:
          runb(f, g, level.r(depth, key.r(stack, run(~is_ws, g, a, len, i))), len, strict, cap)
        case BColon{k, +i, stack}:
          runb(f, g, level.r(depth, colon.r(k, stack, run(~is_ws, g, a, len, i))), len, strict, cap)
        case BEsc{+i, acc, k, stack}:
          runb(f, g, level.r(depth, esc.r(strict, len, i, acc, k, stack, run(~plain, g, a, len, i))), len, strict, cap)
        case BNum{+i, +s, +st, stack}:
          runb(f, g, level.r(depth, num.r(s, st, stack, num.run(U32.is_eq(st, 3) || U32.is_eq(st, 5) || U32.is_eq(st, 8), g, a, len, i))), len, strict, cap)
        case BAfter{v, +i, stack}:
          runb(f, g, (a, after.b(v, i, stack), depth), len, strict, cap)
        case BSep{+i, open, stack}:
          runb(f, g, sep.r(depth, open, stack, run(~is_ws, g, a, len, i)), len, strict, cap)
        case BEnd{v, +i}:
          runb(f, g, level.r(depth, end.r(v, run(~is_ws, g, a, len, i))), len, strict, cap)

# One JSON text in UTF-8, with RFC §8.2 surrogate replacement and input-sized depth.
def parse.bytes(b: Bytes.Bytes) -> Maybe<&1, Val>:
  Bytes.Bytes{+len, buf} = b
  +fuel = Nat.add(Nat.mul(U32.to_nat(len), 4n), 4n)
  runb(fuel, fuel, (buf, BValue{0, Nil{}}, 0), len, False{}, len)

# Strict UTF-8 JSON: reject lone surrogate escapes and more than cap nested
# arrays/objects, including empty containers. Scalars have depth zero.
# The limit is checked at each opening, before any contents are parsed.
def parse.strict.bytes(b: Bytes.Bytes, cap: U32) -> Maybe<&1, Val>:
  Bytes.Bytes{+len, buf} = b
  +fuel = Nat.add(Nat.mul(U32.to_nat(len), 4n), 4n)
  runb(fuel, fuel, (buf, BValue{0, Nil{}}, 0), len, True{}, cap)

# Unique object keys
# ------------------
# Key equality uses the decoded UTF-8 bytes. Each object's keys become
# fingerprints that are sorted and compared with their neighbours, so an object
# of n keys costs O(n log n) comparisons. The value keeps its field order.

# Reads from the last word down and prepends, so acc ends in index order.
def unique.print.go(n: Nat, r: Array<U32> & U32, +i: U32, acc: List<&2, U32>) -> Array<U32> & List<&2, U32>:
  match n:
    case 0n:
      (a, w) = r
      (a, acc)
    case 1n+p:
      (a, w) = r
      unique.print.go(p, Array.get(U32, a, (i - 1 : U32)), (i - 1 : U32), w <> acc)

def unique.print.fin(+len: U32, r: Array<U32> & List<&2, U32>) -> Bytes.Bytes & List<&2, U32>:
  (a, ws) = r
  (Bytes.Bytes{len, a}, len <> ws)

# The key back, and its fingerprint: the length, then its words. Bytes past the
# length are 0, so two keys are equal exactly when their fingerprints are.
def unique.print(k: Bytes.Bytes) -> Bytes.Bytes & List<&2, U32>:
  Bytes.Bytes{+len, buf} = k
  +n = Bytes.words(len)
  +i = (n - 1 : U32)
  unique.print.fin(len, unique.print.go(U32.to_nat(n), Array.get(U32, buf, i), i, Nil{}))

# Lexicographic order on fingerprints.
def unique.le(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} y <> yt:
      True{}
    case x <> xt Nil{}:
      False{}
    case +x <> xt +y <> yt:
      Bool.or(U32.is_lt(x, y), Bool.and(U32.is_eq(x, y), unique.le(xt, yt)))

# xs is sorted and prev <= each of xs, so prev equals x when x <= prev.
def unique.distinct(xs: List<&2, List<&2, U32>>, +prev: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> t:
      Bool.and(Bool.not(unique.le(x, prev)), unique.distinct(t, x))

def unique.sorted(xs: List<&2, List<&2, U32>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> t:
      unique.distinct(t, x)

# Whether one object's fingerprints are pairwise distinct.
def unique.check(keys: List<&2, List<&2, U32>>) -> Bool:
  unique.sorted(List.sort(~List<&2, U32>, ~unique.le, keys))

def unique.array.tail(tail: Val, head: Val, ok: Bool) -> Val & Bool & List<&2, List<&2, U32>>:
  match tail:
    case Arr{xs}:
      (Arr{Con{head, xs}}, ok, Nil{})
    case other:
      (other, False{}, Nil{})

def unique.array(head_result: Val & Bool & List<&2, List<&2, U32>>, tail_result: Val & Bool & List<&2, List<&2, U32>>) -> Val & Bool & List<&2, List<&2, U32>>:
  (head, head_ok, head_keys) = head_result
  (tail, tail_ok, tail_keys) = tail_result
  unique.array.tail(tail, head, Bool.and(head_ok, Bool.and(tail_ok, unique.check(head_keys))))

def unique.object.done(print: Bytes.Bytes & List<&2, U32>, head: Val, kvs: List<&1, Bytes.Bytes & Val>, ok: Bool, keys: List<&2, List<&2, U32>>) -> Val & Bool & List<&2, List<&2, U32>>:
  (key, fp) = print
  (Obj{Con{(key, head), kvs}}, ok, fp <> keys)

def unique.object.tail(tail: Val, key: Bytes.Bytes, head: Val, ok: Bool, keys: List<&2, List<&2, U32>>) -> Val & Bool & List<&2, List<&2, U32>>:
  match tail:
    case Obj{kvs}:
      unique.object.done(unique.print(key), head, kvs, ok, keys)
    case other:
      (other, False{}, Nil{})

def unique.object(key: Bytes.Bytes, head_result: Val & Bool & List<&2, List<&2, U32>>, tail_result: Val & Bool & List<&2, List<&2, U32>>) -> Val & Bool & List<&2, List<&2, U32>>:
  (head, head_ok, head_keys) = head_result
  (tail, tail_ok, tail_keys) = tail_result
  unique.object.tail(tail, key, head, Bool.and(head_ok, Bool.and(tail_ok, unique.check(head_keys))), tail_keys)

# The value back, whether every object nested inside it has unique keys, and
# the fingerprints of v's own keys when v is an object. The caller that holds
# the whole object checks those.
def unique.go(v: Val) -> Val & Bool & List<&2, List<&2, U32>>:
  match v:
    case Null{}:
      (Null{}, True{}, Nil{})
    case Flag{on}:
      (Flag{on}, True{}, Nil{})
    case Num{s}:
      (Num{s}, True{}, Nil{})
    case Str{s}:
      (Str{s}, True{}, Nil{})
    case Arr{Nil{}}:
      (Arr{Nil{}}, True{}, Nil{})
    case Arr{Con{head, tail}}:
      unique.array(unique.go(head), unique.go(Arr{tail}))
    case Obj{Nil{}}:
      (Obj{Nil{}}, True{}, Nil{})
    case Obj{(key, head) <> tail}:
      unique.object(key, unique.go(head), unique.go(Obj{tail}))

def unique.keys.fin(r: Val & Bool & List<&2, List<&2, U32>>) -> Val & Bool:
  (v, ok, keys) = r
  (v, Bool.and(ok, unique.check(keys)))

# Returns the value and whether every object's decoded keys are unique.
# This predicate checks keys. Syntax and depth limits belong to the parser.
def unique.keys(v: Val) -> Val & Bool:
  unique.keys.fin(unique.go(v))

def unique.answer(r: Val & Bool) -> Maybe<&1, Val>:
  (v, ok) = r
  match ok:
    case True{}:
      Some{v}
    case False{}:
      None{}

def unique.parsed(r: Maybe<&1, Val>) -> Maybe<&1, Val>:
  match r:
    case Some{v}:
      unique.answer(unique.keys(v))
    case None{}:
      None{}

# Strict UTF-8 JSON with the caller's depth cap and unique decoded object keys.
def parse.strict.unique.bytes(b: Bytes.Bytes, cap: U32) -> Maybe<&1, Val>:
  unique.parsed(parse.strict.bytes(b, cap))

# Access
# ------

def get.pick(v: Val, found: Maybe<&1, Val>, r: Bytes.Bytes & Bytes.Bytes & Bool) -> Bytes.Bytes & Maybe<&1, Val>:
  (k, key, same) = r
  (key, Bool.pick(Maybe<&1, Val>, same, Some{v}, found))

def get.step(k: Bytes.Bytes, v: Val, st: Bytes.Bytes & Maybe<&1, Val>) -> Bytes.Bytes & Maybe<&1, Val>:
  (key, found) = st
  get.pick(v, found, Bytes.eq(k, key))

def get.go(kvs: List<&1, Bytes.Bytes & Val>, st: Bytes.Bytes & Maybe<&1, Val>) -> Maybe<&1, Val>:
  match kvs:
    case Nil{}:
      (key, found) = st
      found
    case (k, v) <> t:
      get.go(t, get.step(k, v, st))

# §4: the value under key k of an object; the last one when k repeats, as most parsers do.
def get(v: Val, k: String) -> Maybe<&1, Val>:
  match v:
    case Obj{kvs}:
      get.go(kvs, (utf8(k), None{}))
    case Null{}:
      None{}
    case Flag{on}:
      None{}
    case Num{n}:
      None{}
    case Str{s}:
      None{}
    case Arr{xs}:
      None{}

def at.go(xs: List<&1, Val>, n: Nat) -> Maybe<&1, Val>:
  match xs:
    case Nil{}:
      None{}
    case Con{v, t}:
      match n:
        case 0n:
          Some{v}
        case 1n+p:
          at.go(t, p)

# Item n of an array.
def at(v: Val, n: Nat) -> Maybe<&1, Val>:
  match v:
    case Arr{xs}:
      at.go(xs, n)
    case Null{}:
      None{}
    case Flag{on}:
      None{}
    case Num{s}:
      None{}
    case Str{s}:
      None{}
    case Obj{kvs}:
      None{}

def u32.lead(zero: Bool, b: Bytes.Bytes) -> Maybe<&2, U32>:
  match zero:
    case True{}:
      None{}
    case False{}:
      Bytes.u32.read(b)

def u32.first(+len: U32, r: Array<U32> & U32) -> Maybe<&2, U32>:
  (a, c) = r
  u32.lead(Bool.and(U32.is_lt(1, len), U32.is_eq(c, 48)), Bytes.Bytes{len, a})

def u32.num(b: Bytes.Bytes) -> Maybe<&2, U32>:
  Bytes.Bytes{+len, a} = b
  u32.first(len, Bytes.peek(a, 0))

# At most nine digits with a sign, which fit a U32.
type Short is Type:
  Short{neg: Bool, n: U32}
  Long{text: Bytes.Bytes}

def short.go(n: Nat, ok: Bool, r: Array<U32> & U32, neg: Bool, +len: U32, +i: U32, +acc: U32) -> Short:
  match n ok:
    case _ False{}:
      (a, c) = r
      Long{Bytes.Bytes{len, a}}
    case 0n True{}:
      (a, c) = r
      Short{neg, acc}
    case 1n+p True{}:
      (a, +c) = r
      short.go(p, digit(c), Bytes.peek(a, (i + 1 : U32)), neg, len, (i + 1 : U32), (acc * 10 + (c - 48 : U32) : U32))

def short.at(neg: Bool, +len: U32, a: Array<U32>, +i: U32) -> Short:
  +n = (len - i : U32)
  short.go(U32.to_nat(n), Bool.and(U32.is_lt(0, n), U32.is_le(n, 9)), Bytes.peek(a, i), neg, len, i, 0)

def short.first(+len: U32, r: Array<U32> & U32) -> Short:
  (a, c) = r
  +neg = Bool.and(U32.is_eq(c, 45), U32.is_lt(0, len))
  short.at(neg, len, a, Bool.pick(U32, neg, 1, 0))

def short(b: Bytes.Bytes) -> Short:
  Bytes.Bytes{+len, a} = b
  short.first(len, Bytes.peek(a, 0))

def f32.of(w: Short) -> Maybe<&2, F32>:
  match w:
    case Short{True{}, n}:
      Some{F32.neg(U32.to_f32(n))}
    case Short{False{}, n}:
      Some{U32.to_f32(n)}
    case Long{b}:
      F32.read(Bytes.to_string(b))

# hi * 2^32 + lo is the digits as one integer, nd counts them from the first nonzero one,
# seen counts all of them, and k counts those after the point.
type Digits is Data:
  Digits{hi: U32, lo: U32, nd: U32, seen: U32, k: U32}

def digits.push(m: Digits, +v: U32, +point: U32) -> Digits:
  Digits{hi, +lo, +nd, seen, k} = m
  +t = (U32.and(lo, 65535) * 10 + v : U32)
  +u = (U32.shrn(lo, 16n) * 10 + U32.shrn(t, 16n) : U32)
  Digits{(hi * 10 + U32.shrn(u, 16n) : U32), U32.or(U32.shln(u, 16n), U32.and(t, 65535)),
    Bool.pick(U32, Bool.and(U32.is_eq(nd, 0), U32.is_eq(v, 0)), 0, (nd + 1 : U32)), (seen + 1 : U32), (k + point : U32)}

def digits.if(ok: Bool, m: Digits, c: U32, point: U32) -> Digits:
  match ok:
    case True{}:
      digits.push(m, (c - 48 : U32), point)
    case False{}:
      m

def f64.sign(neg: Bool, x: F64.F64) -> F64.F64:
  match neg:
    case True{}:
      F64.F64.neg(x)
    case False{}:
      x

def f64.scale(whole: Bool, +hi: U32, +lo: U32, nd: U32, eb: U32) -> F64.F64:
  match whole:
    case True{}:
      F64.F64.from_u32(lo)
    case False{}:
      F64.Rd.value(0, F64.Big.norm([U32.and(lo, 65535), U32.shrn(lo, 16n), U32.and(hi, 65535), U32.shrn(hi, 16n)]), nd, eb)

# Nineteen digits fit 64 bits. F64.read takes longer text, and refuses text that is not a number.
def f64.fits(ok: Bool, neg: Bool, b: Bytes.Bytes, +hi: U32, lo: U32, nd: U32, +eb: U32) -> Maybe<&2, F64.F64>:
  match ok:
    case True{}:
      Some{f64.sign(neg, f64.scale(Bool.and(U32.is_eq(hi, 0), U32.is_eq(eb, 1073741824)), hi, lo, nd, eb))}
    case False{}:
      F64.F64.read(Bytes.to_string(b))

# F64.Rd.value takes the decimal exponent plus 2^30.
def f64.done(ok: Bool, neg: Bool, b: Bytes.Bytes, m: Digits, down: Bool, e: U32) -> Maybe<&2, F64.F64>:
  Digits{hi, lo, +nd, seen, k} = m
  f64.fits(Bool.and(ok, Bool.and(U32.is_lt(0, seen), U32.is_le(nd, 19))), neg, b, hi, lo, nd, F64.Rd.done.eb(down, e, k))

def f64.exp.go(n: Nat, ok: Bool, r: Array<U32> & U32, neg: Bool, +len: U32, +i: U32, m: Digits, down: Bool, +e: U32) -> Maybe<&2, F64.F64>:
  match n ok:
    case _ False{}:
      (a, c) = r
      f64.done(False{}, neg, Bytes.Bytes{len, a}, m, down, e)
    case 0n True{}:
      (a, c) = r
      f64.done(True{}, neg, Bytes.Bytes{len, a}, m, down, e)
    case 1n+p True{}:
      (a, +c) = r
      f64.exp.go(p, digit(c), Bytes.peek(a, (i + 1 : U32)), neg, len, (i + 1 : U32), m, down, U32.min((e * 10 + (c - 48 : U32) : U32), 999999))

def f64.exp.at(+len: U32, a: Array<U32>, +i: U32, e: Bool, neg: Bool, m: Digits, down: Bool) -> Maybe<&2, F64.F64>:
  f64.exp.go(U32.to_nat((len - i : U32)), Bool.and(e, U32.is_lt(i, len)), Bytes.peek(a, i), neg, len, i, m, down, 0)

# c is the octet at i, after the letter e.
def f64.exp(+len: U32, r: Array<U32> & U32, +i: U32, e: Bool, neg: Bool, m: Digits) -> Maybe<&2, F64.F64>:
  (a, +c) = r
  +down = U32.is_eq(c, 45)
  f64.exp.at(len, a, Bool.pick(U32, Bool.or(down, U32.is_eq(c, 43)), (i + 1 : U32), i), e, neg, m, down)

# last is the octet before i. point is 1 after the point.
def f64.go(n: Nat, ok: Bool, r: Array<U32> & U32, neg: Bool, +len: U32, +i: U32, last: U32, m: Digits, +point: U32) -> Maybe<&2, F64.F64>:
  match n ok:
    case _ False{}:
      f64.exp(len, r, i, U32.is_eq(U32.or(last, 32), 101), neg, m)
    case 0n True{}:
      (a, c) = r
      f64.done(True{}, neg, Bytes.Bytes{len, a}, m, False{}, 0)
    case 1n+p True{}:
      (a, +c) = r
      +dot = Bool.and(U32.is_eq(c, 46), U32.is_eq(point, 0))
      f64.go(p, Bool.or(dot, digit(c)), Bytes.peek(a, (i + 1 : U32)), neg, len, (i + 1 : U32), c, digits.if(digit(c), m, c, point), Bool.pick(U32, dot, 1, point))

def f64.at(neg: Bool, +len: U32, a: Array<U32>, +i: U32) -> Maybe<&2, F64.F64>:
  f64.go(U32.to_nat((len - i : U32)), True{}, Bytes.peek(a, i), neg, len, i, 0, Digits{0, 0, 0, 0, 0}, 0)

def f64.first(+len: U32, r: Array<U32> & U32) -> Maybe<&2, F64.F64>:
  (a, c) = r
  +neg = Bool.and(U32.is_eq(c, 45), U32.is_lt(0, len))
  f64.at(neg, len, a, Bool.pick(U32, neg, 1, 0))

def f64.num(b: Bytes.Bytes) -> Maybe<&2, F64.F64>:
  Bytes.Bytes{+len, a} = b
  f64.first(len, Bytes.peek(a, 0))

# A number that is a whole U32, with no sign, fraction or exponent.
def u32(v: Val) -> Maybe<&2, U32>:
  match v:
    case Num{s}:
      u32.num(s)
    case Null{}:
      None{}
    case Flag{on}:
      None{}
    case Str{s}:
      None{}
    case Arr{xs}:
      None{}
    case Obj{kvs}:
      None{}

# The nearest F32 to a number, with Base F32.read.
def f32(v: Val) -> Maybe<&2, F32>:
  match v:
    case Num{s}:
      f32.of(short(s))
    case Null{}:
      None{}
    case Flag{on}:
      None{}
    case Str{s}:
      None{}
    case Arr{xs}:
      None{}
    case Obj{kvs}:
      None{}

# The nearest F64 to a number, as F64.read from bend-kit-f64 gives.
def f64(v: Val) -> Maybe<&2, F64.F64>:
  match v:
    case Num{s}:
      f64.num(s)
    case Null{}:
      None{}
    case Flag{on}:
      None{}
    case Str{s}:
      None{}
    case Arr{xs}:
      None{}
    case Obj{kvs}:
      None{}

# Encode
# ------

type Escape is Data:
  Quote{}
  Backslash{}
  Control{}
  Raw{}

def escape.role.of(q: Bool, b: Bool, ctl: Bool) -> Escape:
  match q b ctl:
    case True{} _ _:
      Quote{}
    case False{} True{} _:
      Backslash{}
    case False{} False{} True{}:
      Control{}
    case False{} False{} False{}:
      Raw{}

def escape.role(+c: U32) -> Escape:
  escape.role.of(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32))

def escape.control.code(+c: U32) -> U32:
  Bool.pick(U32, U32.is_eq(c, 9), 116, Bool.pick(U32, U32.is_eq(c, 10), 110, Bool.pick(U32, U32.is_eq(c, 13), 114, 117)))

def w.ctl(hex: Bool, code: U32, +c: U32, o: W) -> W:
  match hex:
    case True{}:
      w.put(w.put(w.put(w.put(w.put(w.put(o, 92), 117), 48), 48), w.hex(U32.shrn(c, 4n))), w.hex((c .&. 15 : U32)))
    case False{}:
      w.put(w.put(o, 92), code)

def w.esc.of(r: Escape, +c: U32, o: W) -> W:
  match r:
    case Quote{}:
      w.put(w.put(o, 92), 34)
    case Backslash{}:
      w.put(w.put(o, 92), 92)
    case Control{}:
      +code = escape.control.code(c)
      w.ctl(U32.is_eq(code, 117), code, c, o)
    case Raw{}:
      w.put(o, c)

# §7: quote, backslash and control chars are escaped. Other bytes are already UTF-8.
def w.esc.c(+c: U32, o: W) -> W:
  w.esc.of(escape.role(c), c, o)

def w.bytes.go(n: Nat, r: Array<U32> & U32, +i: U32, o: W) -> W:
  match n:
    case 0n:
      o
    case 1n+k:
      (a, +c) = r
      w.bytes.go(k, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), w.put(o, c))

def w.bytes(b: Bytes.Bytes, o: W) -> W:
  Bytes.Bytes{+len, buf} = b
  w.bytes.go(U32.to_nat(len), Bytes.peek(buf, 0), 0, o)

def w.str.go(n: Nat, r: Array<U32> & U32, +i: U32, o: W) -> W:
  match n:
    case 0n:
      w.put(o, 34)
    case 1n+k:
      (a, +c) = r
      w.str.go(k, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), w.esc.c(c, o))

# A quoted, escaped string.
def w.str(b: Bytes.Bytes, o: W) -> W:
  Bytes.Bytes{+len, buf} = b
  w.str.go(U32.to_nat(len), Bytes.peek(buf, 0), 0, w.put(o, 34))

# open: the container's first byte comes next; else a comma or its last byte.
def w.lead(open: Bool, +c: U32, o: W) -> W:
  match open:
    case True{}:
      w.put(o, c)
    case False{}:
      w.put(o, 44)

def w.close(open: Bool, +a: U32, +z: U32, o: W) -> W:
  match open:
    case True{}:
      w.put(w.put(o, a), z)
    case False{}:
      w.put(o, z)

def encb.go(v: Val, open: Bool, o: W) -> W:
  match v:
    case Null{}:
      w.text("null", o)
    case Flag{on}:
      match on:
        case True{}:
          w.text("true", o)
        case False{}:
          w.text("false", o)
    case Num{n}:
      w.bytes(n, o)
    case Str{s}:
      w.str(s, o)
    case Arr{xs}:
      match xs:
        case Nil{}:
          w.close(open, 91, 93, o)
        case Con{x, t}:
          encb.go(Arr{t}, False{}, encb.go(x, True{}, w.lead(open, 91, o)))
    case Obj{kvs}:
      match kvs:
        case Nil{}:
          w.close(open, 123, 125, o)
        case (k, x) <> t:
          encb.go(Obj{t}, False{}, encb.go(x, True{}, w.put(w.str(k, w.lead(open, 123, o)), 58)))

# Compact JSON in UTF-8, with object fields in their order.
def encode.bytes(v: Val) -> Bytes.Bytes:
  w.done(encb.go(v, True{}, w.new()))
