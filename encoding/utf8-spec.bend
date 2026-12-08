import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# WHATWG Encoding §8.1.1, in replacement mode. This is the UTF-8
# decoder itself, so an encoded U+FEFF is retained as a scalar.
type Decoder is Data:
  State{need: U32, lower: U32, upper: U32, value: U32, reversed: String}

def idle(out: String) -> Decoder:
  State{0, 128, 191, 0, out}

def emit(c: U32, out: String) -> String:
  SCon{Chr{c}, out}

def start(lo: U32, hi: U32, need: U32, cp: U32, out: String) -> Decoder:
  State{need, lo, hi, cp, out}

def lead.need(+b: U32) -> U32:
  Bool.pick(U32, U32.is_lt(b, 224), 1, Bool.pick(U32, U32.is_lt(b, 240), 2, 3))

def lead.lower(+b: U32) -> U32:
  Bool.pick(U32, U32.is_eq(b, 224), 160, Bool.pick(U32, U32.is_eq(b, 240), 144, 128))

def lead.upper(+b: U32) -> U32:
  Bool.pick(U32, U32.is_eq(b, 237), 159, Bool.pick(U32, U32.is_eq(b, 244), 143, 191))

def lead.payload(n: U32, b: U32) -> U32:
  U32.and(b, U32.shrn(63, U32.to_nat(n)))

def lead.pending(+b: U32, out: String) -> Decoder:
  +n = lead.need(b)
  start(lead.lower(b), lead.upper(b), n, lead.payload(n, b), out)

def lead.non_ascii(bad: Bool, b: U32, out: String) -> Decoder:
  match bad:
    case True{}:
      idle(emit(65533, out))
    case False{}:
      lead.pending(b, out)

def lead(ascii: Bool, +b: U32, out: String) -> Decoder:
  match ascii:
    case True{}:
      idle(emit(b, out))
    case False{}:
      lead.non_ascii(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, out)

def advance(last: Bool, need: U32, c: U32, out: String) -> Decoder:
  match last:
    case True{}:
      idle(emit(c, out))
    case False{}:
      start(128, 191, (need - 1 : U32), c, out)

def continuation(ok: Bool, +b: U32, +need: U32, cp: U32, out: String) -> Decoder:
  match ok:
    case False{}:
      # Restore b to the input queue, then handle it in the idle state.
      lead(U32.is_lt(b, 128), b, emit(65533, out))
    case True{}:
      advance(U32.is_eq(need, 1), need, (cp * 64 + U32.and(b, 63) : U32), out)

def handle(is_idle: Bool, +b: U32, need: U32, lo: U32, hi: U32, cp: U32, out: String) -> Decoder:
  match is_idle:
    case True{}:
      lead(U32.is_lt(b, 128), b, out)
    case False{}:
      continuation(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, need, cp, out)

def step(s: Decoder, +b: U32) -> Decoder:
  State{+need, lo, hi, cp, out} = s
  handle(U32.is_eq(need, 0), b, need, lo, hi, cp, out)

def finish(s: Decoder) -> String:
  State{need, lo, hi, cp, +out} = s
  String.reverse(Bool.pick(String, U32.is_eq(need, 0), out, emit(65533, out)))

# Reading the octets is separate from the decoder transitions.
def read(n: Nat, r: Array<U32> & U32, +i: U32) -> String:
  match n:
    case 0n:
      SNil{}
    case 1n+p:
      (a, b) = r
      emit(b, read(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32)))

def octets(b: Bytes.Bytes) -> String:
  Bytes.Bytes{len, a} = b
  read(U32.to_nat(len), Bytes.peek(a, 0), 0)

def decode.from(s: String, st: Decoder) -> String:
  match s:
    case SNil{}:
      finish(st)
    case SCon{Chr{b}, t}:
      decode.from(t, step(st, b))

def decode(s: String) -> String:
  decode.from(s, idle(SNil{}))

# RFC 3629 §3: lead tags followed by six-bit continuation digits.
def digit(c: U32, shift: Nat) -> U32:
  (128 + U32.and(U32.shrn(c, shift), 63) : U32)

def one(c: U32, tail: String) -> String:
  emit(c, tail)

def two(+c: U32, tail: String) -> String:
  emit((192 + U32.shrn(c, 6n) : U32), emit(digit(c, 0n), tail))

def three(+c: U32, tail: String) -> String:
  emit((224 + U32.shrn(c, 12n) : U32), emit(digit(c, 6n), emit(digit(c, 0n), tail)))

def four(+c: U32, tail: String) -> String:
  emit((240 + U32.shrn(c, 18n) : U32), emit(digit(c, 12n), emit(digit(c, 6n), emit(digit(c, 0n), tail))))

def point.three(small: Bool, c: U32, tail: String) -> String:
  match small:
    case True{}:
      three(c, tail)
    case False{}:
      four(c, tail)

def point.two(small: Bool, +c: U32, tail: String) -> String:
  match small:
    case True{}:
      two(c, tail)
    case False{}:
      point.three(U32.is_lt(c, 65536), c, tail)

def point(ascii: Bool, +c: U32, tail: String) -> String:
  match ascii:
    case True{}:
      one(c, tail)
    case False{}:
      point.two(U32.is_lt(c, 2048), c, tail)

def encode(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, t}:
      point(U32.is_lt(c, 128), c, encode(t))

def scalar(+c: U32) -> Data:
  +Sigma<{U32.is_le(c, 1114111) == True{} : Bool},
    _ => {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}>

def scalars(s: String) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, t}:
      +Sigma<scalar(c), _ => scalars(t)>
