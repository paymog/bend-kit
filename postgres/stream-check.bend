import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def unhex(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{x}: x
    case None{}: Bytes.new(0)

def x(+h: String) -> Bytes.Bytes:
  unhex(Bytes.from_hex(h))

def hex.back(m: C.Back) -> String:
  Bytes.to_hex(C.encode.back(m))

# ---- splits: every message out, re-encoded, in order; "bad" or "fuel" marks a failure

def drain(f: Nat, r: C.Reader & C.Next, acc: String) -> C.Reader & String:
  match f:
    case 0n:
      (rd, n) = r
      (rd, acc ++ "fuel")
    case 1n+p:
      (rd, n) = r
      match n:
        case C.Got{m}:
          drain(p, C.next(rd), acc ++ hex.back(m))
        case C.Want{}:
          (rd, acc)
        case C.Bad{}:
          (rd, acc ++ "bad")

def split.c(+s: String, r: C.Reader & U32) -> String:
  (rd, +k) = r
  Bool.pick(String, U32.is_eq(k, 0), s, s ++ "left")

def split.b(r: C.Reader & String) -> String:
  (rd, s) = r
  split.c(s, C.pending(rd))

def split.a(rest: Bytes.Bytes, r: C.Reader & String) -> String:
  (rd, s) = r
  split.b(drain(16n, C.next(C.feed(rd, rest)), s))

def split.cut(+k: U32, +h: String, r: Bytes.Bytes & Bytes.Bytes) -> Bool:
  (whole, first) = r
  String.eq(split.a(Bytes.snd(Bytes.slice(whole, k, 4294967295)), drain(16n, C.next(C.feed(C.reader(), first)), "")), h)

# The first k bytes fed and drained, then the rest: the same messages as the whole stream, nothing left over.
def split.at(+h: String, +k: U32) -> Bool:
  split.cut(k, h, Bytes.slice(x(h), 0, k))

def splits.go(n: Nat, +h: String, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(split.at(h, k), splits.go(p, h, (k + 1 : U32)))

# Every split point, 0 through len.
def splits(+h: String) -> Bool:
  splits.go(U32.to_nat(((Bytes.count(h, 0) >> 1n) + 1 : U32)), h, 0)

# AuthenticationOk, ParameterStatus, BackendKeyData, ReadyForQuery.
def session() -> String:
  "52000000080000000053000000187365727665725f76657273696f6e0031362e34004b0000000c000004d20000162e5a0000000549"

# RowDescription, DataRow with a NULL, CommandComplete, ReadyForQuery.
def rows() -> String:
  "540000001b0001696400000040000001000000170004ffffffff000044000000100002000000023432ffffffff430000000d53454c4543542031005a0000000549"

