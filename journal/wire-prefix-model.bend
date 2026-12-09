import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/bytes.bend as Local

def Octets() -> Data:
  List<&2, U32>

def Records() -> Data:
  List<&2, Octets()>

def written(rs: List<&1, Bytes.Bytes>) -> Octets():
  match rs:
    case Nil{}:
      Nil{}
    case Con{p, more}:
      W.cat(Wire.codes(Bytes.to_string(J.frame(p))), written(more))

def payloads(rs: List<&1, Bytes.Bytes>) -> Records():
  match rs:
    case Nil{}:
      Nil{}
    case Con{p, more}:
      Con{Wire.codes(Bytes.to_string(p)), payloads(more)}

def valid(rs: List<&1, Bytes.Bytes>, +limit: Nat) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{Bytes.Bytes{len, buf}, tail}:
      ({Local.canonical(Local.Bytes{len, buf}) == True{} : Bool} &
       N.lt(Nat.add(12n+U32.to_nat(len), 3n), limit)) & valid(tail, limit)

def width(+xs: Octets()) -> Nat:
  Nat.add(12n, W.len(xs))

def raw_frame(+xs: Octets()) -> Octets():
  +n = U32.from_nat(W.len(xs))
  Wire.wire_header(n, U32.not(n), J.list.crc(xs), xs)

def raw(rs: Records()) -> Octets():
  match rs:
    case Nil{}:
      Nil{}
    case Con{p, more}:
      W.cat(raw_frame(p), raw(more))

type Prefix is Data:
  Prefix{records: Records(), tail: J.Tail, offset: Nat}

def add_record(+p: Octets(), r: Prefix) -> Prefix:
  Prefix{rs, tail, offset} = r
  Prefix{Con{p, rs}, tail, Nat.add(width(p), offset)}

def choose(whole: Bool, +p: Octets(), next: Unit -> Prefix) -> Prefix:
  match whole:
    case False{}:
      Prefix{Nil{}, J.Torn{}, 0n}
    case True{}:
      add_record(p, next(Unit{}))

# The expected committed records are defined by writer boundaries, not the parser.
def expected(rs: Records(), +cut: Nat) -> Prefix:
  match rs cut:
    case Nil{} _:
      Prefix{Nil{}, J.Clean{}, 0n}
    case Con{p, more} 0n:
      Prefix{Nil{}, J.Clean{}, 0n}
    case Con{+p, more} 1n+ +k:
      choose(Nat.is_le(width(p), 1n+k), p, _ => expected(more, Nat.sub(1n+k, width(p))))

def records(prefix: Prefix) -> Records():
  Prefix{rs, _, _} = prefix
  rs
