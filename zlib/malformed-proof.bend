import Base
import ./zlib.bend as Z
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def bad_result(f: Nat, -r: Bits.Reader, -out: Z.Out) -> {Z.inf.result(Z.inf.go(f, Z.inf.bad(Z.Br{r, False{}}, out))) == None{} : Maybe<&1, Z.Inflated>}:
  match f:
    case 0n:
      {==}
    case 1n+k:
      {==}

def got_reserved(f: Nat, +v: U32, +reserved: {U32.shr(v) == 3 : U32}, r: Bits.Reader & Maybe<&2, U32>, e: {Pair.snd(Bits.Reader, Maybe<&2, U32>, r) == Some{v} : Maybe<&2, U32>}, -out: Z.Out) -> {Z.inf.result(Z.inf.go(f, Z.inf.head(Z.br.got(False{}, r), out))) == None{} : Maybe<&1, Z.Inflated>}:
  match r:
    case Tuple{rd, +m}:
      %Equal.sym(Maybe<&2, U32>, m, Some{v}, e) : {Z.inf.result(Z.inf.go(f, Z.inf.head(Z.br.got(False{}, (rd, _)), out))) == None{} : Maybe<&1, Z.Inflated>}
      %Equal.sym(U32, U32.shr(v), 3, reserved) : {Z.inf.result(Z.inf.go(f, Z.inf.t0(U32.is_zero(_), Z.Br{rd, False{}}, out, U32.is_eq(U32.and(v, 1), 1), _))) == None{} : Maybe<&1, Z.Inflated>}
      bad_result(f, rd, out)

def reserved_go(f: Nat, rd: Bits.Reader, +v: U32, +reserved: {U32.shr(v) == 3 : U32}, e: {Pair.snd(Bits.Reader, Maybe<&2, U32>, Bits.Reader.lsb(rd, 3)) == Some{v} : Maybe<&2, U32>}, -out: Z.Out) -> {Z.inf.result(Z.inf.go(f, Z.Is{Z.Br{rd, False{}}, out, Z.MoHead{}, False{}})) == None{} : Maybe<&1, Z.Inflated>}:
  match f:
    case 0n:
      {==}
    case 1n+k:
      got_reserved(k, v, reserved, Bits.Reader.lsb(rd, 3), e, out)

def reserved_start(ok: Bool, +len: U32, buf: Array<U32>, +v: U32, +reserved: {U32.shr(v) == 3 : U32}, e: {Pair.snd(Bits.Reader, Maybe<&2, U32>, Bits.Reader.lsb(Bits.Reader.at(len, buf, 0n), 3)) == Some{v} : Maybe<&2, U32>}) -> {Z.inflate.out(Z.inf.start(ok, len, buf, 0)) == None{} : Maybe<&1, Bytes.Bytes>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Maybe<&1, Z.Inflated>, Maybe<&1, Bytes.Bytes>, Z.inflate.out, Z.inf.start(True{}, len, buf, 0), None{}, reserved_go(Nat.add(Nat.mul(Z.bits((len - 0 : U32)), 8n), 8n), Bits.Reader.at(len, buf, 0n), v, reserved, e, Z.Out{Array.new(U32, 0n, 0), 0, 0}))
