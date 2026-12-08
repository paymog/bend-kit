import Base
import ./zlib.bend as Z
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./bit-proof.bend as B
import ../bytes/canonical-model.bend as BM
import ../bits/position-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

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

def fit_le(+len: U32, +at: U32, +width: U32, +h: {Bytes.fits(len, at, width) == True{} : Bool}) -> N.le(Nat.add(U32.to_nat(at), U32.to_nat(width)), U32.to_nat(len)):
  +W = U32.to_nat(width)
  +A = U32.to_nat(at)
  +L = U32.to_nat(len)
  +z = (len - width : U32)
  +c1 = U32.is_le(width, len)
  +c2 = U32.is_le(at, z)
  +hw : N.le(W, L) = (%Lemmas.u32_is_le_nat(width, len) : {_ == True{} : Bool}; BM.and_left(c1, c2, h))
  +ha : N.le(A, U32.to_nat(z)) = (%Lemmas.u32_is_le_nat(at, z) : {_ == True{} : Bool}; BM.and_right(c1, c2, h))
  +sub = Nat.sub(L, W)
  +hs = P.le_right_rw(A, sub, U32.to_nat(z), Equal.sym(Nat, U32.to_nat(z), sub, Lemmas.u32_sub_nat(len, width, hw)), ha)
  +e = Equal.trans(Nat, Nat.add(sub, W), Nat.add(W, sub), L, N.add_comm(sub, W), N.add_sub_of_le(W, L, hw))
  P.le_right_rw(Nat.add(A, W), L, Nat.add(sub, W), Equal.sym(Nat, Nat.add(sub, W), L, e), N.add_le_add_right(A, sub, W, hs))

def short_footer(c: Bool, +len: U32, +at: U32, +e: {Bytes.fits(len, at, 8) == c : Bool}, +hs: N.lt(U32.to_nat(len), Nat.add(U32.to_nat(at), 8n))) -> {Bytes.fits(len, at, 8) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      +L = U32.to_nat(len)
      +K = Nat.add(U32.to_nat(at), 8n)
      Empty.absurd({Bytes.fits(len, at, 8) == False{} : Bool}, N.lt_irrefl(L)(N.lt_of_lt_of_le(L, K, L, hs, fit_le(len, at, 8, e))))

def trail_short(out: Bytes.Bytes, +len: U32, -buf: Array<U32>, +at: U32, +hs: N.lt(U32.to_nat(len), Nat.add(U32.to_nat(at), 8n))) -> {Z.gz.trail(Some{Z.Inflated{out, Bytes.Bytes{len, buf}, at}}) == None{} : Maybe<&1, Z.Member>}:
  match out:
    case Bytes.Bytes{+n, src}:
      %Equal.sym(Bool, Bytes.fits(len, at, 8), False{}, short_footer(Bytes.fits(len, at, 8), len, at, {==}, hs)) : {Z.gz.trail.if(_, n, Bytes.Bytes{n, src}, Bytes.Bytes{len, buf}, at) == None{} : Maybe<&1, Z.Member>}
      {==}

def gz_fail(f: Nat) -> {Z.gz.go(f, Z.GzBad{}) == None{} : Maybe<&1, Bytes.Bytes>}:
  match f:
    case 0n:
      {==}
    case 1n+k:
      {==}

def gz_bad_member(f: Nat, -src: Bytes.Bytes, e: {Z.gz.member(src, 0) == None{} : Maybe<&1, Z.Member>}) -> {Z.gz.go(f, Z.GzMore{Bytes.Bytes{0, Array.new(U32, 0n, 0)}, src, 0}) == None{} : Maybe<&1, Bytes.Bytes>}:
  match f:
    case 0n:
      {==}
    case 1n+k:
      %Equal.sym(Maybe<&1, Z.Member>, Z.gz.member(src, 0), None{}, e) : {Z.gz.go(k, Z.gz.step(_, Bytes.Bytes{0, Array.new(U32, 0n, 0)})) == None{} : Maybe<&1, Bytes.Bytes>}
      gz_fail(k)

def gz_truncated(+len: U32, -buf: Array<U32>, +at: U32, out: Bytes.Bytes, eh: {Z.wrap.read(Bytes.Bytes{len, buf}, 0, 32) == (Bytes.Bytes{len, buf}, Some{559903}) : Bytes.Bytes & Maybe<&2, U32>}, ed: {Z.inflate.at(Bytes.Bytes{len, buf}, 10) == Some{Z.Inflated{out, Bytes.Bytes{len, buf}, at}} : Maybe<&1, Z.Inflated>}, +short: N.lt(U32.to_nat(len), Nat.add(U32.to_nat(at), 8n))) -> {Z.gunzip(Bytes.Bytes{len, buf}) == None{} : Maybe<&1, Bytes.Bytes>}:
  -src : Bytes.Bytes = Bytes.Bytes{len, buf}
  em : {Z.gz.member(src, 0) == None{} : Maybe<&1, Z.Member>} = (
    %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(src, 0, 32), (src, Some{559903}), eh) : {Z.gz.head(0, _) == None{} : Maybe<&1, Z.Member>}
    %Equal.sym(Maybe<&1, Z.Inflated>, Z.inflate.at(src, 10), Some{Z.Inflated{out, src, at}}, ed) : {Z.gz.trail(_) == None{} : Maybe<&1, Z.Member>}
    trail_short(out, len, buf, at, short))
  gz_bad_member(Nat.add(Z.bits(len), 1n), src, em)
