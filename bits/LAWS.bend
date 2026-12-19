import Base
import ./bits.bend as Bits
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as NatProof
import ./huff-count-nat-proof.bend as HuffCount
import ./huff-kraft.bend as Kraft
import ./huff-length-proof.bend as HuffLen
import ./huff-encoding-proof.bend as HuffMeta
import ./huff-roundtrip-input.bend as HuffInput

type F is Data:
  F{n: U32, v: U32}

def put(msb: Bool, w: Bits.Writer, +n: U32, +v: U32) -> Bits.Writer:
  match msb:
    case True{}:
      Bits.Writer.msb(w, n, v)
    case False{}:
      Bits.Writer.lsb(w, n, v)

def puts(fs: List<&2, F>, +msb: Bool, w: Bits.Writer) -> Bits.Writer:
  match fs:
    case Nil{}:
      w
    case Con{F{+n, +v}, t}:
      puts(t, msb, put(msb, w, n, v))

def get.at(msb: Bool, r: Bits.Reader, +n: U32) -> Bits.Reader & Maybe<&2, U32>:
  match msb:
    case True{}:
      Bits.Reader.msb(r, n)
    case False{}:
      Bits.Reader.lsb(r, n)

def prefix_bits(fs: List<&2, F>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{F{n, v}, t}:
      Nat.add(U32.to_nat(U32.min(n, 32)), prefix_bits(t))

def read_nat(r: Bits.Reader & Maybe<&2, U32>) -> Maybe<&2, Nat>:
  match r:
    case (rd, None{}):
      None{}
    case (rd, Some{v}):
      Some{U32.to_nat(v)}

def read_after_skip(msb: Bool, n: U32, r: Bits.Reader & Bool) -> Maybe<&2, Nat>:
  (rd, ok) = r
  read_nat(get.at(msb, rd, n))

def read_after_write_at(+msb: Bool, +n: U32, +v: U32, w: Bits.Writer) -> Maybe<&2, Nat>:
  Bits.Writer{buf, dep, +pos, last} = w
  read_after_skip(msb, n, Bits.Reader.skip(
    Bits.Reader.new(Bits.Writer.finish(put(msb, Bits.Writer{buf, dep, pos, last}, n, v))), pos))

def read_after_write(+msb: Bool, +fs: List<&2, F>, +n: U32, +v: U32) -> Maybe<&2, Nat>:
  read_after_write_at(msb, n, v, puts(fs, msb, Bits.Writer.new()))

law lsb_read_after_write:
  for +fs: List<&2, F>
  for +n: U32
  for +v: U32
  for width: {Nat.is_le(U32.to_nat(n), 32n) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Nat.add(prefix_bits(fs), U32.to_nat(n)), 31n), Lemmas.pow2(35n)) == True{} : Bool}
  {read_after_write(False{}, fs, n, v) == Some{Nat.mod(U32.to_nat(v), Lemmas.pow2(U32.to_nat(n)))} : Maybe<&2, Nat>}

law msb_read_after_write:
  for +fs: List<&2, F>
  for +n: U32
  for +v: U32
  for width: {Nat.is_le(U32.to_nat(n), 32n) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Nat.add(prefix_bits(fs), U32.to_nat(n)), 31n), Lemmas.pow2(35n)) == True{} : Bool}
  {read_after_write(True{}, fs, n, v) == Some{Nat.mod(U32.to_nat(v), Lemmas.pow2(U32.to_nat(n)))} : Maybe<&2, Nat>}

# The histogram must fit U32 counts; only nonzero lengths use packed symbol slots.
law huff_roundtrip:
  for +msb: Bool
  for +lens: List<&2, U32>
  for +es: List<&2, Bits.Encoding>
  for +limit: Nat
  for word: {Lemmas.pow2(32n) == limit : Nat}
  for +cap: Nat
  for ptr: {Lemmas.pow2(U32.to_nat(27)) == cap : Nat}
  for +fuel_cap: Nat
  for fuel: {Lemmas.pow2(16n) == fuel_cap : Nat}
  for heap: NatProof.lt(List.length(&2, U32, lens), limit)
  for +encoded: {Bits.Huff.encode_lens(lens) == Some{es} : Maybe<&2, List<&2, Bits.Encoding>>}
  for fits: HuffInput.FitsCodes(HuffMeta.select(Bits.codes(lens, 0), Nil{}))
  {enc.roundtrip(msb, lens) == HuffInput.symbols(HuffMeta.select(Bits.codes(lens, 0), Nil{}), Nil{}) : List<&2, Maybe<&2, U32>>}

def huff(+msb: Bool, +lens: List<&2, U32>) -> Maybe<&1, Bits.Huff>:
  Bits.Huff.from_lens(msb, lens)

def dec.push(acc: List<&2, Maybe<&2, U32>>, r: Bits.Huff & Bits.Reader & Maybe<&2, U32>) -> Bits.Huff & Bits.Reader & List<&2, Maybe<&2, U32>>:
  (h, rd, x) = r
  (h, rd, Con{x, acc})

def dec.step(st: Bits.Huff & Bits.Reader & List<&2, Maybe<&2, U32>>) -> Bits.Huff & Bits.Reader & List<&2, Maybe<&2, U32>>:
  (h, rd, acc) = st
  dec.push(acc, Bits.Huff.decode(h, rd))

# k symbols decoded in turn.
def dec.go(k: Nat, st: Bits.Huff & Bits.Reader & List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match k:
    case 0n:
      (h, rd, acc) = st
      List.reverse(&2, Maybe<&2, U32>, acc)
    case 1n+p:
      dec.go(p, dec.step(st))

def dec(k: Nat, m: Maybe<&1, Bits.Huff>, b: Bytes.Bytes) -> List<&2, Maybe<&2, U32>>:
  match m:
    case None{}:
      Nil{}
    case Some{h}:
      dec.go(k, (h, Bits.Reader.new(b), Nil{}))

def built(m: Maybe<&1, Bits.Huff>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{h}:
      True{}

# Zero lengths use no slots. A length l from 1 to 16 uses 2^(16-l).
def kraft_ok(+xs: List<&2, Bits.Code>, slots: Nat) -> Bool:
  Bool.and(HuffLen.lengths(xs), Nat.is_le(Kraft.demand(~List<&2, Bits.Code>, ~HuffCount.nat_tally, 17n, xs, 0n), slots))

law huff_lens_valid:
  for +msb: Bool
  for +lens: List<&2, U32>
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for +slots: Nat
  for capacity: {Kraft.capacity(17n, 1n) == slots : Nat}
  for fit: NatProof.lt(List.length(&2, U32, lens), limit)
  {built(Bits.Huff.from_lens(msb, lens)) == kraft_ok(Bits.codes(lens, 0), slots) : Bool}

def enc.puts(xs: List<&2, Bits.Encoding>, +msb: Bool, w: Bits.Writer) -> Bits.Writer:
  match xs:
    case Nil{}:
      w
    case Con{e, t}:
      enc.puts(t, msb, Bits.Writer.code(msb, w, e))

def enc.roundtrip.codes(m: Maybe<&2, List<&2, Bits.Encoding>>, +msb: Bool, +lens: List<&2, U32>) -> List<&2, Maybe<&2, U32>>:
  match m:
    case None{}:
      Nil{}
    case Some{+xs}:
      dec(List.length(&2, Bits.Encoding, xs), huff(msb, lens), Bits.Writer.finish(enc.puts(xs, msb, Bits.Writer.new())))

def enc.roundtrip(+msb: Bool, +lens: List<&2, U32>) -> List<&2, Maybe<&2, U32>>:
  enc.roundtrip.codes(Bits.Huff.encode_lens(lens), msb, lens)
