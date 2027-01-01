import Base
import ./huffman.bend as Huff
import ./huffman-step-proof.bend as Step
import ./huffman-step-table.bend as Table
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/string.bend as Str

def bit(+code: U32, at: Nat) -> U32:
  U32.and(U32.shrn(code, at), 1)

def emit(n: Nat, +code: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      rest
    case 1n+ +p:
      Con{bit(code, p), emit(p, code, rest)}

def next(m: Maybe<&2, Huff.Decoder>, +b: U32) -> Maybe<&2, Huff.Decoder>:
  Maybe.bind(&2, Huff.Decoder, Huff.Decoder, m, d => Huff.decode.bit(d, b))

def consume(xs: List<&2, U32>, m: Maybe<&2, Huff.Decoder>) -> Maybe<&2, Huff.Decoder>:
  match xs:
    case Nil{}:
      m
    case Con{b, t}:
      consume(t, next(m, b))

def drive(+n: Nat, +code: U32, m: Maybe<&2, Huff.Decoder>) -> Maybe<&2, Huff.Decoder>:
  Maybe.bind(&2, Huff.Decoder, Huff.Decoder, m, d => Huff.decode.step(n, code, d))

def zero(m: Maybe<&2, Huff.Decoder>, +code: U32) -> {drive(0n, code, m) == m : Maybe<&2, Huff.Decoder>}:
  match m:
    case None{}:
      {==}
    case Some{d}:
      {==}

def advance(m: Maybe<&2, Huff.Decoder>, +n: Nat, +code: U32) -> {drive(1n+n, code, m) == drive(n, code, next(m, bit(code, n))) : Maybe<&2, Huff.Decoder>}:
  match m:
    case None{}:
      {==}
    case Some{d}:
      {==}

def chunk(n: Nat, +code: U32, +rest: List<&2, U32>, +m: Maybe<&2, Huff.Decoder>) ->
    {consume(emit(n, code, rest), m) == consume(rest, drive(n, code, m)) : Maybe<&2, Huff.Decoder>}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Huff.Decoder>, drive(0n, code, m), m, zero(m, code)) : {consume(rest, m) == consume(rest, _) : Maybe<&2, Huff.Decoder>}
      {==}
    case 1n+ +p:
      %Equal.sym(Maybe<&2, Huff.Decoder>, drive(1n+p, code, m), drive(p, code, next(m, bit(code, p))), advance(m, p, code)) :
        {consume(emit(p, code, rest), next(m, bit(code, p))) == consume(rest, _) : Maybe<&2, Huff.Decoder>}
      chunk(p, code, rest, next(m, bit(code, p)))

def fresh(+c: U32, +rev: String, +ok: MNat.lt(U32.to_nat(c), 256n)) -> Step.One(c, rev):
  +i = U32.to_nat(c)
  +e = Lemmas.u32_to_nat_inj(U32.from_nat(i), c, Lemmas.u32_to_from_nat(i, Lemmas.u32_to_nat_lt(c)))
  %e : Step.One(_, rev)
  Step.select(256n, i, 0n, rev, ok, Table.certificate(rev))

def emit_code(c: Huff.Code, rest: List<&2, U32>) -> List<&2, U32>:
  Huff.Code{bits, width} = c
  emit(U32.to_nat(width), bits, rest)

def codes(s: String, rest: List<&2, U32>) -> List<&2, U32>:
  match s:
    case SNil{}:
      rest
    case SCon{Chr{c}, t}:
      emit_code(Huff.code(c), codes(t, rest))

def Octets(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, t}:
      MNat.lt(U32.to_nat(c), 256n) & Octets(t)

def code_chunk(+code: Huff.Code, +rev: String, +rest: List<&2, U32>) ->
    {consume(emit_code(code, rest), Some{Huff.Decoder{0, 0, rev}}) == consume(rest, Step.step(code, rev)) : Maybe<&2, Huff.Decoder>}:
  match code:
    case Huff.Code{bits, width}:
      chunk(U32.to_nat(width), bits, rest, Some{Huff.Decoder{0, 0, rev}})

def uncode(s: String, +rev: String, +rest: List<&2, U32>, ok: Octets(s)) ->
    {consume(codes(s, rest), Some{Huff.Decoder{0, 0, rev}}) ==
      consume(rest, Some{Huff.Decoder{0, 0, String.reverse.go(s, rev)}}) : Maybe<&2, Huff.Decoder>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (head, tail) = ok
      +state : Maybe<&2, Huff.Decoder> = Some{Huff.Decoder{0, 0, rev}}
      +new : String = SCon{Chr{c}, rev}
      %Equal.sym(Maybe<&2, Huff.Decoder>, consume(emit_code(Huff.code(c), codes(t, rest)), state),
          consume(codes(t, rest), Step.step(Huff.code(c), rev)), code_chunk(Huff.code(c), rev, codes(t, rest))) :
        {_ == consume(rest, Some{Huff.Decoder{0, 0, String.reverse.go(t, new)}}) : Maybe<&2, Huff.Decoder>}
      %Equal.sym(Maybe<&2, Huff.Decoder>, Step.step(Huff.code(c), rev), Some{Huff.Decoder{0, 0, new}}, fresh(c, rev, head)) :
        {consume(codes(t, rest), _) == consume(rest, Some{Huff.Decoder{0, 0, String.reverse.go(t, new)}}) : Maybe<&2, Huff.Decoder>}
      uncode(t, new, rest, tail)

def padding(n: Nat, +rev: String, ok: MNat.lt(n, 8n)) ->
    {Huff.decode.finish(consume(emit(n, 127, Nil{}), Some{Huff.Decoder{0, 0, rev}})) == Some{String.reverse(rev)} : Maybe<&2, String>}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+p:
      Empty.absurd({Huff.decode.finish(consume(emit(8n+p, 127, Nil{}), Some{Huff.Decoder{0, 0, rev}})) == Some{String.reverse(rev)} : Maybe<&2, String>},
        MNat.lt_zero(p)(ok))

def round(+s: String, +p: Nat, ok: Octets(s), padded: MNat.lt(p, 8n)) ->
    {Huff.decode.finish(consume(codes(s, emit(p, 127, Nil{})), Some{Huff.Decoder{0, 0, SNil{}}})) == Some{s} : Maybe<&2, String>}:
  +tail = emit(p, 127, Nil{})
  +rev = String.reverse(s)
  %Equal.sym(Maybe<&2, Huff.Decoder>, consume(codes(s, tail), Some{Huff.Decoder{0, 0, SNil{}}}),
      consume(tail, Some{Huff.Decoder{0, 0, rev}}), uncode(s, SNil{}, tail, ok)) :
    {Huff.decode.finish(_) == Some{s} : Maybe<&2, String>}
  %Equal.sym(String, s, String.reverse(String.reverse(s)), Str.internal_reverse_reverse(s)) :
    {Huff.decode.finish(consume(tail, Some{Huff.Decoder{0, 0, rev}})) == Some{_} : Maybe<&2, String>}
  padding(p, rev, padded)
