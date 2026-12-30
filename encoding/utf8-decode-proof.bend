import Base
import ./utf8-chunks-proof.bend as Chunks
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ./encoding.bend as Enc
import ./utf8-spec.bend as Spec
import ./utf8-scalar-proof.bend as Scalar

def state(s: Spec.Decoder) -> Enc.Utf8:
  match s:
    case Spec.State{need, lo, hi, cp, out}:
      Enc.Utf8{need, lo, hi, cp, Chunks.points(out)}

def lead.high(bad: Bool, +b: U32, +out: String) ->
    {Enc.utf8.lead.high(b, Chunks.points(out), bad) == state(Spec.lead.non_ascii(bad, b, out)) : Enc.Utf8}:
  match bad:
    case True{}:
      {==}
    case False{}:
      {==}

def lead(ascii: Bool, +b: U32, +out: String) ->
    {Enc.utf8.lead(b, Chunks.points(out), ascii) == state(Spec.lead(ascii, b, out)) : Enc.Utf8}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      lead.high(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, out)

def advance(last: Bool, +n: U32, +cp: U32, +out: String) ->
    {Enc.utf8.more((n - 1 : U32), cp, Chunks.points(out), last) == state(Spec.advance(last, n, cp, out)) : Enc.Utf8}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def continuation(ok: Bool, +b: U32, +n: U32, +cp: U32, +out: String) ->
    {Enc.utf8.cont.in(n, cp, b, Chunks.points(out), ok) == state(Spec.continuation(ok, b, n, cp, out)) : Enc.Utf8}:
  match ok:
    case True{}:
      advance(U32.is_eq(n, 1), n, (cp * 64 + U32.and(b, 63) : U32), out)
    case False{}:
      lead(U32.is_lt(b, 128), b, Spec.emit(65533, out))

def handle(idle: Bool, +b: U32, +n: U32, +lo: U32, +hi: U32, +cp: U32, +out: String) ->
    {Enc.utf8.step.if(n, lo, hi, cp, b, Chunks.points(out), idle) == state(Spec.handle(idle, b, n, lo, hi, cp, out)) : Enc.Utf8}:
  match idle:
    case True{}:
      lead(U32.is_lt(b, 128), b, out)
    case False{}:
      continuation(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, n, cp, out)

def step(+s: Spec.Decoder, +b: U32) ->
    {Enc.utf8.step.st(state(s), b) == state(Spec.step(s, b)) : Enc.Utf8}:
  match s:
    case Spec.State{n, lo, hi, cp, out}:
      handle(U32.is_eq(n, 0), b, n, lo, hi, cp, out)

def finish.if(idle: Bool, +out: String) ->
    {Enc.utf8.finish.if(idle, Chunks.points(out)) == String.reverse(Bool.pick(String, idle, out, Spec.emit(65533, out))) : String}:
  match idle:
    case True{}:
      Chunks.finish(out)
    case False{}:
      Chunks.finish(Spec.emit(65533, out))

def finish(+s: Spec.Decoder) -> {Enc.utf8.finish(state(s)) == Spec.finish(s) : String}:
  match s:
    case Spec.State{n, lo, hi, cp, out}:
      finish.if(U32.is_eq(n, 0), out)

def Total(+actual: String, +expected: String) -> Type:
  {actual == expected : String} & Spec.scalars(actual)

def go(n: Nat, r: Array<U32> & U32, +i: U32, +st: Spec.Decoder, good: Scalar.Good(st)) ->
    Total(Enc.utf8.decode.go(n, r, i, state(st)), Spec.decode.from(Spec.read(n, r, i), st)):
  match n:
    case 0n:
      (a, b) = r
      +e = finish(st)
      (e, (%Equal.sym(String, Enc.utf8.finish(state(st)), Spec.finish(st), e) : Spec.scalars(_); Scalar.finish(st, good)))
    case 1n+p:
      (a, +b) = r
      %Equal.sym(Enc.Utf8, Enc.utf8.step.st(state(st), b), state(Spec.step(st, b)), step(st, b)) :
        Total(Enc.utf8.decode.go(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), _), Spec.decode.from(Spec.read(1n+p, (a, b), i), st))
      go(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), Spec.step(st, b), Scalar.step(st, b, good))

def total(b: Bytes.Bytes) -> Total(Enc.utf8.decode(b), Spec.decode(Spec.octets(b))):
  match b:
    case Bytes.Bytes{len, a}:
      go(U32.to_nat(len), Bytes.peek(a, 0), 0, Spec.idle(SNil{}), Scalar.initial())

def agreement(-actual: String, -expected: String, proof: Total(actual, expected)) -> {actual == expected : String}:
  (e, valid) = proof
  e

def agrees(b: Bytes.Bytes) -> {Enc.utf8.decode(b) == Spec.decode(Spec.octets(b)) : String}:
  agreement(Enc.utf8.decode(b), Spec.decode(Spec.octets(b)), total(b))
