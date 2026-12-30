import Base
import ../encoding/encoding.bend as E
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../encoding/utf8-encode-proof.bend as Encode
import ../encoding/utf8-decode-proof.bend as Decode
import ../encoding/utf8-spec.bend as Spec
import bend-kit-encoding@0.6.3.0/encoding.bend as H
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The encoding laws use the checkout module, but runner pins the hub module.
def out(o: E.Out) -> H.Out:
  E.Out{a, n, w} = o
  H.Out{a, n, w}

def size.same(+s: String, +n: U32) -> {E.utf8.size(s, n) == H.utf8.size(s, n) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      size.same(t, U32.add(n, E.utf8.width(c)))

def push3.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push3(c, E.Out{a, n, w}, b)) == H.utf8.push3(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push2.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push2(c, E.Out{a, n, w}, b)) == H.utf8.push2(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      push3.same(U32.is_lt(c, 65536), c, a, n, w)

def push.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push(c, E.Out{a, n, w}, b)) == H.utf8.push(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      push2.same(U32.is_lt(c, 2048), c, a, n, w)

def encode.go(+s: String, o: E.Out) -> {out(E.utf8.encode.go(s, o)) == H.utf8.encode.go(s, out(o)) : H.Out}:
  match s o:
    case SNil{} E.Out{a, n, w}:
      {==}
    case SCon{Chr{+c}, +t} E.Out{a, +n, +w}:
      x : E.Out = E.utf8.push(c, E.Out{a, n, w}, U32.is_lt(c, 128))
      %push.same(U32.is_lt(c, 128), c, a, n, w) : {out(E.utf8.encode.go(t, x)) == H.utf8.encode.go(t, _) : H.Out}
      encode.go(t, x)

def done.same(o: E.Out) -> {E.done(o) == H.done(out(o)) : Bytes.Bytes}:
  match o:
    case E.Out{a, n, w}:
      {==}

def encode.same(+s: String) -> {E.utf8.encode(s) == H.utf8.encode(s) : Bytes.Bytes}:
  %size.same(s, 0) : {E.utf8.encode(s) == H.done(H.utf8.encode.go(s, H.Out{Bytes.alloc(_), 0, 0})) : Bytes.Bytes}
  %encode.go(s, E.Out{Bytes.alloc(E.utf8.size(s, 0)), 0, 0}) :
    {E.utf8.encode(s) == H.done(_) : Bytes.Bytes}
  done.same(E.utf8.encode.go(s, E.Out{Bytes.alloc(E.utf8.size(s, 0)), 0, 0}))

# Relate the pinned decoder to the same WHATWG model as the checkout.
def state(s: Spec.Decoder) -> H.Utf8:
  Spec.State{n, lo, hi, cp, text} = s
  H.Utf8{n, lo, hi, cp, text}

def lead.high(bad: Bool, +b: U32, +text: String) ->
    {state(Spec.lead.non_ascii(bad, b, text)) == H.utf8.lead.high(b, text, bad) : H.Utf8}:
  match bad:
    case True{}:
      {==}
    case False{}:
      {==}

def lead(ascii: Bool, +b: U32, +text: String) ->
    {state(Spec.lead(ascii, b, text)) == H.utf8.lead(b, text, ascii) : H.Utf8}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      lead.high(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, text)

def more(last: Bool, +n: U32, +cp: U32, +text: String) ->
    {state(Spec.advance(last, n, cp, text)) == H.utf8.more(U32.sub(n, 1), cp, text, last) : H.Utf8}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def cont(ok: Bool, +n: U32, +cp: U32, +b: U32, +text: String) ->
    {state(Spec.continuation(ok, b, n, cp, text)) == H.utf8.cont.in(n, cp, b, text, ok) : H.Utf8}:
  match ok:
    case True{}:
      more(U32.is_eq(n, 1), n, (cp * 64 + U32.and(b, 63) : U32), text)
    case False{}:
      lead(U32.is_lt(b, 128), b, Spec.emit(65533, text))

def step(idle: Bool, +n: U32, +lo: U32, +hi: U32, +cp: U32, +b: U32, +text: String) ->
    {state(Spec.handle(idle, b, n, lo, hi, cp, text)) == H.utf8.step.if(n, lo, hi, cp, b, text, idle) : H.Utf8}:
  match idle:
    case True{}:
      lead(U32.is_lt(b, 128), b, text)
    case False{}:
      cont(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), n, cp, b, text)

def step.same(+s: Spec.Decoder, +b: U32) -> {state(Spec.step(s, b)) == H.utf8.step.st(state(s), b) : H.Utf8}:
  match s:
    case Spec.State{+n, lo, hi, cp, text}:
      step(U32.is_eq(n, 0), n, lo, hi, cp, b, text)

def finish.if(idle: Bool, +text: String) ->
    {String.reverse(Bool.pick(String, idle, text, Spec.emit(65533, text))) == H.utf8.finish.if(idle, text) : String}:
  match idle:
    case True{}:
      {==}
    case False{}:
      {==}

def finish.same(+s: Spec.Decoder) -> {Spec.finish(s) == H.utf8.finish(state(s)) : String}:
  match s:
    case Spec.State{n, lo, hi, cp, text}:
      finish.if(U32.is_eq(n, 0), text)

def decode.go(k: Nat, r: Array<U32> & U32, +i: U32, +s: Spec.Decoder) ->
    {Spec.decode.from(Spec.read(k, r, i), s) == H.utf8.decode.go(k, r, i, state(s)) : String}:
  match k r:
    case 0n Tuple{a, b}:
      finish.same(s)
    case 1n+t Tuple{a, +b}:
      +j = U32.add(i, 1)
      next = Bytes.peek(a, j)
      %step.same(s, b) : {Spec.decode.from(Spec.read(t, next, j), Spec.step(s, b)) == H.utf8.decode.go(t, next, j, _) : String}
      decode.go(t, next, j, Spec.step(s, b))

def decode.same(b: Bytes.Bytes) -> {Spec.decode(Spec.octets(b)) == H.utf8.decode(b) : String}:
  match b:
    case Bytes.Bytes{n, a}:
      decode.go(U32.to_nat(n), Bytes.peek(a, 0), 0, Spec.idle(SNil{}))

def round(+s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(Spec.encode(s)), 3n), limit), valid: Spec.scalars(s)) ->
    {H.utf8.decode(H.utf8.encode(s)) == s : String}:
  %encode.same(s) : {H.utf8.decode(_) == s : String}
  %decode.same(E.utf8.encode(s)) : {_ == s : String}
  %Decode.agrees(E.utf8.encode(s)) : {_ == s : String}
  Round.roundtrip(s, limit, fit, bound, valid)

def packed(+s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(Spec.encode(s)), 0n), limit)) ->
    {H.utf8.encode(s) == Bytes.from_string(Spec.encode(s)) : Bytes.Bytes}:
  %encode.same(s) : {_ == Bytes.from_string(Spec.encode(s)) : Bytes.Bytes}
  Encode.agrees(s, limit, fit, bound)
