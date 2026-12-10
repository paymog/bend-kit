import Base
import ./bits.bend as B

def metadata(xs: List<&2, B.Encoding>) -> List<&2, B.Code>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{B.Encoding{s, k, code}, t}:
      Con{B.Code{s, k}, metadata(t)}

def keep(zero: Bool, s: U32, k: U32, acc: List<&2, B.Code>) -> List<&2, B.Code>:
  match zero:
    case True{}:
      acc
    case False{}:
      Con{B.Code{s, k}, acc}

def select(xs: List<&2, B.Code>, acc: List<&2, B.Code>) -> List<&2, B.Code>:
  match xs:
    case Nil{}:
      List.reverse(&2, B.Code, acc)
    case Con{B.Code{s, +k}, t}:
      select(t, keep(U32.is_eq(k, 0), s, k, acc))

def reverse_metadata(xs: List<&2, B.Encoding>, +acc: List<&2, B.Encoding>) ->
    {metadata(List.reverse.go(&2, B.Encoding, xs, acc)) == List.reverse.go(&2, B.Code, metadata(xs), metadata(acc)) : List<&2, B.Code>}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Encoding{sym, len, val}, t}:
      reverse_metadata(t, Con{B.Encoding{sym, len, val}, acc})

def stored(+sym: U32, +len: U32, +t: List<&2, B.Code>, +acc: List<&2, B.Encoding>, r: Array<U32> & U32,
    next: @a: Array<U32> -> @xs: List<&2, B.Encoding> ->
      {metadata(B.encode.go(t, (a, xs))) == select(t, metadata(xs)) : List<&2, B.Code>}) ->
    {metadata(B.encode.go(t, B.encode.put(sym, len, acc, r))) == select(t, Con{B.Code{sym, len}, metadata(acc)}) : List<&2, B.Code>}:
  (a, +value) = r
  next(Array.set(U32, a, len, U32.add(value, 1)), Con{B.Encoding{sym, len, value}, acc})

def step(zero: Bool, +sym: U32, +len: U32, +t: List<&2, B.Code>, n: Array<U32>, +acc: List<&2, B.Encoding>,
    next: @a: Array<U32> -> @xs: List<&2, B.Encoding> ->
      {metadata(B.encode.go(t, (a, xs))) == select(t, metadata(xs)) : List<&2, B.Code>}) ->
    {metadata(B.encode.go(t, B.encode.one(zero, sym, len, (n, acc)))) == select(t, keep(zero, sym, len, metadata(acc))) : List<&2, B.Code>}:
  match zero:
    case True{}:
      next(n, acc)
    case False{}:
      stored(sym, len, t, acc, Array.get(U32, n, len), next)

def go(xs: List<&2, B.Code>, st: Array<U32> & List<&2, B.Encoding>) ->
    {metadata(B.encode.go(xs, st)) == select(xs, metadata(Pair.snd(Array<U32>, List<&2, B.Encoding>, st))) : List<&2, B.Code>}:
  match xs st:
    case Nil{} Tuple{n, acc}:
      reverse_metadata(acc, Nil{})
    case Con{B.Code{+sym, +len}, +t} Tuple{n, +acc}:
      step(U32.is_eq(len, 0), sym, len, t, n, acc, a => ys => go(t, (a, ys)))

def output(m: Maybe<&2, List<&2, B.Encoding>>) -> List<&2, B.Code>:
  match m:
    case None{}:
      Nil{}
    case Some{xs}:
      metadata(xs)

def accepted(m: Maybe<&2, List<&2, B.Encoding>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{xs}:
      True{}

def validate_next(+xs: List<&2, B.Code>, r: Array<U32> & Bool) ->
    {output(B.encode.next(xs, r)) == Bool.pick(List<&2, B.Code>, accepted(B.encode.next(xs, r)), select(xs, Nil{}), Nil{}) : List<&2, B.Code>}:
  match r:
    case (n, False{}):
      {==}
    case (n, True{}):
      go(xs, (n, Nil{}))

def validate_width(allowed: Bool, +xs: List<&2, B.Code>) ->
    {output(B.encode.short(allowed, xs)) == Bool.pick(List<&2, B.Code>, accepted(B.encode.short(allowed, xs)), select(xs, Nil{}), Nil{}) : List<&2, B.Code>}:
  match allowed:
    case False{}:
      {==}
    case True{}:
      validate_next(xs, B.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), 0)))

def encode_codes(+xs: List<&2, B.Code>) ->
    {output(B.Huff.encode_codes(xs)) == Bool.pick(List<&2, B.Code>, accepted(B.Huff.encode_codes(xs)), select(xs, Nil{}), Nil{}) : List<&2, B.Code>}:
  validate_width(U32.is_le(B.lens.max(xs, 0), 16), xs)
