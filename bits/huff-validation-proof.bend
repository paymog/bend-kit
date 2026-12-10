import Base
import ./bits.bend as Bits
import ./LAWS.bend as Laws

def encoded(m: Maybe<&2, List<&2, Bits.Encoding>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{xs}:
      True{}

def next(msb: Bool, max: U32, +xs: List<&2, Bits.Code>, r: Array<U32> & Bool) ->
    {Laws.built(Bits.build.next(msb, max, xs, r)) == encoded(Bits.encode.next(xs, r)) : Bool}:
  match r:
    case (t, True{}):
      {==}
    case (t, False{}):
      {==}

def short(ok: Bool, msb: Bool, max: U32, +xs: List<&2, Bits.Code>) ->
    {Laws.built(Bits.build.short(ok, msb, max, xs)) == encoded(Bits.encode.short(ok, xs)) : Bool}:
  match ok:
    case True{}:
      next(msb, max, xs, Bits.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, Bits.count(xs, Array.new(U32, 5n, 0)), 0)))
    case False{}:
      {==}

def codes(+msb: Bool, +xs: List<&2, Bits.Code>) ->
    {Laws.built(Bits.Huff.from_codes(msb, xs)) == encoded(Bits.Huff.encode_codes(xs)) : Bool}:
  +max = Bits.lens.max(xs, 0)
  short(U32.is_le(max, 16), msb, max, xs)

def lens(msb: Bool, lens: List<&2, U32>) ->
    {Laws.built(Bits.Huff.from_lens(msb, lens)) == encoded(Bits.Huff.encode_lens(lens)) : Bool}:
  codes(msb, Bits.codes(lens, 0))
