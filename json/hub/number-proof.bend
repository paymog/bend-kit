# Generated from json/number-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import ../number-proof.bend as Shared

def next(xs: List<&2, U32>, +st: U32) -> U32:
  match xs:
    case Nil{}:
      99
    case c <> t:
      Json.num.trans(st, c)

def valid(xs: List<&2, U32>, +st: U32) -> Data:
  match xs:
    case Nil{}:
      {Json.num.accepts(st) == True{} : Bool}
    case +c <> t:
      Sigma<&2, &2, {U32.is_eq(Json.num.trans(st, c), 99) == False{} : Bool}, h => valid(t, Json.num.trans(st, c))>

def boundary(xs: List<&2, U32>, +st: U32, +rest: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      {99 == next(rest, st) : U32}
    case c <> t:
      boundary(t, Json.num.trans(st, c), rest)

def stop.delimiter(d: Shared.Delimiter, +st: U32) -> {99 == next(Shared.delimiter(d), st) : U32}:
  match d:
    case Shared.AtEof{}:
      {==}
    case Shared.AtComma{tail}:
      Shared.stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))
    case Shared.AtBracket{tail}:
      Shared.stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))
    case Shared.AtBrace{tail}:
      Shared.stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))

def boundary.delimiter(xs: List<&2, U32>, +st: U32, +d: Shared.Delimiter) -> boundary(xs, st, Shared.delimiter(d)):
  match xs:
    case Nil{}:
      stop.delimiter(d, st)
    case c <> t:
      boundary.delimiter(t, Json.num.trans(st, c), d)
