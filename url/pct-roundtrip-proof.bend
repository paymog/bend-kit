import Base
import ./url.bend as U
import ./pct-hex-proof.bend as H
import ../bytes/append-proof.bend as P
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Octets(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}: +Sigma<N.lt(U32.to_nat(c), 256n), _ => Octets(tail)>

def spelling(+c: U32, keep: Bool, tail: String) -> String:
  match keep:
    case True{}: SCon{Chr{c}, tail}
    case False{}: SCon{Chr{37}, SCon{Chr{U.hexn(U.hexhi(c))}, SCon{Chr{U.hexn(U.hexlo(c))}, tail}}}

def Lit(+st: String) -> U.Pd & String:
  (U.PdLit{}, st)

def Dec(+src: String, +a: String) -> Maybe<&2, String>:
  U.pct.decode.go(src, Lit(a))

def Escaped(+c: U32, +tail: String, +a: String) -> Data:
  {Dec(spelling(c, False{}, tail), a) == Dec(tail, SCon{Chr{c}, a}) : Maybe<&2, String>}

def escaped(+c: U32, +tail: String, +a: String, h: N.lt(U32.to_nat(c), 256n)) -> Escaped(c, tail, a):
  +hi = U.hexhi(c)
  +lo = U.hexlo(c)
  %Equal.sym(Maybe<&2, U32>, U.unhex(U.hexn(hi)), Some{hi}, H.digit(hi, H.hi(c, h))) :
    {U.pct.decode.go(SCon{Chr{U.hexn(lo)}, tail}, U.pct.hi(_, a)) == Dec(tail, SCon{Chr{c}, a}) : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, U32>, U.unhex(U.hexn(lo)), Some{lo}, H.digit(lo, H.lo(c))) :
    {U.pct.decode.go(tail, U.pct.lo(hi, _, a)) == Dec(tail, SCon{Chr{c}, a}) : Maybe<&2, String>}
  %H.recombine(c) : {Dec(tail, SCon{Chr{U32.add(U32.mul(hi, 16), lo)}, a}) == Dec(tail, SCon{Chr{_}, a}) : Maybe<&2, String>}
  {==}

def not.pct(+c: U32, same: Bool, e: {U32.is_eq(c, 37) == same : Bool}, keep: {U.path_ok(c) == True{} : Bool}) -> {same == False{} : Bool}:
  match same:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        B.false_ne_true(Equal.trans(Bool, False{}, U.path_ok(c), True{},
          Equal.cong(U32, Bool, x => U.path_ok(x), 37, c, Equal.sym(U32, c, 37, P.u32_eq_true(c, 37, e))), keep)))
 

def token(+c: U32, keep: Bool, +tail: String, +acc: String, e: {U.path_ok(c) == keep : Bool}, h: N.lt(U32.to_nat(c), 256n)) ->
  {Dec(spelling(c, keep, tail), acc) == Dec(tail, SCon{Chr{c}, acc}) : Maybe<&2, String>}:
  match keep:
    case False{}: escaped(c, tail, acc, h)
    case True{}:
      %Equal.sym(Bool, U32.is_eq(c, 37), False{}, not.pct(c, U32.is_eq(c, 37), {==}, e)) :
        {U.pct.decode.go(tail, U.pct.lit(c, acc, _)) == Dec(tail, SCon{Chr{c}, acc}) : Maybe<&2, String>}
      {==}

def Prefix(+wire: String, +raw: String) -> Type:
  @+tail:String -> {Dec(String.reverse.go(wire, tail), SNil{}) == Dec(tail, raw) : Maybe<&2, String>}

def rev.push(+c: U32, keep: Bool, +a: String, +tail: String) ->
  {String.reverse.go(U.pct.enc.push(c, a, keep), tail) == String.reverse.go(a, spelling(c, keep, tail)) : String}:
  match keep:
    case False{}: {==}
    case True{}: {==}

def extend(+c: U32, +wire: String, +raw: String, h: N.lt(U32.to_nat(c), 256n), read: Prefix(wire, raw)) ->
  Prefix(U.pct.enc.push(c, wire, U.path_ok(c)), SCon{Chr{c}, raw}):
  +tail =>
    +b = U.path_ok(c)
    +text = spelling(c, b, tail)
    %Equal.sym(String, String.reverse.go(U.pct.enc.push(c, wire, b), tail), String.reverse.go(wire, text), rev.push(c, b, wire, tail)) :
      {Dec(_, SNil{}) == Dec(tail, SCon{Chr{c}, raw}) : Maybe<&2, String>}
    Equal.trans(Maybe<&2, String>, Dec(String.reverse.go(wire, text), SNil{}), Dec(text, raw), Dec(tail, SCon{Chr{c}, raw}), read(text), token(c, b, tail, raw, {==}, h))

def walk(+s: String, +wire: String, +raw: String, h: Octets(s), read: Prefix(wire, raw)) ->
  {U.pct.decode(U.pct.enc.path(s, wire)) == Some{String.reverse.go(raw, s)} : Maybe<&2, String>}:
  match s:
    case SNil{}: read(SNil{})
    case SCon{Chr{+c}, +tail}:
      (byte, rest) = h
      walk(tail, U.pct.enc.push(c, wire, U.path_ok(c)), SCon{Chr{c}, raw}, rest, extend(c, wire, raw, byte, read))

def roundtrip(+s: String, h: Octets(s)) -> {U.pct.decode(U.pct.encode_path(s)) == Some{s} : Maybe<&2, String>}:
  walk(s, SNil{}, SNil{}, h, +tail => {==})
