import Base
import ./json-encoder-utf8-proof.bend as Image
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-scalar-proof.bend as Scalar
import ../bits/field-proof.bend as Field
import ../json/hub/string-proof.bend as Quote
import ../json/hub/string-scan-proof.bend as Control
import bend-kit-json@0.7.3.3/json.bend as Json

def put(+c: U32,+xs: List<&2,U32>,+small: {U32.is_lt(c,128) == True{} : Bool},im: Image.Utf8Image<xs>) -> Image.Utf8Image<c <> xs>:
  Image.ascii(c,xs,small,Scalar.small(c,A.le.trans(c,128,55295,A.lt.le(c,128,small),{==})),im)

def code(t: Bool,n: Bool,r: Bool) ->
    {U32.is_lt(Bool.pick(U32,t,116,Bool.pick(U32,n,110,Bool.pick(U32,r,114,117))),128) == True{} : Bool}:
  match t n r:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def hex_under(lo: Bool,+c: U32,+bound: {U32.is_le(c,16) == True{} : Bool}) ->
    {U32.is_lt(Bool.pick(U32,lo,U32.add(48,c),U32.add(87,c)),128) == True{} : Bool}:
  match lo:
    case True{}: A.le.under(U32.add(48,c),64,128,A.tag.le(48,c,16,64,bound,{==},A.tag.nat(48,c,16,bound,{==})),{==})
    case False{}: A.le.under(U32.add(87,c),103,128,A.tag.le(87,c,16,103,bound,{==},A.tag.nat(87,c,16,bound,{==})),{==})

def lower(+c: U32) -> {U32.is_le(U32.and(c,15),16) == True{} : Bool}:
  A.lt.le(U32.and(c,15),16,A.u32.lt(U32.and(c,15),16,Field.mask_lt(c,4)))

def upper(+c: U32,small: {U32.is_lt(c,32) == True{} : Bool}) -> {U32.is_le(U32.shrn(c,4n),16) == True{} : Bool}:
  A.le.trans(U32.shrn(c,4n),2,16,A.shift.le(c,32,4n,15n,{==},A.lt.le(c,32,small)),{==})

def ctl(hex: Bool,+k: U32,+c: U32,+xs: List<&2,U32>,k_small: {U32.is_lt(k,128) == True{} : Bool},c_small: {U32.is_lt(c,32) == True{} : Bool},
    im: Image.Utf8Image<xs>) -> Image.Utf8Image<Quote.emit.control.of(hex,k,c,xs)>:
  match hex:
    case False{}: put(92,k <> xs,{==},put(k,xs,k_small,im))
    case True{}:
      +a = U32.shrn(c,4n)
      +b = U32.and(c,15)
      +hi = Json.w.hex(a)
      +lo = Json.w.hex(b)
      +low = put(lo,xs,hex_under(U32.is_lt(b,10),b,lower(c)),im)
      +rest = put(hi,lo <> xs,hex_under(U32.is_lt(a,10),a,upper(c,c_small)),low)
      put(92,117 <> 48 <> 48 <> hi <> lo <> xs,{==},
        put(117,48 <> 48 <> hi <> lo <> xs,{==},put(48,48 <> hi <> lo <> xs,{==},put(48,hi <> lo <> xs,{==},rest))))

def emit(r: Json.Escape,+c: U32,+xs: List<&2,U32>,+small: {U32.is_lt(c,128) == True{} : Bool},
    role: {Json.escape.role(c) == r : Json.Escape},im: Image.Utf8Image<xs>) -> Image.Utf8Image<Quote.emit.of(r,c,xs)>:
  match r:
    case Json.Quote{}: put(92,34 <> xs,{==},put(34,xs,{==},im))
    case Json.Backslash{}: put(92,92 <> xs,{==},put(92,xs,{==},im))
    case Json.Raw{}: put(c,xs,small,im)
    case Json.Control{}:
      +k = Json.escape.control.code(c)
      ctl(U32.is_eq(k,117),k,c,xs,code(U32.is_eq(c,9),U32.is_eq(c,10),U32.is_eq(c,13)),
        Control.ctl.inv(U32.is_eq(c,34),U32.is_eq(c,92),U32.is_lt(c,32),c,{==},role),im)
