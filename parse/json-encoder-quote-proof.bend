import Base
import ./json-encoder-utf8-proof.bend as Image
import ./json-encoder-utf8-high-proof.bend as High
import ./json-encoder-utf8-ascii-proof.bend as Ascii
import ./json-context-cursor-proof.bend as Cursor
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/hub/string-proof.bend as Quote
import bend-kit-json@0.7.3.3/json.bend as Json

def point(ascii: Bool,+c: U32,+s: String,+tail: List<&2,U32>,+test: {U32.is_lt(c,128) == ascii : Bool},+scalar: Utf8.scalar(c),
    replay: Image.Utf8Image<Quote.quoted.body(Wire.bytes(s),tail)>) ->
    Image.Utf8Image<Quote.quoted.body(Wire.bytes(SCon{Chr{c},s}),tail)>:
  match ascii:
    case True{}:
      +raw : String = SCon{Chr{c},s}
      +xs = Wire.bytes(s)
      +r = Quote.quoted.body(xs,tail)
      +left = Quote.emit(c,r)
      +right = Quote.quoted.body(Wire.bytes(raw),tail)
      +eq = Equal.cong(List<&2,U32>,List<&2,U32>,x => Quote.quoted.body(x,tail),c <> xs,Wire.bytes(raw),
        Equal.sym(List<&2,U32>,Wire.bytes(raw),c <> xs,Cursor.byte_lit(c,s,test)))
      Image.move(left,right,eq,Ascii.emit(Json.escape.role(c),c,r,test,{==},replay))
    case False{}:
      +single : String = SCon{Chr{c},SNil{}}
      +raw : String = SCon{Chr{c},s}
      +head = Wire.bytes(single)
      +xs = Wire.bytes(s)
      +r = Quote.quoted.body(xs,tail)
      +left = List.append(&2,U32,head,r)
      +right = Quote.quoted.body(Wire.bytes(raw),tail)
      +start = List.append(&2,U32,head,xs)
      +packed = Quote.quoted.body(start,tail)
      +e : {right == packed : List<&2,U32>} = Equal.cong(List<&2,U32>,List<&2,U32>,x => Quote.quoted.body(x,tail),Wire.bytes(raw),start,Image.bytes_append(single,s))
      +replay_eq = Equal.trans(List<&2,U32>,right,packed,left,e,High.preserve(head,xs,tail,High.codepoint(c,test,scalar)))
      Image.move(left,right,Equal.sym(List<&2,U32>,right,left,replay_eq),Image.concat(head,r,Image.Utf8Image{single,(scalar,Unit{}),{==}},replay))

def body(s: String,+tail: List<&2,U32>,valid: Utf8.scalars(s),im: Image.Utf8Image<tail>) -> Image.Utf8Image<Quote.quoted.body(Wire.bytes(s),tail)>:
  match s:
    case SNil{}: Ascii.put(34,tail,{==},im)
    case SCon{Chr{+c},+rest}:
      (scalar,remaining) = valid
      point(U32.is_lt(c,128),c,rest,tail,{==},scalar,body(rest,tail,remaining,im))

def quote(+xs: List<&2,U32>,+tail: List<&2,U32>,original: Image.Utf8Image<xs>,im: Image.Utf8Image<tail>) ->
    Image.Utf8Image<Quote.quoted(xs,tail)>:
  Image.Utf8Image{+s,valid,wire} = original
  %wire : Image.Utf8Image<Quote.quoted(_,tail)>
  Ascii.put(34,Quote.quoted.body(Wire.bytes(s),tail),{==},body(s,tail,valid,im))
