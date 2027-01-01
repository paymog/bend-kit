# Generated from json/list-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../structure-proof.bend as Tree
import ../number-proof.bend as Num
import ./string-proof.bend as Text
import ./number-proof.bend as Num2

def emit.token(t: Tree.Token, tail: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Tree.ScalarOf{Tree.SNull{}}:
      110 <> 117 <> 108 <> 108 <> tail
    case Tree.ScalarOf{Tree.SFlag{True{}}}:
      116 <> 114 <> 117 <> 101 <> tail
    case Tree.ScalarOf{Tree.SFlag{False{}}}:
      102 <> 97 <> 108 <> 115 <> 101 <> tail
    case Tree.ScalarOf{Tree.SNumber{s}}:
      Num.joining(s, tail)
    case Tree.ScalarOf{Tree.SText{s}}:
      Text.quoted(s, tail)
    case Tree.BeginArray{}:
      91 <> tail
    case Tree.EndArray{}:
      93 <> tail
    case Tree.BeginObject{}:
      123 <> tail
    case Tree.EndObject{}:
      125 <> tail
    case Tree.Comma{}:
      44 <> tail
    case Tree.Colon{}:
      58 <> tail

def render(ts: List<&2, Tree.Token>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      Nil{}
    case t <> tail:
      emit.token(t, render(tail))

def encode(v: Tree.Value) -> List<&2, U32>:
  render(Tree.emit(v, True{}, Nil{}))

def NumberBoundary(-xs: List<&2, U32>) -> Type:
  @+s: List<&2, U32> -> Num2.boundary(s, 0, xs)

def valid.array.tail(xs: List<&2, Tree.Value>, +tail: List<&2, Tree.Token>, +s: List<&2, U32>) -> Num2.boundary(s, 0, render(Tree.emit(Tree.ArrayOf{xs}, False{}, tail))):
  match xs:
    case Nil{}:
      Num2.boundary.delimiter(s, 0, Num.AtBracket{render(tail)})
    case h <> t:
      Num2.boundary.delimiter(s, 0, Num.AtComma{render(Tree.emit(h, True{}, Tree.emit(Tree.ArrayOf{t}, False{}, tail)))})

def valid.object.tail(xs: List<&2, Tree.Field>, +tail: List<&2, Tree.Token>, +s: List<&2, U32>) -> Num2.boundary(s, 0, render(Tree.emit(Tree.ObjectOf{xs}, False{}, tail))):
  match xs:
    case Nil{}:
      Num2.boundary.delimiter(s, 0, Num.AtBrace{render(tail)})
    case Tree.Field{k, v} <> t:
      Num2.boundary.delimiter(s, 0, Num.AtComma{render(Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> Tree.emit(v, True{}, Tree.emit(Tree.ObjectOf{t}, False{}, tail)))})

def Value.valid(v: Tree.Value) -> Data:
  match v:
    case Tree.Leaf{Tree.SNumber{s}}:
      Num2.valid(s, 0)
    case Tree.Leaf{l}:
      Unit
    case Tree.ArrayOf{Nil{}}:
      Unit
    case Tree.ArrayOf{h <> t}:
      Sigma<&2, &2, Value.valid(h), x => Value.valid(Tree.ArrayOf{t})>
    case Tree.ObjectOf{Nil{}}:
      Unit
    case Tree.ObjectOf{Tree.Field{k, w} <> t}:
      Sigma<&2, &2, Value.valid(w), x => Value.valid(Tree.ObjectOf{t})>

def eof.boundary(+s: List<&2, U32>) -> Num2.boundary(s, 0, Nil{}):
  Num2.boundary.delimiter(s, 0, Num.AtEof{})
