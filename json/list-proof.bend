import Base
import ./json.bend as Json
import ./number-proof.bend as Num
import ./string-proof.bend as Text
import ./structure-proof.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as MNat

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

type Lexeme is Data:
  Tok{token: Tree.Token, rest: List<&2, U32>}
  End{}
  Bad{}

def lex.text(r: Num.Read) -> Lexeme:
  match r:
    case Some{Num.Span{s, rest}}:
      Tok{Tree.ScalarOf{Tree.SText{s}}, rest}
    case None{}:
      Bad{}

def lex.nonnumber(xs: List<&2, U32>) -> Lexeme:
  match xs:
    case Nil{}:
      End{}
    case 110 <> 117 <> 108 <> 108 <> t:
      Tok{Tree.ScalarOf{Tree.SNull{}}, t}
    case 116 <> 114 <> 117 <> 101 <> t:
      Tok{Tree.ScalarOf{Tree.SFlag{True{}}}, t}
    case 102 <> 97 <> 108 <> 115 <> 101 <> t:
      Tok{Tree.ScalarOf{Tree.SFlag{False{}}}, t}
    case 91 <> t:
      Tok{Tree.BeginArray{}, t}
    case 93 <> t:
      Tok{Tree.EndArray{}, t}
    case 123 <> t:
      Tok{Tree.BeginObject{}, t}
    case 125 <> t:
      Tok{Tree.EndObject{}, t}
    case 44 <> t:
      Tok{Tree.Comma{}, t}
    case 58 <> t:
      Tok{Tree.Colon{}, t}
    case 34 <> +t:
      lex.text(Text.scan(34 <> t))
    case _:
      Bad{}

def lex.of(r: Num.Read, xs: List<&2, U32>) -> Lexeme:
  match r:
    case None{}:
      lex.nonnumber(xs)
    case Some{Num.Span{s, rest}}:
      Tok{Tree.ScalarOf{Tree.SNumber{s}}, rest}

def lex(+xs: List<&2, U32>) -> Lexeme:
  lex.of(Num.read(xs, 0), xs)

def add(t: Tree.Token, r: Maybe<&2, List<&2, Tree.Token>>) -> Maybe<&2, List<&2, Tree.Token>>:
  match r:
    case Some{ts}:
      Some{t <> ts}
    case None{}:
      None{}

def tokenize(fuel: Nat, item: Lexeme) -> Maybe<&2, List<&2, Tree.Token>>:
  match fuel item:
    case 0n _:
      None{}
    case 1n+f End{}:
      Some{Nil{}}
    case 1n+f Bad{}:
      None{}
    case 1n+f Tok{t, xs}:
      add(t, tokenize(f, lex(xs)))

def parse.of(ts: Maybe<&2, List<&2, Tree.Token>>) -> Maybe<&2, Tree.Value>:
  match ts:
    case None{}:
      None{}
    case Some{tokens}:
      Tree.parse(tokens)

def parse(+xs: List<&2, U32>) -> Maybe<&2, Tree.Value>:
  parse.of(tokenize(1n+Text.len(xs), lex(xs)))

def Token.valid(t: Tree.Token, +xs: List<&2, U32>) -> Data:
  match t:
    case Tree.ScalarOf{Tree.SNumber{+s}}:
      Sigma<&2, &2, Num.valid(s, 0), h => Num.boundary(s, 0, xs)>
    case _:
      Unit

def Tokens.valid(ts: List<&2, Tree.Token>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case t <> +tail:
      Sigma<&2, &2, Token.valid(t, render(tail)), h => Tokens.valid(tail)>

def lex.roundtrip(t: Tree.Token, +xs: List<&2, U32>, ok: Token.valid(t, xs)) -> {Tok{t, xs} == lex(emit.token(t, xs)) : Lexeme}:
  match t:
    case Tree.ScalarOf{Tree.SNull{}}:
      {==}
    case Tree.ScalarOf{Tree.SFlag{True{}}}:
      {==}
    case Tree.ScalarOf{Tree.SFlag{False{}}}:
      {==}
    case Tree.ScalarOf{Tree.SNumber{+s}}:
      match ok:
        case Tuple{h, end}:
          %Equal.sym(Num.Read, Num.read(Num.joining(s, xs), 0), Some{Num.Span{s, xs}}, Num.roundtrip(s, 0, xs, h, end)) : {Tok{Tree.ScalarOf{Tree.SNumber{s}}, xs} == lex.of(_, Num.joining(s, xs)) : Lexeme}
          {==}
    case Tree.ScalarOf{Tree.SText{+s}}:
      %Equal.sym(Num.Read, Text.scan(Text.quoted(s, xs)), Some{Num.Span{s, xs}}, Text.scan.roundtrip(s, xs)) : {Tok{Tree.ScalarOf{Tree.SText{s}}, xs} == lex.text(_) : Lexeme}
      {==}
    case Tree.BeginArray{}:
      {==}
    case Tree.EndArray{}:
      {==}
    case Tree.BeginObject{}:
      {==}
    case Tree.EndObject{}:
      {==}
    case Tree.Comma{}:
      {==}
    case Tree.Colon{}:
      {==}

def token.count(ts: List<&2, Tree.Token>) -> Nat:
  List.length(&2, Tree.Token, ts)

def tokenize.roundtrip(+ts: List<&2, Tree.Token>, +extra: Nat, ok: Tokens.valid(ts)) -> {Some{ts} == tokenize(Nat.add(token.count(ts), 1n+extra), lex(render(ts))) : Maybe<&2, List<&2, Tree.Token>>}:
  match ts:
    case Nil{}:
      {==}
    case +t <> +tail:
      match ok:
        case Tuple{head, rest}:
          +f = Nat.add(token.count(tail), 1n+extra)
          %lex.roundtrip(t, render(tail), head) : {Some{t <> tail} == tokenize(1n+f, _) : Maybe<&2, List<&2, Tree.Token>>}
          %tokenize.roundtrip(tail, extra, rest) : {Some{t <> tail} == add(t, _) : Maybe<&2, List<&2, Tree.Token>>}
          {==}

def min.number(+s: List<&2, U32>, +t: List<&2, U32>) -> MNat.le(Text.len(t), Text.len(Num.joining(s, t))):
  match s:
    case Nil{}:
      MNat.le_refl(Text.len(t))
    case c <> +rest:
      MNat.le_trans(Text.len(t), Text.len(Num.joining(rest, t)), 1n+Text.len(Num.joining(rest, t)), min.number(rest, t), MNat.le_add_left(Text.len(Num.joining(rest, t)), 1n))

def min.string(+s: List<&2, U32>, +t: List<&2, U32>) -> MNat.le(Text.len(t), Text.len(Text.quoted.body(s, t))):
  match s:
    case Nil{}:
      MNat.le_add_left(Text.len(t), 1n)
    case +c <> +rest:
      +out = Text.quoted.body(rest, t)
      +n = Text.len(out)
      MNat.le_trans(Text.len(t), n, Text.len(Text.emit(c, out)), min.string(rest, t),
        MNat.le_trans(n, 1n+n, Text.len(Text.emit(c, out)), MNat.le_add_left(n, 1n), Text.min.emit(Json.escape.role(c), c, out)))

def min.token(t: Tree.Token, +xs: List<&2, U32>, ok: Token.valid(t, xs)) -> MNat.le(1n+Text.len(xs), Text.len(emit.token(t, xs))):
  match t:
    case Tree.ScalarOf{Tree.SNull{}}:
      MNat.le_add_left(1n+Text.len(xs), 3n)
    case Tree.ScalarOf{Tree.SFlag{True{}}}:
      MNat.le_add_left(1n+Text.len(xs), 3n)
    case Tree.ScalarOf{Tree.SFlag{False{}}}:
      MNat.le_add_left(1n+Text.len(xs), 4n)
    case Tree.ScalarOf{Tree.SText{s}}:
      min.string(s, xs)
    case Tree.ScalarOf{Tree.SNumber{Nil{}}}:
      match ok:
        case Tuple{h, end}:
          Empty.absurd(MNat.le(1n+Text.len(xs), Text.len(xs)), Text.false_true(h))
    case Tree.ScalarOf{Tree.SNumber{c <> s}}:
      min.number(s, xs)
    case Tree.BeginArray{}:
      MNat.le_refl(1n+Text.len(xs))
    case Tree.EndArray{}:
      MNat.le_refl(1n+Text.len(xs))
    case Tree.BeginObject{}:
      MNat.le_refl(1n+Text.len(xs))
    case Tree.EndObject{}:
      MNat.le_refl(1n+Text.len(xs))
    case Tree.Comma{}:
      MNat.le_refl(1n+Text.len(xs))
    case Tree.Colon{}:
      MNat.le_refl(1n+Text.len(xs))

def min.tokens(+ts: List<&2, Tree.Token>, ok: Tokens.valid(ts)) -> MNat.le(token.count(ts), Text.len(render(ts))):
  match ts:
    case Nil{}:
      {==}
    case +t <> +tail:
      match ok:
        case Tuple{head, rest}:
          +out = render(tail)
          MNat.le_trans(1n+token.count(tail), 1n+Text.len(out), Text.len(emit.token(t, out)), min.tokens(tail, rest), min.token(t, out, head))

def token.fuel(+n: Nat, +k: Nat, h: MNat.le(n, k)) -> {Nat.add(n, 1n+Nat.sub(k, n)) == 1n+k : Nat}:
  %MNat.add_succ_sym(n, Nat.sub(k, n)) : {_ == 1n+k : Nat}
  %MNat.add_comm(Nat.sub(k, n), n) : {1n+_ == 1n+k : Nat}
  %MNat.sub_add_cancel(k, n, h) : {1n+Nat.add(Nat.sub(k, n), n) == 1n+_ : Nat}
  {==}

def parse.render(+ts: List<&2, Tree.Token>, +ok: Tokens.valid(ts)) -> {Tree.parse(ts) == parse(render(ts)) : Maybe<&2, Tree.Value>}:
  +xs = render(ts)
  +n = token.count(ts)
  +k = Text.len(xs)
  %token.fuel(n, k, min.tokens(ts, ok)) : {Tree.parse(ts) == parse.of(tokenize(_, lex(xs))) : Maybe<&2, Tree.Value>}
  %tokenize.roundtrip(ts, Nat.sub(k, n), ok) : {Tree.parse(ts) == parse.of(_) : Maybe<&2, Tree.Value>}
  {==}

def NumberBoundary(-xs: List<&2, U32>) -> Type:
  @+s: List<&2, U32> -> Num.boundary(s, 0, xs)

def valid.array.tail(xs: List<&2, Tree.Value>, +tail: List<&2, Tree.Token>, +s: List<&2, U32>) -> Num.boundary(s, 0, render(Tree.emit(Tree.ArrayOf{xs}, False{}, tail))):
  match xs:
    case Nil{}:
      Num.boundary.delimiter(s, 0, Num.AtBracket{render(tail)})
    case h <> t:
      Num.boundary.delimiter(s, 0, Num.AtComma{render(Tree.emit(h, True{}, Tree.emit(Tree.ArrayOf{t}, False{}, tail)))})

def valid.object.tail(xs: List<&2, Tree.Field>, +tail: List<&2, Tree.Token>, +s: List<&2, U32>) -> Num.boundary(s, 0, render(Tree.emit(Tree.ObjectOf{xs}, False{}, tail))):
  match xs:
    case Nil{}:
      Num.boundary.delimiter(s, 0, Num.AtBrace{render(tail)})
    case Tree.Field{k, v} <> t:
      Num.boundary.delimiter(s, 0, Num.AtComma{render(Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> Tree.emit(v, True{}, Tree.emit(Tree.ObjectOf{t}, False{}, tail)))})

def Value.valid(v: Tree.Value) -> Data:
  match v:
    case Tree.Leaf{Tree.SNumber{s}}:
      Num.valid(s, 0)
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

def valid.lead(first: Bool, -open: Tree.Token, -tail: List<&2, Tree.Token>, a: Token.valid(open, render(tail)), h: Tokens.valid(tail)) -> Tokens.valid(Tree.punct(first, open) <> tail):
  match first:
    case True{}:
      (a, h)
    case False{}:
      (Unit{}, h)

def valid.close(first: Bool, -open: Tree.Token, -end: Tree.Token, -tail: List<&2, Tree.Token>, a: Token.valid(open, render(end <> tail)), h: Tokens.valid(end <> tail)) -> Tokens.valid(Tree.close(first, open, end, tail)):
  match first:
    case True{}:
      (a, h)
    case False{}:
      h

def valid.emit(+v: Tree.Value, first: Bool, +tail: List<&2, Tree.Token>, h: Value.valid(v), boundary: NumberBoundary(render(tail)), after: Tokens.valid(tail)) -> Tokens.valid(Tree.emit(v, first, tail)):
  match v:
    case Tree.Leaf{Tree.SNumber{+s}}:
      ((h, boundary(s)), after)
    case Tree.Leaf{Tree.SNull{}}:
      (Unit{}, after)
    case Tree.Leaf{Tree.SFlag{b}}:
      (Unit{}, after)
    case Tree.Leaf{Tree.SText{s}}:
      (Unit{}, after)
    case Tree.ArrayOf{Nil{}}:
      valid.close(first, Tree.BeginArray{}, Tree.EndArray{}, tail, Unit{}, (Unit{}, after))
    case Tree.ArrayOf{+w <> +t}:
      match h:
        case Tuple{head, rest}:
          +src = Tree.emit(Tree.ArrayOf{t}, False{}, tail)
          valid.lead(first, Tree.BeginArray{}, Tree.emit(w, True{}, src), Unit{},
            valid.emit(w, True{}, src, head, valid.array.tail(t, tail),
              valid.emit(Tree.ArrayOf{t}, False{}, tail, rest, boundary, after)))
    case Tree.ObjectOf{Nil{}}:
      valid.close(first, Tree.BeginObject{}, Tree.EndObject{}, tail, Unit{}, (Unit{}, after))
    case Tree.ObjectOf{Tree.Field{+k, +w} <> +t}:
      match h:
        case Tuple{head, rest}:
          +src = Tree.emit(Tree.ObjectOf{t}, False{}, tail)
          valid.lead(first, Tree.BeginObject{}, Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> Tree.emit(w, True{}, src), Unit{},
            (Unit{}, Unit{}, valid.emit(w, True{}, src, head, valid.object.tail(t, tail),
              valid.emit(Tree.ObjectOf{t}, False{}, tail, rest, boundary, after))))

def eof.boundary(+s: List<&2, U32>) -> Num.boundary(s, 0, Nil{}):
  Num.boundary.delimiter(s, 0, Num.AtEof{})

def roundtrip(+v: Tree.Value, h: Value.valid(v)) -> {parse(encode(v)) == Some{v} : Maybe<&2, Tree.Value>}:
  %parse.render(Tree.emit(v, True{}, Nil{}), valid.emit(v, True{}, Nil{}, h, eof.boundary, Unit{})) : {_ == Some{v} : Maybe<&2, Tree.Value>}
  Tree.roundtrip(v)
