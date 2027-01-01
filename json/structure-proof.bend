import Base

type Scalar is Data:
  SNull{}
  SFlag{on: Bool}
  SNumber{text: List<&2, U32>}
  SText{text: List<&2, U32>}

type Value is Data:
  Leaf{leaf: Scalar}
  ArrayOf{items: List<&2, Value>}
  ObjectOf{fields: List<&2, Field>}

type Field is Data:
  Field{key: List<&2, U32>, value: Value}

type Token is Data:
  ScalarOf{leaf: Scalar}
  BeginArray{}
  EndArray{}
  BeginObject{}
  EndObject{}
  Comma{}
  Colon{}

def punct(first: Bool, open: Token) -> Token:
  match first:
    case True{}:
      open
    case False{}:
      Comma{}

def close(first: Bool, open: Token, end: Token, tail: List<&2, Token>) -> List<&2, Token>:
  match first:
    case True{}:
      open <> end <> tail
    case False{}:
      end <> tail

def emit(v: Value, first: Bool, tail: List<&2, Token>) -> List<&2, Token>:
  match v:
    case Leaf{l}:
      ScalarOf{l} <> tail
    case ArrayOf{Nil{}}:
      close(first, BeginArray{}, EndArray{}, tail)
    case ArrayOf{h <> t}:
      punct(first, BeginArray{}) <> emit(h, True{}, emit(ArrayOf{t}, False{}, tail))
    case ObjectOf{Nil{}}:
      close(first, BeginObject{}, EndObject{}, tail)
    case ObjectOf{Field{k, v} <> t}:
      punct(first, BeginObject{}) <> ScalarOf{SText{k}} <> Colon{} <> emit(v, True{}, emit(ObjectOf{t}, False{}, tail))

type Frame is Data:
  Item{seen: List<&2, Value>}
  Member{key: List<&2, U32>, seen: List<&2, Field>}

type Entry is Data:
  NextValue{up: List<&2, Frame>}
  FirstItem{up: List<&2, Frame>}

type State is Data:
  Enter{entry: Entry}
  ArraySep{seen: List<&2, Value>, up: List<&2, Frame>}
  ObjectFirst{up: List<&2, Frame>}
  ObjectKey{seen: List<&2, Field>, up: List<&2, Frame>}
  ObjectColon{key: List<&2, U32>, seen: List<&2, Field>, up: List<&2, Frame>}
  ObjectSep{seen: List<&2, Field>, up: List<&2, Frame>}
  Parsed{value: Value}
  Rejected{}

def entry.stack(e: Entry) -> List<&2, Frame>:
  match e:
    case NextValue{up}:
      up
    case FirstItem{up}:
      Item{Nil{}} <> up

def push(v: Value, stack: List<&2, Frame>) -> State:
  match stack:
    case Nil{}:
      Parsed{v}
    case Item{xs} <> up:
      ArraySep{v <> xs, up}
    case Member{k, fields} <> up:
      ObjectSep{Field{k, v} <> fields, up}

def value(t: Token, s: List<&2, Frame>) -> State:
  match t:
    case ScalarOf{l}:
      push(Leaf{l}, s)
    case BeginArray{}:
      Enter{FirstItem{s}}
    case BeginObject{}:
      ObjectFirst{s}
    case _:
      Rejected{}

def first(t: Token, up: List<&2, Frame>) -> State:
  match t:
    case EndArray{}:
      push(ArrayOf{Nil{}}, up)
    case _:
      value(t, Item{Nil{}} <> up)

def key(t: Token, seen: List<&2, Field>, up: List<&2, Frame>) -> State:
  match t:
    case ScalarOf{SText{k}}:
      ObjectColon{k, seen, up}
    case _:
      Rejected{}

def step(s: State, t: Token) -> State:
  match s t:
    case Enter{NextValue{up}} _:
      value(t, up)
    case Enter{FirstItem{up}} _:
      first(t, up)
    case ArraySep{seen, up} Comma{}:
      Enter{NextValue{Item{seen} <> up}}
    case ArraySep{seen, up} EndArray{}:
      push(ArrayOf{List.reverse(&2, Value, seen)}, up)
    case ObjectFirst{up} EndObject{}:
      push(ObjectOf{Nil{}}, up)
    case ObjectFirst{up} _:
      key(t, Nil{}, up)
    case ObjectKey{seen, up} _:
      key(t, seen, up)
    case ObjectColon{k, seen, up} Colon{}:
      Enter{NextValue{Member{k, seen} <> up}}
    case ObjectSep{seen, up} Comma{}:
      ObjectKey{seen, up}
    case ObjectSep{seen, up} EndObject{}:
      push(ObjectOf{List.reverse(&2, Field, seen)}, up)
    case _ _:
      Rejected{}

def run(ts: List<&2, Token>, s: State) -> State:
  match ts:
    case Nil{}:
      s
    case t <> tail:
      run(tail, step(s, t))

def answer(s: State) -> Maybe<&2, Value>:
  match s:
    case Parsed{v}:
      Some{v}
    case _:
      None{}

def parse(ts: List<&2, Token>) -> Maybe<&2, Value>:
  answer(run(ts, Enter{NextValue{Nil{}}}))

def enter.scalar(e: Entry, +l: Scalar) -> {push(Leaf{l}, entry.stack(e)) == step(Enter{e}, ScalarOf{l}) : State}:
  match e:
    case NextValue{up}:
      {==}
    case FirstItem{up}:
      {==}

def enter.array(e: Entry) -> {Enter{FirstItem{entry.stack(e)}} == step(Enter{e}, BeginArray{}) : State}:
  match e:
    case NextValue{up}:
      {==}
    case FirstItem{up}:
      {==}

def enter.object(e: Entry) -> {ObjectFirst{entry.stack(e)} == step(Enter{e}, BeginObject{}) : State}:
  match e:
    case NextValue{up}:
      {==}
    case FirstItem{up}:
      {==}

type Mode is Data:
  Whole{e: Entry}
  Items{seen: List<&2, Value>, up: List<&2, Frame>}
  Fields{seen: List<&2, Field>, up: List<&2, Frame>}

# Prefix theorem: parsing the encoded fragment advances just that fragment's
# state. Tail modes cover the encoder after the opening delimiter and at
# least one item or member. `reverse.go(seen, more)` is their document order.
def Prefix(m: Mode, +v: Value, +tail: List<&2, Token>) -> Type:
  match m:
    case Whole{+e}:
      {run(tail, push(v, entry.stack(e))) == run(emit(v, True{}, tail), Enter{e}) : State}
    case Items{+seen, +up}:
      match v:
        case ArrayOf{+xs}:
          {run(tail, push(ArrayOf{List.reverse.go(&2, Value, seen, xs)}, up)) == run(emit(ArrayOf{xs}, False{}, tail), ArraySep{seen, up}) : State}
        case _:
          Unit
    case Fields{+seen, +up}:
      match v:
        case ObjectOf{+xs}:
          {run(tail, push(ObjectOf{List.reverse.go(&2, Field, seen, xs)}, up)) == run(emit(ObjectOf{xs}, False{}, tail), ObjectSep{seen, up}) : State}
        case _:
          Unit

def prefix(+v: Value, m: Mode, +tail: List<&2, Token>) -> Prefix(m, v, tail):
  match v m:
    case Leaf{+l} Whole{+e}:
      %enter.scalar(e, l) : {run(tail, push(Leaf{l}, entry.stack(e))) == run(tail, _) : State}
      {==}
    case ArrayOf{Nil{}} Whole{+e}:
      %enter.array(e) : {run(tail, push(ArrayOf{Nil{}}, entry.stack(e))) == run(EndArray{} <> tail, _) : State}
      {==}
    case ArrayOf{+h <> +t} Whole{+e}:
      +up = entry.stack(e)
      +src = emit(ArrayOf{t}, False{}, tail)
      %enter.array(e) : {run(tail, push(ArrayOf{h <> t}, up)) == run(emit(h, True{}, src), _) : State}
      %prefix(h, Whole{FirstItem{up}}, src) : {run(tail, push(ArrayOf{h <> t}, up)) == _ : State}
      %prefix(ArrayOf{t}, Items{[h], up}, tail) : {run(tail, push(ArrayOf{h <> t}, up)) == _ : State}
      {==}
    case ObjectOf{Nil{}} Whole{+e}:
      %enter.object(e) : {run(tail, push(ObjectOf{Nil{}}, entry.stack(e))) == run(EndObject{} <> tail, _) : State}
      {==}
    case ObjectOf{Field{+k, +w} <> +t} Whole{+e}:
      +up = entry.stack(e)
      +src = emit(ObjectOf{t}, False{}, tail)
      %enter.object(e) : {run(tail, push(ObjectOf{Field{k, w} <> t}, up)) == run(ScalarOf{SText{k}} <> Colon{} <> emit(w, True{}, src), _) : State}
      %prefix(w, Whole{NextValue{Member{k, Nil{}} <> up}}, src) : {run(tail, push(ObjectOf{Field{k, w} <> t}, up)) == _ : State}
      %prefix(ObjectOf{t}, Fields{[Field{k, w}], up}, tail) : {run(tail, push(ObjectOf{Field{k, w} <> t}, up)) == _ : State}
      {==}
    case ArrayOf{Nil{}} Items{seen, up}:
      {==}
    case ArrayOf{+h <> +t} Items{+seen, +up}:
      +src = emit(ArrayOf{t}, False{}, tail)
      %prefix(h, Whole{NextValue{Item{seen} <> up}}, src) : {run(tail, push(ArrayOf{List.reverse.go(&2, Value, seen, h <> t)}, up)) == _ : State}
      prefix(ArrayOf{t}, Items{h <> seen, up}, tail)
    case ObjectOf{Nil{}} Fields{seen, up}:
      {==}
    case ObjectOf{Field{+k, +w} <> +t} Fields{+seen, +up}:
      +src = emit(ObjectOf{t}, False{}, tail)
      %prefix(w, Whole{NextValue{Member{k, seen} <> up}}, src) : {run(tail, push(ObjectOf{List.reverse.go(&2, Field, seen, Field{k, w} <> t)}, up)) == _ : State}
      prefix(ObjectOf{t}, Fields{Field{k, w} <> seen, up}, tail)
    case Leaf{l} Items{seen, up}:
      Unit{}
    case Leaf{l} Fields{seen, up}:
      Unit{}
    case ArrayOf{xs} Fields{seen, up}:
      Unit{}
    case ObjectOf{xs} Items{seen, up}:
      Unit{}

def roundtrip(+v: Value) -> {parse(emit(v, True{}, Nil{})) == Some{v} : Maybe<&2, Value>}:
  %prefix(v, Whole{NextValue{Nil{}}}, Nil{}) : {answer(_) == Some{v} : Maybe<&2, Value>}
  {==}
