import Base
import ./json-packed-string-trace-proof.bend as Trace
import ../json/value-model.bend as Model
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Name is Data:
  Name{runs: List<&2,Trace.Run>,plain: List<&2,U32>}

def name(k: Name) -> Bytes.Bytes:
  Name{rs,p} = k
  Ref.w.done(Trace.append(rs,p,Ref.w.new()))

type Value is Data:
  Null{}
  Flag{on: Bool}
  Num{bytes: List<&2,U32>}
  Str{word: Name}
  Arr{items: List<&2,Value>}
  Obj{fields: List<&2,Field>}

type Field is Data:
  Field{key: Name,value: Value}

def items(r: Ref.Val) -> List<&1,Ref.Val>:
  match r:
    case Ref.Arr{vs}: vs
    case _: Nil{}

def fields(r: Ref.Val) -> List<&1,Bytes.Bytes & Ref.Val>:
  match r:
    case Ref.Obj{ks}: ks
    case _: Nil{}

def array(reverse: Bool,xs: List<&1,Ref.Val>) -> Ref.Val:
  match reverse:
    case True{}: Ref.Arr{List.reverse(&1,Ref.Val,xs)}
    case False{}: Ref.Arr{xs}

def object(reverse: Bool,ks: List<&1,Bytes.Bytes & Ref.Val>) -> Ref.Val:
  match reverse:
    case True{}: Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,ks)}
    case False{}: Ref.Obj{ks}

# Only the current accumulator may be left reversed; nested values are always closed.
def emit(v: Value,reverse: Bool) -> Ref.Val:
  match v:
    case Null{}: Ref.Null{}
    case Flag{on}: Ref.Flag{on}
    case Num{b}: Ref.Num{Model.pack(b)}
    case Str{k}: Ref.Str{name(k)}
    case Arr{Nil{}}: Ref.Arr{Nil{}}
    case Arr{Con{x,xs}}: array(reverse,emit(x,True{}) <> items(emit(Arr{xs},False{})))
    case Obj{Nil{}}: Ref.Obj{Nil{}}
    case Obj{Con{Field{k,v},rest}}: object(reverse,(name(k),emit(v,True{})) <> fields(emit(Obj{rest},False{})))

def array_closed(xs: List<&2,Value>) -> {emit(Arr{xs},True{}) == array(True{},items(emit(Arr{xs},False{}))) : Ref.Val}:
  match xs:
    case Nil{}: {==}
    case Con{_,_}: {==}

def object_closed(ks: List<&2,Field>) -> {emit(Obj{ks},True{}) == object(True{},fields(emit(Obj{ks},False{}))) : Ref.Val}:
  match ks:
    case Nil{}: {==}
    case Con{Field{_,_},_}: {==}
