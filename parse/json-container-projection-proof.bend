import Base
import ./json.bend as J
import ./json-reference.bend as Project
import ../encoding/encoding.bend as E
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def items(xs: List<&1,Ref.Val>) -> List<&2,J.Val>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Project.value(x) <> items(t)

def prepend(-x: Ref.Val,-tail: List<&1,Ref.Val>,h: {Project.value(Ref.Arr{tail}) == J.Arr{items(tail)} : J.Val}) ->
    {Project.value(Ref.Arr{Con{x,tail}}) == J.Arr{items(Con{x,tail})} : J.Val}:
  %Equal.sym(J.Val,Project.value(Ref.Arr{tail}),J.Arr{items(tail)},h) :
    {Project.array.cons(Project.value(x),_) == J.Arr{items(Con{x,tail})} : J.Val}
  {==}

def reverse_items(xs: List<&1,Ref.Val>,-tail: List<&1,Ref.Val>,h: {Project.value(Ref.Arr{tail}) == J.Arr{items(tail)} : J.Val}) ->
    {Project.value(Ref.Arr{List.reverse.go(&1,Ref.Val,xs,tail)}) ==
      J.Arr{List.reverse.go(&2,J.Val,items(xs),items(tail))} : J.Val}:
  match xs:
    case Nil{}: h
    case Con{x,t}: reverse_items(t,Con{x,tail},prepend(x,tail,h))

def close_array(xs: List<&1,Ref.Val>) ->
    {Project.value(Ref.Arr{List.reverse(&1,Ref.Val,xs)}) == J.Arr{List.reverse(&2,J.Val,items(xs))} : J.Val}:
  reverse_items(xs,Nil{},{==})

def put(k: Bytes.Bytes,v: Ref.Val,acc: Map<&2,J.Val>) -> Map<&2,J.Val>:
  Map.set(&2,J.Val,acc,E.utf8.decode(k),Project.value(v))

def fields(xs: Project.Fields(),+acc: Map<&2,J.Val>) -> Map<&2,J.Val>:
  match xs:
    case Nil{}: acc
    case Con{(k,v),tail}: fields(tail,put(k,v,acc))

def reversed(xs: Project.Fields(),+acc: Map<&2,J.Val>) -> Map<&2,J.Val>:
  match xs:
    case Nil{}: acc
    case Con{(k,v),tail}: put(k,v,reversed(tail,acc))

def flush(xs: Project.Fields(),-tail: Project.Fields(),+acc: Map<&2,J.Val>,
    fold: @+m: Map<&2,J.Val> -> {Project.go(Ref.Obj{tail},m) == J.Obj{fields(tail,m)} : J.Val}) ->
    {Project.go(Ref.Obj{List.reverse.go(&1,Bytes.Bytes & Ref.Val,xs,tail)},acc) ==
      J.Obj{fields(tail,reversed(xs,acc))} : J.Val}:
  match xs:
    case Nil{}: fold(acc)
    case Con{(k,v),t}: flush(t,Con{(k,v),tail},acc,m => fold(put(k,v,m)))

def close_object(xs: Project.Fields()) ->
    {Project.value(Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,xs)}) == J.Obj{reversed(xs,Map.new(&2,J.Val))} : J.Val}:
  flush(xs,Nil{},Map.new(&2,J.Val),_ => {==})
