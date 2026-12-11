import Base
import ./json.bend as J
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../encoding/encoding.bend as E
import ./json-valid.bend as Domain
import ./json-payload-proof.bend as Payload
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def array.cons(x: J.Val, tail: J.Val) -> J.Val:
  match tail:
    case J.Arr{xs}: J.Arr{x <> xs}
    case _: J.Arr{Nil{}}

def go(v: Json.Val, acc: Map<&2,J.Val>) -> J.Val:
  match v:
    case Json.Null{}: J.Null{}
    case Json.Flag{b}: J.Flag{b}
    case Json.Num{s}: J.Num{E.utf8.decode(s)}
    case Json.Str{s}: J.Str{E.utf8.decode(s)}
    case Json.Arr{Nil{}}: J.Arr{Nil{}}
    case Json.Arr{Con{x,t}}: array.cons(go(x,Map.new(&2,J.Val)),go(Json.Arr{t},Map.new(&2,J.Val)))
    case Json.Obj{Nil{}}: J.Obj{acc}
    case Json.Obj{Con{(k,v),t}}:
      go(Json.Obj{t},Map.set(&2,J.Val,acc,E.utf8.decode(k),go(v,Map.new(&2,J.Val))))

def value(v: Json.Val) -> J.Val:
  go(v,Map.new(&2,J.Val))

def result(v: Maybe<&1,Json.Val>) -> Maybe<&2,J.Val>:
  match v:
    case None{}: None{}
    case Some{x}: Some{value(x)}

def Fields() -> Type:
  List<&1,Bytes.Bytes & Json.Val>

def emit(m: Map<&2,J.Val>, tail: Fields) -> Fields:
  match m:
    case MTip{}: tail
    case MLeaf{k,v}: Con{(Json.utf8(k),J.to_json(v)),tail}
    case MNode{pos,lo,hi}: emit(lo,emit(hi,tail))

def output(m: Map<&2,J.Val>, -tail: Fields) ->
    {J.to_json.go(J.Obj{m},tail) == Json.Obj{emit(m,tail)} : Json.Val}:
  match m:
    case MTip{}: {==}
    case MLeaf{k,v}: {==}
    case MNode{pos,+lo,+hi}:
      %Equal.sym(Json.Val,J.to_json.go(J.Obj{hi},tail),Json.Obj{emit(hi,tail)},output(hi,tail)) :
        {J.to_json.go(J.Obj{lo},J.to_json.fields(_)) == Json.Obj{emit(lo,emit(hi,tail))} : Json.Val}
      output(lo,emit(hi,tail))

# These are payload readback obligations, independent of either JSON parser.
def Readback(v: J.Val) -> Type:
  match v:
    case J.Num{+s}: {E.utf8.decode(Json.utf8(s)) == s : String}
    case J.Str{+s}: {E.utf8.decode(Json.utf8(s)) == s : String}
    case J.Arr{Nil{}}: Unit
    case J.Arr{Con{x,t}}: Readback(x) & Readback(J.Arr{t})
    case J.Obj{MTip{}}: Unit
    case J.Obj{MLeaf{+k,x}}: {E.utf8.decode(Json.utf8(k)) == k : String} & Readback(x)
    case J.Obj{MNode{pos,lo,hi}}: Readback(J.Obj{lo}) & Readback(J.Obj{hi})
    case _: Unit

def inverse_array(a: J.Val, +x: J.Val, +t: List<&2,J.Val>, h: {a == J.Arr{t} : J.Val}) ->
    {array.cons(x,a) == J.Arr{x <> t} : J.Val}:
  %Equal.sym(J.Val,a,J.Arr{t},h) : {array.cons(x,_) == J.Arr{x <> t} : J.Val}
  {==}

def Fold(v: J.Val, -tail: Fields, -acc: Map<&2,J.Val>) -> Data:
  match v:
    case J.Obj{+m}: {go(Json.Obj{emit(m,tail)},acc) == go(Json.Obj{tail},Domain.insert_fields(m,acc)) : J.Val}
    case +x: {value(J.to_json(x)) == x : J.Val}

def fold_leaf(+k: String, +x: J.Val, ek: {E.utf8.decode(Json.utf8(k)) == k : String},
    ex: {value(J.to_json(x)) == x : J.Val}, -tail: Fields, +acc: Map<&2,J.Val>) ->
    Fold(J.Obj{MLeaf{k,x}},tail,acc):
  %Equal.sym(String,E.utf8.decode(Json.utf8(k)),k,ek) :
    {go(Json.Obj{tail},Map.set(&2,J.Val,acc,_,value(J.to_json(x)))) == go(Json.Obj{tail},Map.set(&2,J.Val,acc,k,x)) : J.Val}
  Equal.cong(J.Val,J.Val,y => go(Json.Obj{tail},Map.set(&2,J.Val,acc,k,y)),value(J.to_json(x)),x,ex)

def items() -> Type:
  List<&1,Json.Val>

def emit_array(t: List<&2,J.Val>) -> items:
  match t:
    case Nil{}: Nil{}
    case x <> xs: Con{J.to_json(x),emit_array(xs)}

def array_output(t: List<&2,J.Val>) -> {J.to_json(J.Arr{t}) == Json.Arr{emit_array(t)} : Json.Val}:
  match t:
    case Nil{}: {==}
    case +x <> +xs:
      Equal.cong(Json.Val,Json.Val,v => J.to_json.cons(J.to_json(x),v),
        J.to_json(J.Arr{xs}),Json.Arr{emit_array(xs)},array_output(xs))

def array_lift(-x: Json.Val, +t: List<&2,J.Val>) ->
    {value(J.to_json.cons(x,J.to_json(J.Arr{t}))) == array.cons(value(x),value(J.to_json(J.Arr{t}))) : J.Val}:
  %Equal.sym(Json.Val,J.to_json(J.Arr{t}),Json.Arr{emit_array(t)},array_output(t)) :
    {value(J.to_json.cons(x,_)) == array.cons(value(x),value(_)) : J.Val}
  {==}

def array_inverse(+x: J.Val, +t: List<&2,J.Val>, ex: {value(J.to_json(x)) == x : J.Val},
    et: {value(J.to_json(J.Arr{t})) == J.Arr{t} : J.Val}) ->
    {value(J.to_json(J.Arr{x <> t})) == J.Arr{x <> t} : J.Val}:
  %Equal.sym(J.Val,value(J.to_json(J.Arr{x <> t})),array.cons(value(J.to_json(x)),value(J.to_json(J.Arr{t}))),array_lift(J.to_json(x),t)) :
    {_ == J.Arr{x <> t} : J.Val}
  %Equal.sym(J.Val,value(J.to_json(x)),x,ex) :
    {array.cons(_,value(J.to_json(J.Arr{t}))) == J.Arr{x <> t} : J.Val}
  inverse_array(value(J.to_json(J.Arr{t})),x,t,et)

def finish_object(+m: Map<&2,J.Val>, fold: Fold(J.Obj{m},Nil{},Map.new(&2,J.Val)),
    shape: {Domain.insert_fields(m,Map.new(&2,J.Val)) == m : Map<&2,J.Val>}) ->
    {value(J.to_json(J.Obj{m})) == J.Obj{m} : J.Val}:
  %Equal.sym(Json.Val,J.to_json(J.Obj{m}),Json.Obj{emit(m,Nil{})},output(m,Nil{})) :
    {value(_) == J.Obj{m} : J.Val}
  %shape : {value(Json.Obj{emit(m,Nil{})}) == J.Obj{_} : J.Val}
  fold

def finish(v: J.Val, +lim: Nat, h: Domain.Valid(v,lim), fold: Fold(v,Nil{},Map.new(&2,J.Val))) ->
    {value(J.to_json(v)) == v : J.Val}:
  match v:
    case J.Obj{MTip{}}: {==}
    case J.Obj{MLeaf{+k,+x}}: finish_object(MLeaf{k,x},fold,{==})
    case J.Obj{MNode{+p,+lo,+hi}}:
      (shape,rest) = h
      finish_object(MNode{p,lo,hi},fold,shape)
    case J.Arr{xs}: fold
    case J.Null{}: fold
    case J.Flag{b}: fold
    case J.Num{s}: fold
    case J.Str{s}: fold

def fold(v: J.Val, +lim: Nat, h: Domain.Valid(v,lim), e: Readback(v), -tail: Fields, +acc: Map<&2,J.Val>) ->
    Fold(v,tail,acc):
  match v:
    case J.Null{}: {==}
    case J.Flag{b}: {==}
    case J.Num{+s}: Equal.cong(String,J.Val,x => J.Num{x},E.utf8.decode(Json.utf8(s)),s,e)
    case J.Str{+s}: Equal.cong(String,J.Val,x => J.Str{x},E.utf8.decode(Json.utf8(s)),s,e)
    case J.Arr{Nil{}}: {==}
    case J.Arr{Con{+x,+t}}:
      (+hx,ht) = h
      (ex,et) = e
      array_inverse(x,t,finish(x,lim,hx,fold(x,lim,hx,ex,Nil{},Map.new(&2,J.Val))),
        fold(J.Arr{t},lim,ht,et,Nil{},Map.new(&2,J.Val)))
    case J.Obj{MTip{}}: {==}
    case J.Obj{MLeaf{+k,+x}}:
      (valid,+hx) = h
      (ek,ex) = e
      fold_leaf(k,x,ek,finish(x,lim,hx,fold(x,lim,hx,ex,Nil{},Map.new(&2,J.Val))),tail,acc)
    case J.Obj{MNode{+p,+lo,+hi}}:
      (shape,(hl,hr)) = h
      (el,er) = e
      +mid = Domain.insert_fields(lo,acc)
      Equal.trans(J.Val,go(Json.Obj{emit(lo,emit(hi,tail))},acc),go(Json.Obj{emit(hi,tail)},mid),
        go(Json.Obj{tail},Domain.insert_fields(hi,mid)),
        fold(J.Obj{lo},lim,hl,el,emit(hi,tail),acc),fold(J.Obj{hi},lim,hr,er,tail,mid))

def invert(+v: J.Val, +lim: Nat, +h: Domain.Valid(v,lim), e: Readback(v)) ->
    {value(J.to_json(v)) == v : J.Val}:
  finish(v,lim,h,fold(v,lim,h,e,Nil{},Map.new(&2,J.Val)))

def readback(v: J.Val, +lim: Nat, +cap: N.le(lim,L.pow2(32n)), h: Domain.Valid(v,lim)) -> Readback(v):
  match v:
    case J.Null{}: Unit{}
    case J.Flag{b}: Unit{}
    case J.Num{s}: Payload.readback(s,lim,cap,h)
    case J.Str{s}: Payload.readback(s,lim,cap,h)
    case J.Arr{Nil{}}: Unit{}
    case J.Arr{Con{x,t}}:
      (hx,ht) = h
      (readback(x,lim,cap,hx),readback(J.Arr{t},lim,cap,ht))
    case J.Obj{MTip{}}: Unit{}
    case J.Obj{MLeaf{k,x}}:
      (hk,hx) = h
      (Payload.readback(k,lim,cap,hk),readback(x,lim,cap,hx))
    case J.Obj{MNode{p,lo,hi}}:
      (shape,(hl,hr)) = h
      (readback(J.Obj{lo},lim,cap,hl),readback(J.Obj{hi},lim,cap,hr))

def projection_inverse(+v: J.Val, +lim: Nat, cap: N.le(lim,L.pow2(32n)), +h: Domain.Valid(v,lim)) ->
    {value(J.to_json(v)) == v : J.Val}:
  invert(v,lim,h,readback(v,lim,cap,h))
