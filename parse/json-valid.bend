import Base
import ./json.bend as J
import ../json/number-proof.bend as Number
import ../encoding/utf8-spec.bend as Utf8
import bend-mathlib@0.8.0.0/nat.bend as N

# Rebuild an object's field map in the same order that to_json emits it.
# This does not parse any text or assume a parser result.
def insert_fields(m: Map<&2,J.Val>, acc: Map<&2,J.Val>) -> Map<&2,J.Val>:
  match m:
    case MTip{}: acc
    case MLeaf{k,v}: Map.set(&2,J.Val,acc,k,v)
    case MNode{pos,lo,hi}: insert_fields(hi,insert_fields(lo,acc))

def codes(s: String) -> List<&2,U32>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{c},t}: c <> codes(t)

def Text(+s: String, +limit: Nat) -> Type:
  Utf8.scalars(s) & N.lt(Nat.add(String.length(Utf8.encode(s)),3n),limit)

# Raw Map constructors are public. Require the emitted fields to reconstruct
# each original map, including every object nested in an array or object.
def Valid(v: J.Val, +limit: Nat) -> Type:
  match v:
    case J.Null{}: Unit
    case J.Flag{on}: Unit
    case J.Num{+s}: Text(s,limit) & Number.valid(codes(Utf8.encode(s)),0)
    case J.Str{s}: Text(s,limit)
    case J.Arr{Nil{}}: Unit
    case J.Arr{Con{x,xs}}: Valid(x,limit) & Valid(J.Arr{xs},limit)
    case J.Obj{MTip{}}: Unit
    case J.Obj{MLeaf{k,x}}: Text(k,limit) & Valid(x,limit)
    case J.Obj{MNode{+pos,+lo,+hi}}:
      {insert_fields(MNode{pos,lo,hi},Map.new(&2,J.Val)) == MNode{pos,lo,hi} : Map<&2,J.Val>} &
        Valid(J.Obj{lo},limit) & Valid(J.Obj{hi},limit)

type Field is Data:
  Field{key: String, value: J.Val}

def fields(m: Map<&2,J.Val>, tail: List<&2,Field>) -> List<&2,Field>:
  match m:
    case MTip{}: tail
    case MLeaf{k,v}: Field{k,v} <> tail
    case MNode{pos,lo,hi}: fields(lo,fields(hi,tail))

def build(fs: List<&2,Field>, acc: Map<&2,J.Val>) -> Map<&2,J.Val>:
  match fs:
    case Nil{}: acc
    case Field{k,v} <> rest: build(rest,Map.set(&2,J.Val,acc,k,v))

def build_fields(m: Map<&2,J.Val>, +tail: List<&2,Field>, +acc: Map<&2,J.Val>) ->
    {build(fields(m,tail),acc) == build(tail,insert_fields(m,acc)) : Map<&2,J.Val>}:
  match m:
    case MTip{}: {==}
    case MLeaf{k,v}: {==}
    case MNode{pos,+lo,+hi}:
      +t = fields(hi,tail)
      +l = insert_fields(lo,acc)
      Equal.trans(Map<&2,J.Val>,build(fields(lo,t),acc),build(t,l),build(tail,insert_fields(hi,l)),
        build_fields(lo,t,acc),build_fields(hi,tail,l))
