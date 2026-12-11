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

def Text(+s: String, +limit: Nat) -> Data:
  +Sigma<Utf8.scalars(s), _ => N.lt(Nat.add(String.length(Utf8.encode(s)),3n),limit)>

# Raw Map constructors are public. Require the emitted fields to reconstruct
# each original map, including every object nested in an array or object.
def Valid(v: J.Val, +limit: Nat) -> Data:
  match v:
    case J.Null{}: Unit
    case J.Flag{on}: Unit
    case J.Num{+s}: +Sigma<Text(s,limit), _ => Number.valid(codes(Utf8.encode(s)),0)>
    case J.Str{s}: Text(s,limit)
    case J.Arr{Nil{}}: Unit
    case J.Arr{Con{x,xs}}: +Sigma<Valid(x,limit), _ => Valid(J.Arr{xs},limit)>
    case J.Obj{MTip{}}: Unit
    case J.Obj{MLeaf{k,x}}: +Sigma<Text(k,limit), _ => Valid(x,limit)>
    case J.Obj{MNode{+pos,+lo,+hi}}:
      +Sigma<{insert_fields(MNode{pos,lo,hi},Map.new(&2,J.Val)) == MNode{pos,lo,hi} : Map<&2,J.Val>},
        _ => +Sigma<Valid(J.Obj{lo},limit), _ => Valid(J.Obj{hi},limit)>>
