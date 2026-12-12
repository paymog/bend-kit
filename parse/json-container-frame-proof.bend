import Base
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-container-projection-proof.bend as Container
import ../encoding/encoding.bend as E
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def array_add(-r: Ref.Val,-seen: List<&1,Ref.Val>,+v: J.Val,+xs: List<&2,J.Val>,
    item: {Project.value(r) == v : J.Val},rest: {Container.items(seen) == xs : List<&2,J.Val>}) ->
    {Container.items(r <> seen) == v <> xs : List<&2,J.Val>}:
  -a = Project.value(r)
  Equal.trans(List<&2,J.Val>,a <> Container.items(seen),a <> xs,v <> xs,
    Equal.cong(List<&2,J.Val>,List<&2,J.Val>,ys => a <> ys,Container.items(seen),xs,rest),
    Equal.cong(J.Val,List<&2,J.Val>,x => x <> xs,a,v,item))

def object_add(-k: Bytes.Bytes,-r: Ref.Val,-seen: Project.Fields(),+name: String,+v: J.Val,+m: Map<&2,J.Val>,
    key: {E.utf8.decode(k) == name : String},item: {Project.value(r) == v : J.Val},
    rest: {Container.reversed(seen,Map.new(&2,J.Val)) == m : Map<&2,J.Val>}) ->
    {Container.reversed((k,r) <> seen,Map.new(&2,J.Val)) == Map.set(&2,J.Val,m,name,v) : Map<&2,J.Val>}:
  -a = Container.reversed(seen,Map.new(&2,J.Val))
  -b = E.utf8.decode(k)
  -c = Project.value(r)
  Equal.trans(Map<&2,J.Val>,Map.set(&2,J.Val,a,b,c),Map.set(&2,J.Val,m,b,c),Map.set(&2,J.Val,m,name,v),
    Equal.cong(Map<&2,J.Val>,Map<&2,J.Val>,x => Map.set(&2,J.Val,x,b,c),a,m,rest),
    Equal.trans(Map<&2,J.Val>,Map.set(&2,J.Val,m,b,c),Map.set(&2,J.Val,m,name,c),Map.set(&2,J.Val,m,name,v),
      Equal.cong(String,Map<&2,J.Val>,x => Map.set(&2,J.Val,m,x,c),b,name,key),
      Equal.cong(J.Val,Map<&2,J.Val>,x => Map.set(&2,J.Val,m,name,x),c,v,item)))
