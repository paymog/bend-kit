import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-replay-values-proof.bend as V
import ./json-container-projection-proof.bend as ProjectFrame
import ./json-container-frame-proof.bend as Frame
import ./json-key-transition-proof.bend as Cursor
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Fuel
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/encoding.bend as E
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def reverse_items(+xs: List<&2,V.Value>) -> List<&1,Ref.Val>:
  V.items(V.emit(V.Arr{xs},False{}))

def reverse_fields(+xs: List<&2,V.Field>) -> Project.Fields():
  V.fields(V.emit(V.Obj{xs},False{}))

type Frames is Data:
  Top{}
  ArrayFrame{items: List<&2,V.Value>,texts: List<&2,J.Val>,items_eq: {ProjectFrame.items(reverse_items(items)) == texts : List<&2,J.Val>},up: Frames}
  ObjectFrame{fields: List<&2,V.Field>,map: Map<&2,J.Val>,key: V.Name,text: String,
    fields_eq: {ProjectFrame.reversed(reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    key_eq: {E.utf8.decode(V.name(key)) == text : String},up: Frames}

def packed_stack(s: Frames) -> List<&1,Ref.Open>:
  match s:
    case Top{}: Nil{}
    case ArrayFrame{items,_,_,up}: Ref.OArr{reverse_items(items)} <> packed_stack(up)
    case ObjectFrame{fields,_,key,_,_,_,up}: Ref.OKey{reverse_fields(fields),V.name(key)} <> packed_stack(up)

def string_stack(s: Frames) -> List<&2,J.Fr>:
  match s:
    case Top{}: Nil{}
    case ArrayFrame{_,texts,_,up}: J.FArr{texts} <> string_stack(up)
    case ObjectFrame{_,map,_,text,_,_,up}: J.FObj{map,text} <> string_stack(up)

def depth(s: Frames) -> U32:
  match s:
    case Top{}: 0
    case ArrayFrame{_,_,_,up}: U32.add(depth(up),1)
    case ObjectFrame{_,_,_,_,_,_,up}: U32.add(depth(up),1)

def level(s: Frames) -> Nat:
  match s:
    case Top{}: 0n
    case ArrayFrame{_,_,_,up}: 1n+level(up)
    case ObjectFrame{_,_,_,_,_,_,up}: 1n+level(up)


type Phase is Data:
  Value{}
  After{value: V.Value,text: J.Val,value_eq: {Project.value(V.emit(value,True{})) == text : J.Val}}

def reserve(phase: Phase,+length: Nat) -> Nat:
  match phase:
    case Value{}: 1n+length
    case After{_,_,_}: 2n+length

def packed_state(phase: Phase,+i: U32,stack: List<&1,Ref.Open>) -> Ref.Sb:
  match phase:
    case Value{}: Ref.BValue{i,stack}
    case After{v,_,_}: Ref.BAfter{V.emit(v,True{}),i,stack}

def string_result(phase: Phase,+f: Nat,+c: P.Cur,stack: List<&2,J.Fr>) -> Maybe<&2,J.Val>:
  match phase:
    case Value{}: Driver.value(f,c,stack)
    case After{_,v,_}: Driver.after(f,c,v,stack)

type State<-rank: Nat> is Data:
  State{source: String,offset: U32,byte_at: U32,tree: Tree.Tree<U32>,length: U32,limit: Nat,
    scan_fuel: Nat,text_fuel: Nat,packed_fuel: Nat,stage: Phase,frames: Frames,
    remaining: {String.length(source) == rank : Nat},info: Cursor.SourceAt<source,offset,limit,tree,length,byte_at>,
    capacity: N.le(limit,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(length),3n),limit),room: N.le(U32.to_nat(length),scan_fuel),
    text_room: N.le(reserve(stage,rank),text_fuel),bytes_room: N.le(Fuel.budget(Scan.len(Wire.bytes(source))),packed_fuel),
    depth_room: N.le(level(frames),U32.to_nat(byte_at))}

def packed(+r: Nat,s: State<r>) -> Maybe<&1,Ref.Val>:
  State{_,_,i,t,n,_,g,_,f,phase,+frames,_,_,_,_,_,_,_,_} = s
  Space.run(f,g,t,n,packed_state(phase,i,packed_stack(frames)),depth(frames))

def text(+r: Nat,s: State<r>) -> Maybe<&2,J.Val>:
  State{+source,o,_,_,_,_,_,f,_,phase,frames,_,_,_,_,_,_,_,_} = s
  string_result(phase,f,P.Cur{source,o,String.length(source)},string_stack(frames))
