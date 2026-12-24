import Base
import ./json-whitespace-proof.bend as Space
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def array(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    cur: Scan.Cur(91 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BFirst{U32.add(i,1),Ref.OArr{Nil{}},up},d) : Maybe<&1,Ref.Val>}:
  Lead.value.step(Config.Loose{},f,g,t,n,i,91 <> rest,up,d,Ref.BFirst{U32.add(i,1),Ref.OArr{Nil{}},up},cur,{==},{==})

def object(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    cur: Scan.Cur(123 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BFirst{U32.add(i,1),Ref.OObj{Nil{}},up},d) : Maybe<&1,Ref.Val>}:
  Lead.value.step(Config.Loose{},f,g,t,n,i,123 <> rest,up,d,Ref.BFirst{U32.add(i,1),Ref.OObj{Nil{}},up},cur,{==},{==})

def empty_array(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    room: {U32.is_lt(d,n) == True{} : Bool},cur: Scan.Cur(93 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,Ref.OArr{Nil{}},up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{Nil{}},U32.add(i,1),up},d) : Maybe<&1,Ref.Val>}:
  Lead.first.step(Config.Loose{},f,g,t,n,i,93 <> rest,Ref.OArr{Nil{}},up,d,Ref.BAfter{Ref.Arr{Nil{}},U32.add(i,1),up},d,cur,{==},room,{==})

def empty_object(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    room: {U32.is_lt(d,n) == True{} : Bool},cur: Scan.Cur(125 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,Ref.OObj{Nil{}},up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{Nil{}},U32.add(i,1),up},d) : Maybe<&1,Ref.Val>}:
  Lead.first.step(Config.Loose{},f,g,t,n,i,125 <> rest,Ref.OObj{Nil{}},up,d,Ref.BAfter{Ref.Obj{Nil{}},U32.add(i,1),up},d,cur,{==},room,{==})

def array_more(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,cur: Scan.Cur(44 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,Ref.OArr{seen},up},d) == Space.run(f,g,t,n,Ref.BValue{U32.add(i,1),Ref.OArr{seen} <> up},d) : Maybe<&1,Ref.Val>}:
  Lead.sep.step(Config.Loose{},f,g,t,n,i,44 <> rest,Ref.OArr{seen},up,d,Ref.BValue{U32.add(i,1),Ref.OArr{seen} <> up},d,cur,{==},{==})

def object_more(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,cur: Scan.Cur(44 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,Ref.OObj{seen},up},d) == Space.run(f,g,t,n,Ref.BKey{U32.add(i,1),Ref.OObj{seen} <> up},d) : Maybe<&1,Ref.Val>}:
  Lead.sep.step(Config.Loose{},f,g,t,n,i,44 <> rest,Ref.OObj{seen},up,d,Ref.BKey{U32.add(i,1),Ref.OObj{seen} <> up},d,cur,{==},{==})

def array_close(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,cur: Scan.Cur(93 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,Ref.OArr{seen},up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,seen)},U32.add(i,1),up},U32.sub(d,1)) : Maybe<&1,Ref.Val>}:
  Lead.sep.step(Config.Loose{},f,g,t,n,i,93 <> rest,Ref.OArr{seen},up,d,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,seen)},U32.add(i,1),up},U32.sub(d,1),cur,{==},{==})

def object_close(+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,cur: Scan.Cur(125 <> rest,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,Ref.OObj{seen},up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,seen)},U32.add(i,1),up},U32.sub(d,1)) : Maybe<&1,Ref.Val>}:
  Lead.sep.step(Config.Loose{},f,g,t,n,i,125 <> rest,Ref.OObj{seen},up,d,Ref.BAfter{Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,seen)},U32.add(i,1),up},U32.sub(d,1),cur,{==},{==})

def array_item(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-v: Ref.Val,
    -seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>) ->
    {Space.run(1n+f,g,t,n,Ref.BAfter{v,i,Ref.OArr{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BSep{i,Ref.OArr{v <> seen},up},d) : Maybe<&1,Ref.Val>}:
  {==}

def object_item(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-v: Ref.Val,-k: Bytes.Bytes,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>) ->
    {Space.run(1n+f,g,t,n,Ref.BAfter{v,i,Ref.OKey{seen,k} <> up},d) ==
      Space.run(f,g,t,n,Ref.BSep{i,Ref.OObj{(k,v) <> seen},up},d) : Maybe<&1,Ref.Val>}:
  {==}
