import Base
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-container-space-proof.bend as White
import ./json-packed-container-step-proof.bend as Step
import ./json-packed-container-route-proof.bend as Route
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def refocus(f: Nat,+p: List<&2,U32>,+xs: List<&2,U32>,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BValue{White.after(p,i),up},d) : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+ +left:
      +j = White.after(p,i)
      Space.packed_value(p,xs,t,n,g,left,i,j,up,d,cur,white,Suffix.run_room(p,xs,t,n,i,g,cur,cap),stop,
        Scan.cur.len(xs,t,n,j,Trace.skip(p,xs,t,n,i,cur)))

def array(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,91 <> xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) ==
      Space.run(f,g,t,n,Ref.BFirst{U32.add(White.after(p,i),1),Ref.OArr{Nil{}},up},d) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -a = Space.run(1n+f,g,t,n,Ref.BValue{i,up},d)
  -b = Space.run(1n+f,g,t,n,Ref.BValue{j,up},d)
  -c = Space.run(f,g,t,n,Ref.BFirst{U32.add(j,1),Ref.OArr{Nil{}},up},d)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,c,refocus(1n+f,p,91 <> xs,g,t,n,i,d,up,cur,white,cap,{==}),
    Step.array(xs,f,g,t,n,j,d,up,Trace.skip(p,91 <> xs,t,n,i,cur)))

def object(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,123 <> xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) ==
      Space.run(f,g,t,n,Ref.BFirst{U32.add(White.after(p,i),1),Ref.OObj{Nil{}},up},d) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -a = Space.run(1n+f,g,t,n,Ref.BValue{i,up},d)
  -b = Space.run(1n+f,g,t,n,Ref.BValue{j,up},d)
  -c = Space.run(f,g,t,n,Ref.BFirst{U32.add(j,1),Ref.OObj{Nil{}},up},d)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,c,refocus(1n+f,p,123 <> xs,g,t,n,i,d,up,cur,white,cap,{==}),
    Step.object(xs,f,g,t,n,j,d,up,Trace.skip(p,123 <> xs,t,n,i,cur)))

def array_items(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),+white: Scan.Oks(~Ref.is_ws,p),+cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},not_arr: {U32.is_eq(Scan.first(xs),93) == False{} : Bool},
    not_obj: {U32.is_eq(Scan.first(xs),125) == False{} : Bool},room: {U32.is_lt(d,n) == True{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,Ref.OArr{Nil{}},up},d) == Space.run(f,g,t,n,Ref.BValue{i,Ref.OArr{Nil{}} <> up},U32.add(d,1)) : Maybe<&1,Ref.Val>}:
  +next_depth = U32.add(d,1)
  -frame : Ref.Open = Ref.OArr{Nil{}}
  -stack : List<&1,Ref.Open> = frame <> up
  -a = Space.run(1n+f,g,t,n,Ref.BFirst{i,frame,up},d)
  -b = Space.run(f,g,t,n,Ref.BValue{White.after(p,i),stack},next_depth)
  -c = Space.run(f,g,t,n,Ref.BValue{i,stack},next_depth)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,c,Route.first(p,xs,f,g,t,n,i,d,frame,up,cur,white,cap,stop,not_arr,not_obj,room,octets),
    Equal.sym(Maybe<&1,Ref.Val>,c,b,refocus(f,p,xs,g,t,n,i,next_depth,stack,cur,white,cap,stop)))

def refocus_key(f: Nat,+p: List<&2,U32>,+xs: List<&2,U32>,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(f,g,t,n,Ref.BKey{i,stack},d) == Space.run(f,g,t,n,Ref.BKey{White.after(p,i),stack},d) : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+ +left: White.key(p,xs,t,n,i,g,left,d,stack,cur,white,cap,stop)

def object_fields(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),+white: Scan.Oks(~Ref.is_ws,p),+cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},not_arr: {U32.is_eq(Scan.first(xs),93) == False{} : Bool},
    not_obj: {U32.is_eq(Scan.first(xs),125) == False{} : Bool},room: {U32.is_lt(d,n) == True{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,Ref.OObj{Nil{}},up},d) == Space.run(f,g,t,n,Ref.BKey{i,Ref.OObj{Nil{}} <> up},U32.add(d,1)) : Maybe<&1,Ref.Val>}:
  +next_depth = U32.add(d,1)
  -frame : Ref.Open = Ref.OObj{Nil{}}
  -stack : List<&1,Ref.Open> = frame <> up
  -a = Space.run(1n+f,g,t,n,Ref.BFirst{i,frame,up},d)
  -b = Space.run(f,g,t,n,Ref.BKey{White.after(p,i),stack},next_depth)
  -c = Space.run(f,g,t,n,Ref.BKey{i,stack},next_depth)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,c,Route.first(p,xs,f,g,t,n,i,d,frame,up,cur,white,cap,stop,not_arr,not_obj,room,octets),
    Equal.sym(Maybe<&1,Ref.Val>,c,b,refocus_key(f,p,xs,g,t,n,i,next_depth,stack,cur,white,cap,stop)))
