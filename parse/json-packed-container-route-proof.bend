import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-packed-punctuation-dispatch-proof.bend as Dispatch
import ./json-packed-key-reject-proof.bend as Reject
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-byte-bound-proof.bend as Bound
import ./json-byte-dispatch-proof.bend as Word
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def first_at(+c: U32,+t: Tree.Tree<U32>,+i: U32,+d: U32,-open: Ref.Open,-up: List<&1,Ref.Open>,
    +not_arr: {U32.is_eq(c,93) == False{} : Bool},+not_obj: {U32.is_eq(c,125) == False{} : Bool},
    b: {Ref.first.b((Tree.reify(U32,t),c),i,open,up) == (Tree.reify(U32,t),Ref.first.b.open(open,i,up)) : Array<U32> & Ref.Sb}) ->
    {Ref.first.at(Tree.reify(U32,t),c,i,d,open,up) == (Tree.reify(U32,t),Ref.first.b.open(open,i,up),U32.add(d,1)) : Array<U32> & Ref.Sb & U32}:
  -a = Tree.reify(U32,t)
  %Equal.sym(Bool,U32.is_eq(c,93),False{},not_arr) :
    {Ref.level.r(Bool.pick(U32,Bool.or(_,U32.is_eq(c,125)),d,U32.add(d,1)),Ref.first.b((a,c),i,open,up)) == (a,Ref.first.b.open(open,i,up),U32.add(d,1)) : Array<U32> & Ref.Sb & U32}
  %Equal.sym(Bool,U32.is_eq(c,125),False{},not_obj) :
    {Ref.level.r(Bool.pick(U32,Bool.or(False{},_),d,U32.add(d,1)),Ref.first.b((a,c),i,open,up)) == (a,Ref.first.b.open(open,i,up),U32.add(d,1)) : Array<U32> & Ref.Sb & U32}
  Equal.cong(Array<U32> & Ref.Sb,Array<U32> & Ref.Sb & U32,r => Ref.level.r(U32.add(d,1),r),
    Ref.first.b((a,c),i,open,up),(a,Ref.first.b.open(open,i,up)),b)

def first(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -open: Ref.Open,-up: List<&1,Ref.Open>,+cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},+not_arr: {U32.is_eq(Scan.first(xs),93) == False{} : Bool},
    +not_obj: {U32.is_eq(Scan.first(xs),125) == False{} : Bool},room: {U32.is_lt(d,n) == True{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,open,up},d) == Space.run(f,g,t,n,Ref.first.b.open(open,White.after(p,i),up),U32.add(d,1)) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  +c = Scan.first(xs)
  -mid = Space.run(1n+f,g,t,n,Ref.BFirst{j,open,up},d)
  -end = Space.run(f,g,t,n,Ref.first.b.open(open,j,up),U32.add(d,1))
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BFirst{i,open,up},d),mid,end,
    White.first(p,xs,t,n,i,g,f,d,open,up,cur,white,cap,stop),
    Lead.first.step(Config.Loose{},f,g,t,n,j,xs,open,up,d,Ref.first.b.open(open,j,up),U32.add(d,1),Trace.skip(p,xs,t,n,i,cur),stop,room,
      first_at(c,t,j,d,open,up,not_arr,not_obj,Dispatch.first(c,t,j,open,up,stop,not_arr,not_obj,Word.byte(c,Bound.head(xs,octets))))))

def reject_after(+c: U32,+t: Tree.Tree<U32>,+i: U32,-open: Ref.Open,-up: List<&1,Ref.Open>,
    b: {Ref.sep.b((Tree.reify(U32,t),c),i,open,up) == (Tree.reify(U32,t),Ref.sep.b.close(open,c,U32.add(i,1),up)) : Array<U32> & Ref.Sb},
    dead: {Ref.sep.b.close(open,c,U32.add(i,1),up) == Ref.BFail{} : Ref.Sb}) ->
    {Ref.sep.b((Tree.reify(U32,t),c),i,open,up) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  -a = Tree.reify(U32,t)
  Equal.trans(Array<U32> & Ref.Sb,Ref.sep.b((a,c),i,open,up),(a,Ref.sep.b.close(open,c,U32.add(i,1),up)),(a,Ref.BFail{}),b,
    Equal.cong(Ref.Sb,Array<U32> & Ref.Sb,s => (a,s),Ref.sep.b.close(open,c,U32.add(i,1),up),Ref.BFail{},dead))

def sep_bad(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -open: Ref.Open,-up: List<&1,Ref.Open>,+cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},
    comma: {U32.is_eq(Scan.first(xs),44) == False{} : Bool},octets: Model.octets(xs),
    dead: {Ref.sep.b.close(open,Scan.first(xs),U32.add(White.after(p,i),1),up) == Ref.BFail{} : Ref.Sb}) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,open,up},d) == None{} : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  +c = Scan.first(xs)
  +d2 = Bool.pick(U32,Bool.or(U32.is_eq(c,93),U32.is_eq(c,125)),U32.sub(d,1),d)
  -a = Tree.reify(U32,t)
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{j,open,up},d)
  -end = Space.run(f,g,t,n,Ref.BFail{},d2)
  +bad = reject_after(c,t,j,open,up,Dispatch.sep(c,t,j,open,up,stop,comma,Word.byte(c,Bound.head(xs,octets))),dead)
  +reduce : {Ref.sep.at(a,c,j,d,open,up) == (a,Ref.BFail{},d2) : Array<U32> & Ref.Sb & U32} =
    Equal.cong(Array<U32> & Ref.Sb,Array<U32> & Ref.Sb & U32,s => Ref.level.r(d2,s),Ref.sep.b((a,c),j,open,up),(a,Ref.BFail{}),bad)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BSep{i,open,up},d),mid,None{},White.separator(p,xs,t,n,i,g,f,d,open,up,cur,white,cap,stop),
    Equal.trans(Maybe<&1,Ref.Val>,mid,end,None{},Lead.sep.step(Config.Loose{},f,g,t,n,j,xs,open,up,d,Ref.BFail{},d2,Trace.skip(p,xs,t,n,i,cur),stop,reduce),
      Reject.failed(f,g,t,n,d2)))

def array_close_bad(+c: U32,+i: U32,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,miss: {U32.is_eq(c,93) == False{} : Bool}) ->
    {Ref.sep.b.close(Ref.OArr{seen},c,i,up) == Ref.BFail{} : Ref.Sb}:
  %Equal.sym(Bool,U32.is_eq(c,93),False{},miss) : {Bool.pick(Ref.Sb,_,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,seen)},i,up},Ref.BFail{}) == Ref.BFail{} : Ref.Sb}
  {==}

def object_close_bad(+c: U32,+i: U32,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,miss: {U32.is_eq(c,125) == False{} : Bool}) ->
    {Ref.sep.b.close(Ref.OObj{seen},c,i,up) == Ref.BFail{} : Ref.Sb}:
  %Equal.sym(Bool,U32.is_eq(c,125),False{},miss) : {Bool.pick(Ref.Sb,_,Ref.BAfter{Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,seen)},i,up},Ref.BFail{}) == Ref.BFail{} : Ref.Sb}
  {==}
