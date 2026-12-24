import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-open-proof.bend as Open
import ./json-packed-container-space-proof.bend as White
import ./json-packed-string-trace-proof.bend as Trace
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def first(obj: Bool) -> Ref.Open:
  match obj:
    case False{}: Ref.OArr{Nil{}}
    case True{}: Ref.OObj{Nil{}}

def opening(obj: Bool) -> U32:
  match obj:
    case False{}: 91
    case True{}: 123

def wrong(obj: Bool) -> U32:
  match obj:
    case False{}: 125
    case True{}: 93

def mismatch(obj: Bool,+t: Tree.Tree<U32>,+i: U32,+d: U32,-up: List<&1,Ref.Open>) ->
    {Ref.first.at(Tree.reify(U32,t),wrong(obj),i,d,first(obj),up) == (Tree.reify(U32,t),Ref.BFail{},d) : Array<U32> & Ref.Sb & U32}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def stop(obj: Bool) -> {Ref.is_ws(wrong(obj)) == False{} : Bool}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def begin(obj: Bool,+p: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    cur: Scan.Cur(List.append(&2,U32,p,opening(obj) <> s),t,n,i),before: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BFirst{U32.add(White.after(p,i),1),first(obj),up},d) : Maybe<&1,Ref.Val>}:
  match obj:
    case False{}: Open.array(p,s,f,g,t,n,i,d,up,cur,before,cap)
    case True{}: Open.object(p,s,f,g,t,n,i,d,up,cur,before,cap)

def packed(+obj: Bool,+p: List<&2,U32>,+q: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -up: List<&1,Ref.Open>,+cur: Scan.Cur(List.append(&2,U32,p,opening(obj) <> List.append(&2,U32,q,wrong(obj) <> s)),t,n,i),
    before: Scan.Oks(~Ref.is_ws,p),post: Scan.Oks(~Ref.is_ws,q),+cap: N.le(U32.to_nat(n),g),room: {U32.is_lt(d,n) == True{} : Bool}) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>}:
  +a = opening(obj)
  +b = wrong(obj)
  +after : List<&2,U32> = b <> s
  +body = List.append(&2,U32,q,after)
  +j = White.after(p,i)
  +k = U32.add(j,1)
  +l = White.after(q,k)
  +inside = Scan.cur.next(a,body,t,n,j,Trace.skip(p,a <> body,t,n,i,cur))
  -fr = first(obj)
  -start = Space.run(2n+f,g,t,n,Ref.BValue{i,up},d)
  -scan = Space.run(1n+f,g,t,n,Ref.BFirst{k,fr,up},d)
  -at = Space.run(1n+f,g,t,n,Ref.BFirst{l,fr,up},d)
  -dead = Space.run(f,g,t,n,Ref.BFail{},d)
  Equal.trans(Maybe<&1,Ref.Val>,start,scan,None{},begin(obj,p,body,1n+f,g,t,n,i,d,up,cur,before,cap),
    Equal.trans(Maybe<&1,Ref.Val>,scan,at,None{},White.first(q,after,t,n,k,g,f,d,fr,up,inside,post,cap,stop(obj)),
      Equal.trans(Maybe<&1,Ref.Val>,at,dead,None{},Lead.first.step(Config.Loose{},f,g,t,n,l,after,fr,up,d,Ref.BFail{},d,Trace.skip(q,after,t,n,k,inside),stop(obj),room,
        mismatch(obj,t,l,d,up)),Space.packed_fail(f,g,t,n,d))))
