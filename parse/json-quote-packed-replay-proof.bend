import Base
import ./json-packed-string-proof.bend as Packed
import ./json-packed-string-trace-proof.bend as Trace
import ./json-quote-packed-failure-proof.bend as Fault
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Read
import ../json/string-scan-proof.bend as Span
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(+p: List<&2,U32>,+i: U32) -> U32:
  U32.add(i,U32.from_nat(Scan.len(p)))

def state(+i: U32,acc: Ref.W,key: Bool,stack: List<&1,Ref.Open>) -> Ref.Sb:
  Ref.BEsc{i,acc,key,stack}

def run(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,acc: Ref.W,key: Bool,stack: List<&1,Ref.Open>,+depth: U32) -> Maybe<&1,Ref.Val>:
  Packed.R(f,g,t,n,state(i,acc,key,stack),depth)

def chunk(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,-out: Ref.Sb,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),+oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    stop: {Ref.plain(Scan.first(xs)) == False{} : Bool},
    hit: Fault.Escape(t,n,offset(p,i),Scan.first(xs),Writer.feed(p,acc),key,stack,out)) ->
    {run(1n+f,g,t,n,i,acc,key,stack,depth) == Packed.R(f,g,t,n,out,depth) : Maybe<&1,Ref.Val>}:
  +j = offset(p,i)
  +c = Scan.first(xs)
  +jcur = Trace.skip(p,xs,t,n,i,cur)
  +pos = Scan.cur.len(xs,t,n,j,jcur)
  +room = Span.room.of(p,xs,t,n,i,g,cap,cur)
  -a = Tree.reify(U32,t)
  -target = Packed.R(f,g,t,n,out,depth)
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.plain,g,a,n,i),(a,j,c),Read.run.walk(~Ref.plain,p,g,xs,t,n,i,j,cur,oks,room,stop,pos)) :
    {Ref.runb(f,g,Ref.level.r(depth,Ref.esc.r(False{},n,i,acc,key,stack,_)),n,False{},n) == target : Maybe<&1,Ref.Val>}
  %Equal.sym(Nat,U32.to_nat(U32.sub(j,i)),Scan.len(p),Scan.gap(p,xs,n,i,j,Scan.cur.len(List.append(&2,U32,p,xs),t,n,i,cur),pos)) :
    {Ref.runb(f,g,Ref.level.r(depth,Ref.esc.r.go(False{},n,j,c,key,stack,Ref.w.span.go(_,Bytes.peek(a,i),i,acc))),n,False{},n) == target : Maybe<&1,Ref.Val>}
  %Equal.sym(Array<U32> & Ref.W,Ref.w.span.go(Scan.len(p),Bytes.peek(a,i),i,acc),(a,Writer.feed(p,acc)),Read.span(p,xs,t,n,i,acc,cur)) :
    {Ref.runb(f,g,Ref.level.r(depth,Ref.esc.r.go(False{},n,j,c,key,stack,_)),n,False{},n) == target : Maybe<&1,Ref.Val>}
  Equal.cong(Array<U32> & Ref.Sb,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.level.r(depth,r),n,False{},n),
    Ref.esc.b(False{},(a,c),n,j,Writer.feed(p,acc),key,stack),(a,out),hit)

def jump(f: Nat,+p: List<&2,U32>,+xs: List<&2,U32>,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,-out: Ref.Sb,
    cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    stop: {Ref.plain(Scan.first(xs)) == False{} : Bool},hit: Fault.Escape(t,n,offset(p,i),Scan.first(xs),Writer.feed(p,acc),key,stack,out),
    resume: @+left: Nat -> {Packed.R(left,g,t,n,out,depth) == None{} : Maybe<&1,Ref.Val>}) ->
    {run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+ +k: Equal.trans(Maybe<&1,Ref.Val>,run(1n+k,g,t,n,i,acc,key,stack,depth),Packed.R(k,g,t,n,out,depth),None{},
      chunk(p,xs,k,g,t,n,i,acc,key,stack,depth,out,cur,oks,cap,stop,hit),resume(k))

def dead(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+depth: U32) -> {Packed.R(f,g,t,n,Ref.BFail{},depth) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+k: {==}

def fails(+f: Nat,+p: List<&2,U32>,+xs: List<&2,U32>,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    stop: {Ref.plain(Scan.first(xs)) == False{} : Bool},hit: Fault.Escape(t,n,offset(p,i),Scan.first(xs),Writer.feed(p,acc),key,stack,Ref.BFail{})) ->
    {run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  jump(f,p,xs,g,t,n,i,acc,key,stack,depth,Ref.BFail{},cur,oks,cap,stop,hit,+k => dead(k,g,t,n,depth))
