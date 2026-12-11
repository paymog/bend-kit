import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Config
import ../json/hub/string-scan-proof.bend as StringScan
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def R(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,state: Ref.Sb,+depth: U32) -> Maybe<&1,Ref.Val>:
  Ref.runb(f,g,(Tree.reify(U32,t),state,depth),n,False{},n)

def chunk(+p: List<&2,U32>,+c: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+i: U32,+j: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,-out: Ref.Sb,+depth: U32,+f: Nat,
    cur: Scan.Cur(List.append(&2,U32,p,c <> rest),t,n,i),oks: Scan.Oks(~Ref.plain,p),room: N.le(Scan.len(p),g),
    stop: {Ref.plain(c) == False{} : Bool},pos: {Nat.add(Scan.len(c <> rest),U32.to_nat(j)) == U32.to_nat(n) : Nat},
    hit: {Ref.esc.b(False{},(Tree.reify(U32,t),c),n,j,Writer.feed(p,acc),key,stack) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}) ->
    {R(1n+f,g,t,n,Ref.BEsc{i,acc,key,stack},depth) == R(f,g,t,n,out,depth) : Maybe<&1,Ref.Val>}:
  %StringScan.str.step.r(Config.Loose{},p,c,rest,t,n,g,i,j,acc,key,stack,depth,f,cur,oks,room,stop,pos) :
    {_ == R(f,g,t,n,out,depth) : Maybe<&1,Ref.Val>}
  Equal.cong(Array<U32> & Ref.Sb,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.level.r(depth,r),n,False{},n),
    Ref.esc.b(False{},(Tree.reify(U32,t),c),n,j,Writer.feed(p,acc),key,stack),(Tree.reify(U32,t),out),hit)

def close(+p: List<&2,U32>,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+i: U32,+j: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,+f: Nat,
    cur: Scan.Cur(List.append(&2,U32,p,34 <> rest),t,n,i),oks: Scan.Oks(~Ref.plain,p),room: N.le(Scan.len(p),g),
    pos: {Nat.add(Scan.len(34 <> rest),U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
    {R(1n+f,g,t,n,Ref.BEsc{i,acc,key,stack},depth) ==
      R(f,g,t,n,Ref.str.b.done(key,Ref.w.done(Writer.feed(p,acc)),U32.add(j,1),stack),depth) : Maybe<&1,Ref.Val>}:
  chunk(p,34,rest,t,n,g,i,j,acc,key,stack,Ref.str.b.done(key,Ref.w.done(Writer.feed(p,acc)),U32.add(j,1),stack),depth,f,
    cur,oks,room,{==},pos,{==})
