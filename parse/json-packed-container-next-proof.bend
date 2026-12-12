import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-packed-container-step-proof.bend as Step
import ./json-packed-string-trace-proof.bend as Trace
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def array_more(+p: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -v: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,44 <> s),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OArr{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(p,i),1),Ref.OArr{v <> seen} <> up},d) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -b : Ref.Open = Ref.OArr{v <> seen}
  -x = Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OArr{seen} <> up},d)
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{i,b,up},d)
  -sep = Space.run(1n+f,g,t,n,Ref.BSep{j,b,up},d)
  -z = Space.run(f,g,t,n,Ref.BValue{U32.add(j,1),b <> up},d)
  Equal.trans(Maybe<&1,Ref.Val>,x,mid,z,Step.array_item(1n+f,g,t,n,i,d,v,seen,up),
    Equal.trans(Maybe<&1,Ref.Val>,mid,sep,z,White.separator(p,44 <> s,t,n,i,g,f,d,b,up,cur,white,cap,{==}),
      Step.array_more(s,f,g,t,n,j,d,v <> seen,up,Trace.skip(p,44 <> s,t,n,i,cur))))

def object_more(+p: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -k: Bytes.Bytes,-v: Ref.Val,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,44 <> s),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OKey{seen,k} <> up},d) ==
      Space.run(f,g,t,n,Ref.BKey{U32.add(White.after(p,i),1),Ref.OObj{(k,v) <> seen} <> up},d) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -b : Ref.Open = Ref.OObj{(k,v) <> seen}
  -x = Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OKey{seen,k} <> up},d)
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{i,b,up},d)
  -sep = Space.run(1n+f,g,t,n,Ref.BSep{j,b,up},d)
  -z = Space.run(f,g,t,n,Ref.BKey{U32.add(j,1),b <> up},d)
  Equal.trans(Maybe<&1,Ref.Val>,x,mid,z,Step.object_item(1n+f,g,t,n,i,d,v,k,seen,up),
    Equal.trans(Maybe<&1,Ref.Val>,mid,sep,z,White.separator(p,44 <> s,t,n,i,g,f,d,b,up,cur,white,cap,{==}),
      Step.object_more(s,f,g,t,n,j,d,(k,v) <> seen,up,Trace.skip(p,44 <> s,t,n,i,cur))))

def array_close(+p: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -v: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,93 <> s),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OArr{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,v <> seen)},U32.add(White.after(p,i),1),up},U32.sub(d,1)) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -b : Ref.Open = Ref.OArr{v <> seen}
  -x = Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OArr{seen} <> up},d)
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{i,b,up},d)
  -sep = Space.run(1n+f,g,t,n,Ref.BSep{j,b,up},d)
  -z = Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,v <> seen)},U32.add(j,1),up},U32.sub(d,1))
  Equal.trans(Maybe<&1,Ref.Val>,x,mid,z,Step.array_item(1n+f,g,t,n,i,d,v,seen,up),
    Equal.trans(Maybe<&1,Ref.Val>,mid,sep,z,White.separator(p,93 <> s,t,n,i,g,f,d,b,up,cur,white,cap,{==}),
      Step.array_close(s,f,g,t,n,j,d,v <> seen,up,Trace.skip(p,93 <> s,t,n,i,cur))))

def object_close(+p: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -k: Bytes.Bytes,-v: Ref.Val,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,125 <> s),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OKey{seen,k} <> up},d) ==
      Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,(k,v) <> seen)},U32.add(White.after(p,i),1),up},U32.sub(d,1)) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -b : Ref.Open = Ref.OObj{(k,v) <> seen}
  -x = Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Ref.OKey{seen,k} <> up},d)
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{i,b,up},d)
  -sep = Space.run(1n+f,g,t,n,Ref.BSep{j,b,up},d)
  -z = Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{List.reverse(&1,Bytes.Bytes & Ref.Val,(k,v) <> seen)},U32.add(j,1),up},U32.sub(d,1))
  Equal.trans(Maybe<&1,Ref.Val>,x,mid,z,Step.object_item(1n+f,g,t,n,i,d,v,k,seen,up),
    Equal.trans(Maybe<&1,Ref.Val>,mid,sep,z,White.separator(p,125 <> s,t,n,i,g,f,d,b,up,cur,white,cap,{==}),
      Step.object_close(s,f,g,t,n,j,d,(k,v) <> seen,up,Trace.skip(p,125 <> s,t,n,i,cur))))
