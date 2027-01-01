import Base
import ./f32array.bend as F
import ./fold-view-proof.bend as V
import ./list-view-proof.bend as ListView
import ./list-build-proof.bend as Build
import ./trace-layout.bend as Trace
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L

def eight_lanes(~A: Data,~f: A -> F32 -> A,c: F.Cell,+acc: A) ->
  {F.fold.cell(~A,~f,acc,c) == F.fold.lanes(~A,~f,8n,c,0,acc) : A}:
  match c:
    case F.Cell{_,_,_,_,_,_,_,_}: {==}

def lanes(~A: Data,~f: A -> F32 -> A,n: Nat,+len: U32,+xs: List<&2,F.Cell>,+i: U32,+j: Nat,+acc: A,
  +hj: P.le(Nat.add(j,n),8n),+hi: P.le(Nat.add(Nat.add(Nat.mul(8n,U32.to_nat(i)),j),n),U32.to_nat(len))) ->
  {F.fold.lanes(~A,~f,n,P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),U32.from_nat(j),acc) ==
    V.scan(~A,~f,ListView.Packed{xs},n,Nat.add(Nat.mul(8n,U32.to_nat(i)),j),acc) : A}:
  match n:
    case 0n: {==}
    case 1n++p:
      +q = U32.to_nat(i)
      +base = Nat.mul(8n,q)
      +start = Nat.add(base,j)
      +next = Nat.add(base,1n+j)
      +w = U32.from_nat(j)
      +c = P.nth(F.Cell,F.zero(),xs,q)
      +j3 = Trace.strict_sum_left_bound(j,p,8n,hj)
      +j_nat = Build.address(j,8,j3)
      +at : {start == Nat.add(base,U32.to_nat(w)) : Nat} = Equal.cong(Nat,Nat,x => Nat.add(base,x),j,U32.to_nat(w),Equal.sym(Nat,U32.to_nat(w),j,j_nat))
      +element = ListView.observe(ListView.Packed{xs},start)
      +observed = V.observe_lane(xs,len,i,w,start,at,Trace.strict_sum_left_bound(start,p,U32.to_nat(len),hi),
        (%Equal.sym(Nat,U32.to_nat(w),j,j_nat) : P.lt(_,8n); j3))
      +enext = Equal.sym(Nat,1n+start,next,P.add_succ(base,j))
      +end_eq = Equal.trans(Nat,Nat.add(next,p),Nat.add(1n+start,p),Nat.add(start,1n+p),
        Equal.cong(Nat,Nat,x => Nat.add(x,p),next,1n+start,enext),V.sum_succ(start,p))
      %observed : {F.fold.lanes(~A,~f,p,c,U32.add(w,1),f(acc,_)) == V.scan(~A,~f,ListView.Packed{xs},p,1n+start,f(acc,element)) : A}
      %Equal.sym(U32,U32.add(w,1),U32.from_nat(1n+j),L.u32_add_one(w)) :
        {F.fold.lanes(~A,~f,p,c,_,f(acc,element)) == V.scan(~A,~f,ListView.Packed{xs},p,1n+start,f(acc,element)) : A}
      %enext : {F.fold.lanes(~A,~f,p,c,U32.from_nat(1n+j),f(acc,element)) == V.scan(~A,~f,ListView.Packed{xs},p,_,f(acc,element)) : A}
      lanes(~A,~f,p,len,xs,i,1n+j,f(acc,element),
        Trace.move_le(Nat.add(1n+j,p),Nat.add(j,1n+p),8n,V.sum_succ(j,p),hj),
        Trace.move_le(Nat.add(next,p),Nat.add(start,1n+p),U32.to_nat(len),end_eq,hi))

def width(+i: U32) -> Nat:
  Nat.mul(8n,U32.to_nat(i))

def lanes0(~A: Data,~f: A -> F32 -> A,+n: Nat,+len: U32,+xs: List<&2,F.Cell>,+i: U32,+acc: A,
  hj: P.le(n,8n),hi: P.le(Nat.add(width(i),n),U32.to_nat(len))) ->
  {F.fold.lanes(~A,~f,n,P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),0,acc) ==
    V.scan(~A,~f,ListView.Packed{xs},n,width(i),acc) : A}:
  +base = width(i)
  +z = Nat.add(base,0n)
  +e = Equal.sym(Nat,base,z,P.add_zero(base))
  %e : {F.fold.lanes(~A,~f,n,P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),0,acc) == V.scan(~A,~f,ListView.Packed{xs},n,_,acc) : A}
  lanes(~A,~f,n,len,xs,i,0n,acc,hj,Trace.move_le(Nat.add(z,n),Nat.add(base,n),U32.to_nat(len),
    Equal.cong(Nat,Nat,x => Nat.add(x,n),z,base,e),hi))
