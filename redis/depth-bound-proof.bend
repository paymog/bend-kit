import Base
import ./pure.bend as R
import ./aggregate-finish-proof.bend as Agg
import ./frame-depth-proof.bend as Frames
import ./step-progress-proof.bend as P
import ./driver-rebase-proof.bend as Driver
import ./rebase-search-proof.bend as Search
import ./line-step-rebase-proof.bend as Line
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Within(+cut: U32,+i: U32,+d: Nat) -> Type:
  N.le(Nat.add(U32.to_nat(cut),d),U32.to_nat(i))

def DepthBound(s: R.St,+cut: U32) -> Type:
  match s:
    case R.SHead{i,stack}: Within(cut,i,Agg.size(stack))
    case R.SLine{t,i,scan,stack}: Within(cut,i,Agg.size(stack))
    case R.SBlob{k,n,i,stack}: Within(cut,i,Agg.size(stack))
    case R.SDone{v,i,stack}: Within(cut,i,Agg.size(stack))
    case R.SWait{s1}: DepthBound(s1,cut)
    case _: Unit

def start(+cut: U32,+i: U32,within: N.le(U32.to_nat(cut),U32.to_nat(i))) -> Within(cut,i,0n):
  +k = U32.to_nat(cut)
  +h : N.le(Nat.add(k,0n),U32.to_nat(i)) = (%Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : N.le(_,U32.to_nat(i)); within)
  h

def cursor(+cut: U32,+i: U32,+j: U32,+d: Nat,within: Within(cut,i,d),forward: N.le(U32.to_nat(i),U32.to_nat(j))) -> Within(cut,j,d):
  N.le_trans(Nat.add(U32.to_nat(cut),d),U32.to_nat(i),U32.to_nat(j),within,forward)

def pushed(+cut: U32,+i: U32,+j: U32,+d: Nat,within: Within(cut,i,d),forward: N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(j))) ->
    Within(cut,j,1n+d):
  +k = U32.to_nat(cut)
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +grow : N.le(Nat.add(k,1n+d),1n+x) = (
    %Equal.sym(Nat,Nat.add(k,1n+d),1n+Nat.add(k,d),N.add_succ(k,d)) : N.le(_,1n+x)
    N.succ_le_succ(Nat.add(k,d),x,within))
  +near : N.le(1n+x,Nat.add(x,2n)) = (
    %Equal.sym(Nat,1n+x,Nat.add(x,1n),N.add_comm(1n,x)) : N.le(_,Nat.add(x,2n))
    N.add_le_add_left(1n,2n,x,{==}))
  N.le_trans(Nat.add(k,1n+d),1n+x,y,grow,N.le_trans(1n+x,Nat.add(x,2n),y,near,forward))

def popped(+cut: U32,+i: U32,+d: Nat,within: Within(cut,i,1n+d)) -> Within(cut,i,d):
  +k = U32.to_nat(cut)
  N.le_trans(Nat.add(k,d),Nat.add(k,1n+d),U32.to_nat(i),N.add_le_add_left(d,1n+d,k,N.le_add_left(d,1n)),within)

def shifted_cursor(+cut: U32,+i: U32,+d: Nat,+from: N.le(U32.to_nat(cut),U32.to_nat(i)),within: Within(cut,i,d)) ->
    Within(0,U32.sub(i,cut),d):
  +x = U32.to_nat(i)
  +k = U32.to_nat(cut)
  +j = U32.to_nat(U32.sub(i,cut))
  +at = Equal.sym(Nat,Nat.add(k,j),x,Search.offset_sum(i,cut,k,{==},from))
  +bound : N.le(Nat.add(k,d),Nat.add(k,j)) = (%at : N.le(Nat.add(k,d),_); within)
  Line.le_shift(Nat.add(k,d),Nat.add(k,j),d,j,k,{==},{==},bound)

def at_most_cursor(+cut: U32,+i: U32,+d: Nat,bound: Within(cut,i,d)) -> N.le(d,U32.to_nat(i)):
  +c = U32.to_nat(cut)
  N.le_trans(d,Nat.add(c,d),U32.to_nat(i),N.le_add_left(d,c),bound)
