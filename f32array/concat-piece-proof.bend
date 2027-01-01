import Base
import ./f32array.bend as A
import ./copy-proof.bend as Copy
import ./copy-list-proof.bend as CL
import ./list-view-proof.bend as V
import ./list-access-proof.bend as Access
import ./packed-proof.bend as B
import ./frame-proof.bend as F
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def extend(+n: U32,+sd: Nat,+src: List<&2,A.Cell>,+at: U32,+dst: List<&2,A.Cell>,+out: List<&2,A.Cell>,
  hs: P.lt(sd,32n),cs: F.covers(n,sd),prefix: Copy.Prefix(out,dst,U32.to_nat(at)),seg: Copy.Segment(out,src,0n,U32.to_nat(at),U32.to_nat(n))) ->
  {V.gather(V.Packed{out},Nat.add(U32.to_nat(at),U32.to_nat(n)),Nil{}) ==
   V.append(V.gather(V.Packed{dst},U32.to_nat(at),Nil{}),A.to_list(A.F32Array{n,B.heap(sd,src)})) : List<&2,F32>}:
  +j = U32.to_nat(at)
  +k = U32.to_nat(n)
  +a : V.Source = V.Packed{out}
  +b : V.Source = V.Packed{dst}
  +into : V.Source = V.Window{out,j}
  +from : V.Source = V.Window{src,0n}
  +old : V.Source = V.Packed{src}
  +win = V.gather(into,k,Nil{})
  +native = A.to_list(A.F32Array{n,B.heap(sd,src)})
  %Equal.sym(List<&2,F32>,V.gather(a,Nat.add(j,k),Nil{}),V.gather(a,j,win),CL.gather_shift(out,j,k,Nil{})) :
    {_ == V.append(V.gather(b,j,Nil{}),native) : List<&2,F32>}
  %Equal.sym(List<&2,F32>,V.gather(a,j,win),V.gather(b,j,win),V.agree(j,a,b,win,prefix)) :
    {_ == V.append(V.gather(b,j,Nil{}),native) : List<&2,F32>}
  %Equal.sym(List<&2,F32>,native,V.gather(old,k,Nil{}),Access.gather_view(n,sd,src,hs,cs)) :
    {V.gather(b,j,win) == V.append(V.gather(b,j,Nil{}),_) : List<&2,F32>}
  %CL.gather_append(b,j,Nil{},V.gather(old,k,Nil{})) : {V.gather(b,j,win) == _ : List<&2,F32>}
  Equal.cong(List<&2,F32>,List<&2,F32>,v => V.gather(b,j,v),win,V.gather(old,k,Nil{}),
    Equal.trans(List<&2,F32>,win,V.gather(from,k,Nil{}),V.gather(old,k,Nil{}),
      V.agree(k,into,from,Nil{},seg),
      Equal.sym(List<&2,F32>,V.gather(old,k,Nil{}),V.gather(from,k,Nil{}),CL.gather_shift(src,0n,k,Nil{}))))

def Written(+n: U32,+sd: Nat,+src: List<&2,A.Cell>,+at: U32,+dd: Nat,+dst: List<&2,A.Cell>) -> Type:
  &out: List<&2,A.Cell> ->
    {A.snd(A.copy(n,B.heap(sd,src),B.heap(dd,dst),0,at)) == B.heap(dd,out) : Array<A.Cell>} &
    P.le(Nat.pow(2n,dd),B.size(out)) &
    {V.gather(V.Packed{out},Nat.add(U32.to_nat(at),U32.to_nat(n)),Nil{}) ==
     V.append(V.gather(V.Packed{dst},U32.to_nat(at),Nil{}),A.to_list(A.F32Array{n,B.heap(sd,src)})) : List<&2,F32>}

def written(+n: U32,+sd: Nat,+src: List<&2,A.Cell>,+at: U32,+dd: Nat,+dst: List<&2,A.Cell>,hs: P.lt(sd,32n),cs: F.covers(n,sd),
  cert: Copy.Copied(U32.is_eq(B.offset(U32.or(0,at)),0),n,src,dst,0,at,sd,dd)) -> Written(n,sd,src,at,dd,dst):
  match cert:
    case Tuple{+out,Tuple{e,Tuple{size,Tuple{prefix,seg}}}}:
      e1 = Equal.cong(Array<A.Cell> & Array<A.Cell>,Array<A.Cell>,A.snd,A.copy(n,B.heap(sd,src),B.heap(dd,dst),0,at),
        (B.heap(sd,src),B.heap(dd,out)),e)
      (out,(e1,(size,extend(n,sd,src,at,dst,out,hs,cs,prefix,seg))))

def write_piece(+n: U32,+sd: Nat,+src: List<&2,A.Cell>,+at: U32,+dd: Nat,+dst: List<&2,A.Cell>,+len: U32,
  +hs: P.lt(sd,32n),+cs: F.covers(n,sd),hd: P.lt(dd,32n),cd: F.covers(len,dd),size: P.le(Nat.pow(2n,dd),B.size(dst)),
  +max: Nat,ec: {max == L.pow2(32n) : Nat},fit: P.lt(Nat.add(U32.to_nat(n),7n),max),
  room: P.le(Nat.add(U32.to_nat(at),U32.to_nat(n)),U32.to_nat(len))) -> Written(n,sd,src,at,dd,dst):
  written(n,sd,src,at,dd,dst,hs,cs,
    Copy.pick(U32.is_eq(B.offset(U32.or(0,at)),0),n,src,dst,0,at,n,len,sd,dd,{==},max,ec,fit,hs,hd,cs,cd,size,N.le_refl(U32.to_nat(n)),room))
