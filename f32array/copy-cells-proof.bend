import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ../lemmas/array.bend as Arr
import bend-mathlib@0.8.0.0/nat.bend as N

def read(+xs: List<&2,A.Cell>,+j: Nat) -> A.Cell:
  P.nth(A.Cell,A.zero(),xs,j)

def put(+xs: List<&2,A.Cell>,+j: Nat,v: A.Cell) -> List<&2,A.Cell>:
  P.upd(A.Cell,A.zero(),xs,j,v)

def move_cells(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat) -> List<&2,A.Cell>:
  match n:
    case 0n: dst
    case 1n++p: move_cells(p,src,put(dst,d,read(src,s)),1n+s,1n+d)

def push_size(+dst: List<&2,A.Cell>,+i: Nat,+v: A.Cell,+cap: Nat,h: P.le(cap,B.size(dst))) -> P.le(cap,B.size(put(dst,i,v))):
  %Equal.sym(Nat,B.size(put(dst,i,v)),B.size(dst),P.len_upd(A.Cell,A.zero(),dst,i,v)) : P.le(cap,_)
  h

def preserves_size(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+cap: Nat,h: P.le(cap,B.size(dst))) ->
  P.le(cap,B.size(move_cells(n,src,dst,s,d))):
  match n:
    case 0n: h
    case 1n++p:
      +v = read(src,s)
      preserves_size(p,src,put(dst,d,v),1n+s,1n+d,cap,push_size(dst,d,v,cap,h))

def before(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+j: Nat,+h: P.lt(j,d)) ->
  {read(move_cells(n,src,dst,s,d),j) == read(dst,j) : A.Cell}:
  match n:
    case 0n: {==}
    case 1n++p:
      +v = read(src,s)
      +out = put(dst,d,v)
      Equal.trans(A.Cell,read(move_cells(p,src,out,1n+s,1n+d),j),read(out,j),read(dst,j),
        before(p,src,out,1n+s,1n+d,j,N.lt_trans(j,d,1n+d,h,N.lt_succ_self(d))),
        Equal.sym(A.Cell,read(dst,j),read(out,j),C.nth_upd_ne(A.Cell,A.zero(),dst,j,d,v,Trace.ne_of_lt(j,d,h))))

def point(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,j: Nat,+h: P.lt(j,n),+cap: P.le(Nat.add(d,n),B.size(dst))) ->
  {read(move_cells(n,src,dst,s,d),Nat.add(d,j)) == read(src,Nat.add(s,j)) : A.Cell}:
  match n:
    case 0n: Empty.absurd({read(dst,Nat.add(d,j)) == read(src,Nat.add(s,j)) : A.Cell},P.lt_zero(j,h))
    case 1n++p:
      match j:
        case 0n:
          +v = read(src,s)
          +out = put(dst,d,v)
          %P.add_zero(d) : {read(move_cells(p,src,out,1n+s,1n+d),_) == read(src,Nat.add(s,0n)) : A.Cell}
          %P.add_zero(s) : {read(move_cells(p,src,out,1n+s,1n+d),d) == read(src,_) : A.Cell}
          Equal.trans(A.Cell,read(move_cells(p,src,out,1n+s,1n+d),d),read(out,d),v,
            before(p,src,out,1n+s,1n+d,d,N.lt_succ_self(d)),
            Equal.sym(A.Cell,v,read(out,d),P.nth_upd_same(A.Cell,A.zero(),dst,d,v,Trace.strict_sum_left_bound(d,p,B.size(dst),cap))))
        case 1n++q:
          +v = read(src,s)
          +out = put(dst,d,v)
          %P.add_succ(d,q) : {read(move_cells(p,src,out,1n+s,1n+d),_) == read(src,Nat.add(s,1n+q)) : A.Cell}
          %P.add_succ(s,q) : {read(move_cells(p,src,out,1n+s,1n+d),Nat.add(1n+d,q)) == read(src,_) : A.Cell}
          point(p,src,out,1n+s,1n+d,q,h,push_size(dst,d,v,Nat.add(1n+d,p),
            Trace.move_le(Nat.add(1n+d,p),Nat.add(d,1n+p),B.size(dst),P.add_succ(d,p),cap)))

def ignored(-a: Array<A.Cell>,-b: Array<A.Cell>,+s: U32,+d: U32,snap: Arr.Snapshot(A.Cell,a)) ->
  {A.copy.cells(0n,Array.get(A.Cell,a,s),b,s,d) == (a,b) : Array<A.Cell> & Array<A.Cell>}:
  match snap:
    case Tuple{+t,Tuple{e,_}}:
      %e : {A.copy.cells(0n,Array.get(A.Cell,_,s),b,s,d) == (_,b) : Array<A.Cell> & Array<A.Cell>}
      %Arr.tree_get(A.Cell,t,s) : {A.copy.cells(0n,_,b,s,d) == (Arr.reify(A.Cell,t),b) : Array<A.Cell> & Array<A.Cell>}
      {==}

def index_bound(+i: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},h: P.lt(i,cap)) -> {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  L.u32_to_from_nat(i,(%ec : N.lt(i,_); G.nat_lt(i,cap,h)))

def copy_cells(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+ds: Nat,+dd: Nat,
  +hs: P.lt(ds,32n),+hd: P.lt(dd,32n),+sz: P.le(Nat.pow(2n,dd),B.size(dst)),+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  +sl: P.le(Nat.add(s,n),Nat.pow(2n,ds)),+dl: P.le(Nat.add(d,n),Nat.pow(2n,dd)),+sw: P.le(Nat.add(s,n),cap),+dw: P.le(Nat.add(d,n),cap)) ->
  {A.copy.cells(n,Array.get(A.Cell,B.heap(ds,src),U32.from_nat(s)),B.heap(dd,dst),U32.from_nat(s),U32.from_nat(d)) ==
    (B.heap(ds,src),B.heap(dd,move_cells(n,src,dst,s,d))) : Array<A.Cell> & Array<A.Cell>}:
  match n:
    case 0n: ignored(B.heap(ds,src),B.heap(dd,dst),U32.from_nat(s),U32.from_nat(d),Arr.snapshot(A.Cell,B.heap(ds,src)))
    case 1n++p:
      +i = U32.from_nat(s)
      +j = U32.from_nat(d)
      +i2 = U32.from_nat(1n+s)
      +j2 = U32.from_nat(1n+d)
      +x = read(src,s)
      +q = put(dst,d,x)
      +future = move_cells(p,src,q,1n+s,1n+d)
      +sp = Nat.pow(2n,ds)
      +dp = Nat.pow(2n,dd)
      +ei = index_bound(s,cap,ec,Trace.strict_sum_left_bound(s,p,cap,sw))
      +ej = index_bound(d,cap,ec,Trace.strict_sum_left_bound(d,p,cap,dw))
      hi : P.lt(U32.to_nat(i),sp) = (%Equal.sym(Nat,U32.to_nat(i),s,ei) : P.lt(_,sp); Trace.strict_sum_left_bound(s,p,sp,sl))
      hj : P.lt(U32.to_nat(j),dp) = (%Equal.sym(Nat,U32.to_nat(j),d,ej) : P.lt(_,dp); Trace.strict_sum_left_bound(d,p,dp,dl))
      %P.get_r(A.Cell,A.zero(),ds,src,i,hs,hi) :
        {A.copy.cells(1n+p,_,B.heap(dd,dst),i,j) == (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(Nat,U32.to_nat(i),s,ei) :
        {A.copy.cells(p,Array.get(A.Cell,B.heap(ds,src),U32.add(i,1)),Array.set(A.Cell,B.heap(dd,dst),j,read(src,_)),U32.add(i,1),U32.add(j,1)) ==
          (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(U32,U32.add(i,1),i2,L.u32_add_one(i)) :
        {A.copy.cells(p,Array.get(A.Cell,B.heap(ds,src),_),Array.set(A.Cell,B.heap(dd,dst),j,x),_,U32.add(j,1)) ==
          (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(U32,U32.add(j,1),j2,L.u32_add_one(j)) :
        {A.copy.cells(p,Array.get(A.Cell,B.heap(ds,src),i2),Array.set(A.Cell,B.heap(dd,dst),j,x),i2,_) ==
          (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      %P.set_r(A.Cell,A.zero(),dd,dst,j,x,hd,hj,sz) :
        {A.copy.cells(p,Array.get(A.Cell,B.heap(ds,src),i2),_,i2,j2) == (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(Nat,U32.to_nat(j),d,ej) :
        {A.copy.cells(p,Array.get(A.Cell,B.heap(ds,src),i2),B.heap(dd,put(dst,_,x)),i2,j2) ==
          (B.heap(ds,src),B.heap(dd,future)) : Array<A.Cell> & Array<A.Cell>}
      copy_cells(p,src,q,1n+s,1n+d,ds,dd,hs,hd,push_size(dst,d,x,dp,sz),cap,ec,
        Trace.move_le(Nat.add(1n+s,p),Nat.add(s,1n+p),sp,P.add_succ(s,p),sl),
        Trace.move_le(Nat.add(1n+d,p),Nat.add(d,1n+p),dp,P.add_succ(d,p),dl),
        Trace.move_le(Nat.add(1n+s,p),Nat.add(s,1n+p),cap,P.add_succ(s,p),sw),
        Trace.move_le(Nat.add(1n+d,p),Nat.add(d,1n+p),cap,P.add_succ(d,p),dw))
