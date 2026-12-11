import Base
import ./f32array.bend as F
import ./fold-view-proof.bend as V
import ./fold-packed-proof.bend as K
import ./list-view-proof.bend as ListView
import ./frame-proof.bend as Frame
import ./packed-proof.bend as B
import ./allocation-proof.bend as Alloc
import ./trace-layout.bend as Trace
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ../lemmas/array.bend as Arr
import bend-mathlib@0.8.0.0/nat.bend as N

def span(+n: Nat,+r: Nat) -> Nat:
  Nat.add(Nat.mul(8n,n),r)

def span_succ(+n: Nat,+r: Nat) -> {span(1n+n,r) == Nat.add(8n,span(n,r)) : Nat}:
  Equal.cong(Nat,Nat,x => Nat.add(x,r),Nat.mul(8n,1n+n),8n+Nat.mul(8n,n),Trace.eight_succ(n))

def start_step(+i: U32,+cap: Nat,ec: {cap == L.pow2(30n) : Nat},h: P.lt(U32.to_nat(i),cap)) ->
  {K.width(U32.add(i,1)) == Nat.add(K.width(i),8n) : Nat}:
  +q = U32.to_nat(i)
  +j = U32.add(i,1)
  +ej = Alloc.increment_nat(i,(%ec : P.lt(q,_); h))
  Equal.trans(Nat,K.width(j),Nat.mul(8n,1n+q),Nat.add(K.width(i),8n),
    Equal.cong(Nat,Nat,x => Nat.mul(8n,x),U32.to_nat(j),1n+q,ej),N.mul_succ(8n,q))

def active_slot(+len: U32,+i: U32,h: P.lt(K.width(i),U32.to_nat(len))) ->
  P.lt(U32.to_nat(i),Nat.div(Nat.add(U32.to_nat(len),7n),8n)):
  Frame.logical_slot(len,K.width(i),U32.to_nat(i),0n,h,P.add_zero(K.width(i)))

def terminal(~A: Data,~f: A -> F32 -> A,-buf: Array<F.Cell>,+i: U32,+acc: A,snap: Arr.Snapshot(F.Cell,buf)) ->
  {F.fold.go(~A,~f,0n,0,Array.get(F.Cell,buf,i),i,acc) == (buf,acc) : Array<F.Cell> & A}:
  match snap:
    case Tuple{+t,Tuple{e,_}}:
      %e : {F.fold.go(~A,~f,0n,0,Array.get(F.Cell,_,i),i,acc) == (_,acc) : Array<F.Cell> & A}
      %Arr.tree_get(F.Cell,t,i) : {F.fold.go(~A,~f,0n,0,_,i,acc) == (Arr.reify(F.Cell,t),acc) : Array<F.Cell> & A}
      {==}

def tail(~A: Data,~f: A -> F32 -> A,r: Nat,+len: U32,+d: Nat,+xs: List<&2,F.Cell>,+i: U32,+k: U32,+acc: A,
  ek: {U32.to_nat(k) == r : Nat},hd: P.lt(d,32n),cover: Frame.covers(len,d),+room: P.le(Nat.add(K.width(i),r),U32.to_nat(len)),lim: P.lt(r,8n)) ->
  {F.fold.go(~A,~f,0n,k,Array.get(F.Cell,B.heap(d,xs),i),i,acc) ==
    (B.heap(d,xs),V.scan(~A,~f,ListView.Packed{xs},r,K.width(i),acc)) : Array<F.Cell> & A}:
  match r:
    case 0n:
      %Equal.sym(U32,k,0,L.u32_to_nat_inj(k,0,ek)) :
        {F.fold.go(~A,~f,0n,_,Array.get(F.Cell,B.heap(d,xs),i),i,acc) == (B.heap(d,xs),acc) : Array<F.Cell> & A}
      terminal(~A,~f,B.heap(d,xs),i,acc,Arr.snapshot(F.Cell,B.heap(d,xs)))
    case 1n++p:
      +base = K.width(i)
      +hi = Trace.strict_sum_left_bound(base,p,U32.to_nat(len),room)
      +q = U32.to_nat(i)
      +slot = active_slot(len,i,hi)
      +below = Trace.proof_lt_le(q,Nat.div(Nat.add(U32.to_nat(len),7n),8n),Nat.pow(2n,d),slot,cover)
      %P.get_r(F.Cell,F.zero(),d,xs,i,hd,below) :
        {F.fold.go(~A,~f,0n,k,_,i,acc) == (B.heap(d,xs),V.scan(~A,~f,ListView.Packed{xs},1n+p,base,acc)) : Array<F.Cell> & A}
      %Equal.sym(Nat,U32.to_nat(k),1n+p,ek) :
        {(B.heap(d,xs),F.fold.lanes(~A,~f,_,P.nth(F.Cell,F.zero(),xs,q),0,acc)) ==
          (B.heap(d,xs),V.scan(~A,~f,ListView.Packed{xs},1n+p,base,acc)) : Array<F.Cell> & A}
      Equal.cong(A,Array<F.Cell> & A,x => (B.heap(d,xs),x),F.fold.lanes(~A,~f,1n+p,P.nth(F.Cell,F.zero(),xs,q),0,acc),
        V.scan(~A,~f,ListView.Packed{xs},1n+p,base,acc),K.lanes0(~A,~f,1n+p,len,xs,i,acc,N.le_of_lt(1n+p,8n,lim),room))

def room_step(+len: U32,+i: U32,+n: Nat,+r: Nat,h: P.le(Nat.add(K.width(i),span(1n+n,r)),U32.to_nat(len))) ->
  P.le(Nat.add(K.width(i),8n),U32.to_nat(len)):
  +b = K.width(i)
  +e = span_succ(n,r)
  +edge = Nat.add(b,8n)
  +last = Nat.add(edge,span(n,r))
  N.le_trans(edge,last,U32.to_nat(len),N.le_add_right(edge,span(n,r)),
    (%Equal.sym(Nat,last,Nat.add(b,Nat.add(8n,span(n,r))),N.add_assoc(b,8n,span(n,r))) : P.le(_,U32.to_nat(len));
     %e : P.le(Nat.add(b,_),U32.to_nat(len)); h))

def rec_room(+len: U32,+i: U32,+n: Nat,+r: Nat,e: {K.width(U32.add(i,1)) == Nat.add(K.width(i),8n) : Nat},
  h: P.le(Nat.add(K.width(i),span(1n+n,r)),U32.to_nat(len))) ->
  P.le(Nat.add(K.width(U32.add(i,1)),span(n,r)),U32.to_nat(len)):
  +b = K.width(i)
  +j = U32.add(i,1)
  %Equal.sym(Nat,K.width(j),Nat.add(b,8n),e) : P.le(Nat.add(_,span(n,r)),U32.to_nat(len))
  %Equal.sym(Nat,Nat.add(Nat.add(b,8n),span(n,r)),Nat.add(b,Nat.add(8n,span(n,r))),N.add_assoc(b,8n,span(n,r))) : P.le(_,U32.to_nat(len))
  %span_succ(n,r) : P.le(Nat.add(b,_),U32.to_nat(len))
  h

def go(~A: Data,~f: A -> F32 -> A,n: Nat,+r: Nat,+len: U32,+d: Nat,+xs: List<&2,F.Cell>,+i: U32,+k: U32,+acc: A,
  +cap: Nat,+ec: {cap == L.pow2(30n) : Nat},+ek: {U32.to_nat(k) == r : Nat},+hd: P.lt(d,32n),+cover: Frame.covers(len,d),
  +limit: P.le(Nat.div(Nat.add(U32.to_nat(len),7n),8n),cap),+room: P.le(Nat.add(K.width(i),span(n,r)),U32.to_nat(len)),+lim: P.lt(r,8n)) ->
  {F.fold.go(~A,~f,n,k,Array.get(F.Cell,B.heap(d,xs),i),i,acc) ==
    (B.heap(d,xs),V.scan(~A,~f,ListView.Packed{xs},span(n,r),K.width(i),acc)) : Array<F.Cell> & A}:
  match n:
    case 0n: tail(~A,~f,r,len,d,xs,i,k,acc,ek,hd,cover,room,lim)
    case 1n++p:
      +src : ListView.Source = ListView.Packed{xs}
      +b = K.width(i)
      +j = U32.add(i,1)
      +q = U32.to_nat(i)
      +chunk = P.nth(F.Cell,F.zero(),xs,q)
      +short = room_step(len,i,p,r,room)
      +hi = Trace.strict_sum_left_bound(b,7n,U32.to_nat(len),short)
      +slot = active_slot(len,i,hi)
      +ceil = Nat.div(Nat.add(U32.to_nat(len),7n),8n)
      +bound = Trace.proof_lt_le(q,ceil,Nat.pow(2n,d),slot,cover)
      +e = start_step(i,cap,ec,Trace.proof_lt_le(q,ceil,cap,slot,limit))
      +scanned = V.scan(~A,~f,src,8n,b,acc)
      +part = F.fold.cell(~A,~f,acc,chunk)
      +tail_n = span(p,r)
      +en = Equal.trans(A,part,F.fold.lanes(~A,~f,8n,chunk,0,acc),scanned,K.eight_lanes(~A,~f,chunk,acc),K.lanes0(~A,~f,8n,len,xs,i,acc,{==},short))
      %P.get_r(F.Cell,F.zero(),d,xs,i,hd,bound) : {F.fold.go(~A,~f,1n+p,k,_,i,acc) == (B.heap(d,xs),V.scan(~A,~f,src,span(1n+p,r),b,acc)) : Array<F.Cell> & A}
      %Equal.sym(A,part,scanned,en) : {F.fold.go(~A,~f,p,k,Array.get(F.Cell,B.heap(d,xs),j),j,_) == (B.heap(d,xs),V.scan(~A,~f,src,span(1n+p,r),b,acc)) : Array<F.Cell> & A}
      %Equal.sym(Nat,span(1n+p,r),Nat.add(8n,tail_n),span_succ(p,r)) :
        {F.fold.go(~A,~f,p,k,Array.get(F.Cell,B.heap(d,xs),j),j,scanned) == (B.heap(d,xs),V.scan(~A,~f,src,_,b,acc)) : Array<F.Cell> & A}
      %Equal.sym(A,V.scan(~A,~f,src,Nat.add(8n,tail_n),b,acc),V.scan(~A,~f,src,tail_n,Nat.add(b,8n),scanned),V.scan_join(~A,~f,src,8n,tail_n,b,acc)) :
        {F.fold.go(~A,~f,p,k,Array.get(F.Cell,B.heap(d,xs),j),j,scanned) == (B.heap(d,xs),_) : Array<F.Cell> & A}
      %e : {F.fold.go(~A,~f,p,k,Array.get(F.Cell,B.heap(d,xs),j),j,scanned) == (B.heap(d,xs),V.scan(~A,~f,src,tail_n,_,scanned)) : Array<F.Cell> & A}
      go(~A,~f,p,r,len,d,xs,j,k,scanned,cap,ec,ek,hd,cover,limit,rec_room(len,i,p,r,e,room),lim)
