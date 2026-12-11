import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./codec-bridge.bend as Bridge
import ./frame-proof.bend as Frame
import ./list-build-proof.bend as Build
import ./list-view-proof.bend as View
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ../lemmas/array.bend as Arr

def window(n: Nat,+src: List<&2,A.Cell>,+s: Nat) -> List<&2,F32>:
  match n:
    case 0n: Nil{}
    case 1n++p: C.peek(src,U32.from_nat(s)) <> window(p,src,1n+s)

def length(n: Nat,+src: List<&2,A.Cell>,+s: Nat) -> {View.length(window(n,src,s)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: Equal.cong(Nat,Nat,i => 1n+i,View.length(window(p,src,1n+s)),p,length(p,src,1n+s))

def unused_peek(-a: Array<A.Cell>,-b: Array<A.Cell>,+s: U32,+d: U32,tree: Arr.Snapshot(A.Cell,a)) ->
  {A.copy.go(0n,A.peek(a,s),b,s,d) == (a,b) : Array<A.Cell> & Array<A.Cell>}:
  match tree:
    case Tuple{+t,Tuple{e,_}}:
      %e : {A.copy.go(0n,A.peek(_,s),b,s,d) == (_,b) : Array<A.Cell> & Array<A.Cell>}
      %Arr.tree_get(A.Cell,t,B.slot(s)) :
        {A.copy.go(0n,A.peek.of(B.offset(s),_),b,s,d) == (Arr.reify(A.Cell,t),b) : Array<A.Cell> & Array<A.Cell>}
      {==}

def copy(n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+ls: U32,+ld: U32,+ds: Nat,+dd: Nat,
  +hs: P.lt(ds,32n),+hd: P.lt(dd,32n),+cs: Frame.covers(ls,ds),+cd: Frame.covers(ld,dd),+size: P.le(Nat.pow(2n,dd),B.size(dst)),
  +sb: P.le(Nat.add(s,n),U32.to_nat(ls)),+db: P.le(Nat.add(d,n),U32.to_nat(ld))) ->
  {A.copy.go(n,A.peek(B.heap(ds,src),U32.from_nat(s)),B.heap(dd,dst),U32.from_nat(s),U32.from_nat(d)) ==
    (B.heap(ds,src),B.heap(dd,Build.writes(window(n,src,s),dst,d))) : Array<A.Cell> & Array<A.Cell>}:
  match n:
    case 0n: unused_peek(B.heap(ds,src),B.heap(dd,dst),U32.from_nat(s),U32.from_nat(d),Arr.snapshot(A.Cell,B.heap(ds,src)))
    case 1n++p:
      +a = U32.from_nat(s)
      +b = U32.from_nat(d)
      +a2 = U32.from_nat(1n+s)
      +b2 = U32.from_nat(1n+d)
      +sh = Trace.strict_sum_left_bound(s,p,U32.to_nat(ls),sb)
      +dh = Trace.strict_sum_left_bound(d,p,U32.to_nat(ld),db)
      +src_slot = Frame.slot_bound(ds,ls,a,cs,G.move_lt(U32.to_nat(a),s,U32.to_nat(ls),Build.address(s,ls,sh),sh))
      +dst_slot = Frame.slot_bound(dd,ld,b,cd,G.move_lt(U32.to_nat(b),d,U32.to_nat(ld),Build.address(d,ld,dh),dh))
      +v = C.peek(src,a)
      +out = B.update(dst,b,v)
      +tail = window(p,src,1n+s)
      %Equal.sym(Array<A.Cell> & F32,A.peek(B.heap(ds,src),a),(B.heap(ds,src),v),Bridge.peek_model(ds,src,a,hs,src_slot)) :
        {A.copy.go(1n+p,_,B.heap(dd,dst),a,b) == (B.heap(ds,src),B.heap(dd,Build.writes(tail,out,1n+d))) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(U32,U32.add(a,1),a2,L.u32_add_one(a)) :
        {A.copy.go(p,A.peek(B.heap(ds,src),_),A.poke(B.heap(dd,dst),b,v),_,U32.add(b,1)) ==
          (B.heap(ds,src),B.heap(dd,Build.writes(tail,out,1n+d))) : Array<A.Cell> & Array<A.Cell>}
      %Equal.sym(U32,U32.add(b,1),b2,L.u32_add_one(b)) :
        {A.copy.go(p,A.peek(B.heap(ds,src),a2),A.poke(B.heap(dd,dst),b,v),a2,_) ==
          (B.heap(ds,src),B.heap(dd,Build.writes(tail,out,1n+d))) : Array<A.Cell> & Array<A.Cell>}
      %B.poke(dd,dst,b,v,hd,dst_slot,size) :
        {A.copy.go(p,A.peek(B.heap(ds,src),a2),_,a2,b2) == (B.heap(ds,src),B.heap(dd,Build.writes(tail,out,1n+d))) : Array<A.Cell> & Array<A.Cell>}
      copy(p,src,out,1n+s,1n+d,ls,ld,ds,dd,hs,hd,cs,cd,B.capacity(dd,dst,b,v,size),
        Trace.move_le(Nat.add(1n+s,p),Nat.add(s,1n+p),U32.to_nat(ls),P.add_succ(s,p),sb),
        Trace.move_le(Nat.add(1n+d,p),Nat.add(d,1n+p),U32.to_nat(ld),P.add_succ(d,p),db))
