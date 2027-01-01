import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./allocation-proof.bend as Alloc
import ./codec-model.bend as C
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def read(+xs: List<&2,A.Cell>,+i: Nat) -> A.Cell: P.nth(A.Cell,A.zero(),xs,i)

def step(~f: F32 -> F32,+xs: List<&2,A.Cell>,+j: Nat) -> List<&2,A.Cell>:
  P.upd(A.Cell,A.zero(),xs,j,A.map.cell(~f,read(xs,j)))

def run(~f: F32 -> F32,n: Nat,+xs: List<&2,A.Cell>,+i: U32) -> List<&2,A.Cell>:
  match n:
    case 0n: xs
    case 1n+p: run(~f,p,step(~f,xs,U32.to_nat(i)),(i + 1 : U32))

def keeps_size(~f: F32 -> F32,+xs: List<&2,A.Cell>,+i: Nat,+cap: Nat,h: P.le(cap,B.size(xs))) -> P.le(cap,B.size(step(~f,xs,i))):
  +e = P.len_upd(A.Cell,A.zero(),xs,i,A.map.cell(~f,read(xs,i)))
  %Equal.sym(Nat,B.size(step(~f,xs,i)),B.size(xs),e) : P.le(cap,_)
  h

def run_keeps_size(~f: F32 -> F32,n: Nat,+xs: List<&2,A.Cell>,+i: U32,+cap: Nat,h: P.le(cap,B.size(xs))) ->
  P.le(cap,B.size(run(~f,n,xs,i))):
  match n:
    case 0n: h
    case 1n+p: run_keeps_size(~f,p,step(~f,xs,U32.to_nat(i)),(i + 1 : U32),cap,keeps_size(~f,xs,U32.to_nat(i),cap,h))

def exact_step(~f: F32 -> F32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+hd: P.lt(d,32n),
  +hi: P.lt(U32.to_nat(i),Nat.pow(2n,d)),hc: P.le(Nat.pow(2n,d),B.size(xs))) ->
  {B.heap(d,step(~f,xs,U32.to_nat(i))) == A.map.step(~f,i,Array.get(A.Cell,B.heap(d,xs),i)) : Array<A.Cell>}:
  %P.get_r(A.Cell,A.zero(),d,xs,i,hd,hi) : {B.heap(d,step(~f,xs,U32.to_nat(i))) == A.map.step(~f,i,_) : Array<A.Cell>}
  P.set_r(A.Cell,A.zero(),d,xs,i,A.map.cell(~f,read(xs,U32.to_nat(i))),hd,hi,hc)

def normal_step(+i: U32,+p: Nat,h: P.le(Nat.add(U32.to_nat(i),1n+p),L.pow2(30n))) ->
  {Nat.add(U32.to_nat((i + 1 : U32)),p) == Nat.add(U32.to_nat(i),1n+p) : Nat}:
  Trace.sum_step(i,p,Trace.strict_sum_left_bound(U32.to_nat(i),p,L.pow2(30n),h))

def bridge(~f: F32 -> F32,n: Nat,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,
  +hd: P.lt(d,32n),+hc: P.le(Nat.pow(2n,d),B.size(xs)),+h: P.le(Nat.add(U32.to_nat(i),n),Nat.pow(2n,d)),
  +fit: P.le(Nat.add(U32.to_nat(i),n),L.pow2(30n))) ->
  {A.map.go(~f,n,B.heap(d,xs),i) == B.heap(d,run(~f,n,xs,i)) : Array<A.Cell>}:
  match n:
    case 0n: {==}
    case 1n++p:
      +x = U32.to_nat(i)
      +y = (i + 1 : U32)
      +top = Nat.pow(2n,d)
      +after = step(~f,xs,x)
      +end = Nat.add(x,1n+p)
      +next = Nat.add(U32.to_nat(y),p)
      +e = normal_step(i,p,fit)
      %exact_step(~f,d,xs,i,hd,Trace.strict_sum_left_bound(x,p,top,h),hc) : {A.map.go(~f,p,_,y) == B.heap(d,run(~f,p,after,y)) : Array<A.Cell>}
      bridge(~f,p,d,after,y,hd,keeps_size(~f,xs,x,top,hc),Trace.move_le(next,end,top,e,h),Trace.move_le(next,end,L.pow2(30n),e,fit))

def before(~f: F32 -> F32,n: Nat,+xs: List<&2,A.Cell>,+i: U32,+j: Nat,
  +hj: P.lt(j,U32.to_nat(i)),+fit: P.le(Nat.add(U32.to_nat(i),n),L.pow2(30n))) ->
  {read(run(~f,n,xs,i),j) == read(xs,j) : A.Cell}:
  match n:
    case 0n: {==}
    case 1n++p:
      +x = U32.to_nat(i)
      +y = (i + 1 : U32)
      +after = step(~f,xs,x)
      +e = normal_step(i,p,fit)
      +hx = Trace.strict_sum_left_bound(x,p,L.pow2(30n),fit)
      +higher : P.lt(j,U32.to_nat(y)) =
        (%Equal.sym(Nat,U32.to_nat(y),1n+x,Alloc.increment_nat(i,hx)) : P.lt(j,_)
         N.lt_trans(j,x,1n+x,hj,N.lt_succ_self(x)))
      +orig = C.nth_upd_ne(A.Cell,A.zero(),xs,j,x,A.map.cell(~f,read(xs,x)),Trace.ne_of_lt(j,x,hj))
      Equal.trans(A.Cell,read(run(~f,p,after,y),j),read(after,j),read(xs,j),
        before(~f,p,after,y,j,higher,Trace.move_le(Nat.add(U32.to_nat(y),p),Nat.add(x,1n+p),L.pow2(30n),e,fit)),Equal.sym(A.Cell,read(xs,j),read(after,j),orig))

def point(~f: F32 -> F32,n: Nat,+xs: List<&2,A.Cell>,+i: U32,offset: Nat,+h: P.lt(offset,n),
  +size: P.le(Nat.add(U32.to_nat(i),n),B.size(xs)),+fit: P.le(Nat.add(U32.to_nat(i),n),L.pow2(30n))) ->
  {read(run(~f,n,xs,i),Nat.add(U32.to_nat(i),offset)) == A.map.cell(~f,read(xs,Nat.add(U32.to_nat(i),offset))) : A.Cell}:
  match n:
    case 0n: Empty.absurd({read(xs,Nat.add(U32.to_nat(i),offset)) == A.map.cell(~f,read(xs,Nat.add(U32.to_nat(i),offset))) : A.Cell},P.lt_zero(offset,h))
    case 1n++p:
      match offset:
        case 0n:
          +x = U32.to_nat(i)
          +y = (i + 1 : U32)
          +after = step(~f,xs,x)
          +e = normal_step(i,p,fit)
          +hi = Trace.strict_sum_left_bound(x,p,L.pow2(30n),fit)
          +higher : P.lt(x,U32.to_nat(y)) = (%Equal.sym(Nat,U32.to_nat(y),1n+x,Alloc.increment_nat(i,hi)) : P.lt(x,_); N.lt_succ_self(x))
          %P.add_zero(x) : {read(run(~f,p,after,y),_) == A.map.cell(~f,read(xs,_)) : A.Cell}
          Equal.trans(A.Cell,read(run(~f,p,after,y),x),read(after,x),A.map.cell(~f,read(xs,x)),
            before(~f,p,after,y,x,higher,Trace.move_le(Nat.add(U32.to_nat(y),p),Nat.add(x,1n+p),L.pow2(30n),e,fit)),
            Equal.sym(A.Cell,A.map.cell(~f,read(xs,x)),read(after,x),P.nth_upd_same(A.Cell,A.zero(),xs,x,A.map.cell(~f,read(xs,x)),Trace.strict_sum_left_bound(x,p,B.size(xs),size))))
        case 1n++q:
          +x = U32.to_nat(i)
          +y = (i + 1 : U32)
          +a = Nat.add(x,1n+q)
          +b = Nat.add(U32.to_nat(y),q)
          +after = step(~f,xs,x)
          +top = B.size(xs)
          +en = normal_step(i,p,fit)
          +eq = Trace.sum_step(i,q,Trace.strict_sum_left_bound(x,p,L.pow2(30n),fit))
          +preserve = P.len_upd(A.Cell,A.zero(),xs,x,A.map.cell(~f,read(xs,x)))
          +bound : P.le(Nat.add(U32.to_nat(y),p),B.size(after)) =
            (%Equal.sym(Nat,B.size(after),top,preserve) : P.le(Nat.add(U32.to_nat(y),p),_)
             Trace.move_le(Nat.add(U32.to_nat(y),p),Nat.add(x,1n+p),top,en,size))
          +ih = point(~f,p,after,y,q,h,bound,Trace.move_le(Nat.add(U32.to_nat(y),p),Nat.add(x,1n+p),L.pow2(30n),en,fit))
          +prior = C.nth_upd_ne(A.Cell,A.zero(),xs,a,x,A.map.cell(~f,read(xs,x)),
            (%B.eq_comm(x,a) : {_ == False{} : Bool}; Trace.ne_of_lt(x,a,N.lt_add_of_pos_right(x,q))))
          %eq : {read(run(~f,p,after,y),_) == A.map.cell(~f,read(xs,_)) : A.Cell}
          Equal.trans(A.Cell,read(run(~f,p,after,y),b),A.map.cell(~f,read(after,b)),A.map.cell(~f,read(xs,b)),ih,
            Equal.cong(A.Cell,A.Cell,z => A.map.cell(~f,z),read(after,b),read(xs,b),
              (%Equal.sym(Nat,b,a,eq) : {read(after,_) == read(xs,_) : A.Cell}; Equal.sym(A.Cell,read(xs,a),read(after,a),prior))))
