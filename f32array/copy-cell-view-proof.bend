import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./copy-cells-proof.bend as Cells
import ./copy-align-proof.bend as Align
import ./layout-proof.bend as G
import ./trace-layout.bend as Trace
import ./allocation-proof.bend as Alloc
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def total(+base: Nat,+q: Nat,+r: Nat) ->
  {Nat.add(Nat.mul(8n,base),Nat.add(Nat.mul(8n,q),r)) == Nat.add(Nat.mul(8n,Nat.add(base,q)),r) : Nat}:
  %Equal.sym(Nat,Nat.mul(8n,Nat.add(base,q)),Nat.add(Nat.mul(8n,base),Nat.mul(8n,q)),N.mul_add(8n,base,q)) :
    {Nat.add(Nat.mul(8n,base),Nat.add(Nat.mul(8n,q),r)) == Nat.add(_,r) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(Nat.mul(8n,base),Nat.mul(8n,q)),r),Nat.add(Nat.mul(8n,base),Nat.add(Nat.mul(8n,q),r)),N.add_assoc(Nat.mul(8n,base),Nat.mul(8n,q),r))

def coordinate(+t: U32,+j: U32,+base: Nat,e: {U32.to_nat(t) == Nat.add(Nat.mul(8n,base),U32.to_nat(j)) : Nat}) ->
  {U32.to_nat(B.slot(t)) == Nat.add(base,U32.to_nat(B.slot(j))) : Nat} & {B.offset(t) == B.offset(j) : U32}:
  +q = U32.to_nat(B.slot(j))
  +r = U32.to_nat(B.offset(j))
  +a = Nat.add(base,q)
  +w = Nat.mul(8n,a)
  +x = U32.to_nat(t)
  +old = Nat.add(Nat.mul(8n,base),U32.to_nat(j))
  +new = Nat.add(w,r)
  +mid = Nat.add(Nat.mul(8n,base),Nat.add(Nat.mul(8n,q),r))
  +ex = Equal.trans(Nat,x,old,new,e,Equal.trans(Nat,old,mid,new,
    Equal.cong(Nat,Nat,v => Nat.add(Nat.mul(8n,base),v),U32.to_nat(j),Nat.add(Nat.mul(8n,q),r),G.split3(j)),total(base,q,r)))
  +eq = Equal.trans(Nat,U32.to_nat(B.slot(t)),Nat.div(x,8n),a,G.shr3_nat(t),G.quotient(x,a,r,7n,ex,G.bound3(j)))
  +offsets = Equal.trans(Nat,Nat.add(w,U32.to_nat(B.offset(t))),x,new,
    Equal.sym(Nat,x,Nat.add(w,U32.to_nat(B.offset(t))),
      (%eq : {x == Nat.add(Nat.mul(8n,_),U32.to_nat(B.offset(t))) : Nat}; G.split3(t))),ex)
  (eq,L.u32_to_nat_inj(B.offset(t),B.offset(j),N.add_left_cancel(w,U32.to_nat(B.offset(t)),r,offsets)))

def quotient_lt(+j: U32,+m: Nat,h: P.lt(U32.to_nat(j),m)) -> P.lt(U32.to_nat(B.slot(j)),Align.ceil(m)):
  +q = U32.to_nat(B.slot(j))
  +r = U32.to_nat(B.offset(j))
  +w = Nat.mul(8n,q)
  %Equal.sym(Bool,Nat.is_lt(q,Align.ceil(m)),Nat.is_lt(Nat.mul(q,8n),m),Alloc.ceil_cmp(q,m)) : {_ == True{} : Bool}
  %N.mul_comm(8n,q) : P.lt(_,m)
  N.lt_of_le_of_lt(w,U32.to_nat(j),m,
    (%Equal.sym(Nat,U32.to_nat(j),Nat.add(w,r),G.split3(j)) : P.le(w,_); N.le_add_right(w,r)),h)

def prefix(+n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+j: U32,
  h: P.lt(U32.to_nat(j),Nat.mul(8n,d))) -> {C.peek(Cells.move_cells(n,src,dst,s,d),j) == C.peek(dst,j) : F32}:
  +q = U32.to_nat(B.slot(j))
  +r = U32.to_nat(B.offset(j))
  +w = Nat.mul(8n,q)
  +limit = Nat.mul(8n,d)
  +a = Cells.move_cells(n,src,dst,s,d)
  +ht = N.lt_of_mul_lt_mul_left(8n,q,d,
    N.lt_of_le_of_lt(w,U32.to_nat(j),limit,(%Equal.sym(Nat,U32.to_nat(j),Nat.add(w,r),G.split3(j)) : P.le(w,_); N.le_add_right(w,r)),h))
  Equal.cong(A.Cell,F32,c => A.lane(c,B.offset(j)),Cells.read(a,q),Cells.read(dst,q),Cells.before(n,src,dst,s,d,q,ht))

def point_at(+m: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+off: U32,+a: U32,+b: U32,
  h: P.lt(U32.to_nat(off),m),cap: P.le(Nat.add(d,Align.ceil(m)),B.size(dst)),
  from: {U32.to_nat(B.slot(a)) == Nat.add(s,U32.to_nat(B.slot(off))) : Nat} & {B.offset(a) == B.offset(off) : U32},
  to: {U32.to_nat(B.slot(b)) == Nat.add(d,U32.to_nat(B.slot(off))) : Nat} & {B.offset(b) == B.offset(off) : U32}) ->
  {C.peek(Cells.move_cells(Align.ceil(m),src,dst,s,d),b) == C.peek(src,a) : F32}:
  match from to:
    case Tuple{es,ks} Tuple{ed,kd}:
      +j = U32.to_nat(B.slot(off))
      +lane = B.offset(off)
      +out = Cells.move_cells(Align.ceil(m),src,dst,s,d)
      %Equal.sym(Nat,U32.to_nat(B.slot(b)),Nat.add(d,j),ed) : {A.lane(Cells.read(out,_),B.offset(b)) == C.peek(src,a) : F32}
      %Equal.sym(Nat,U32.to_nat(B.slot(a)),Nat.add(s,j),es) : {A.lane(Cells.read(out,Nat.add(d,j)),B.offset(b)) == A.lane(Cells.read(src,_),B.offset(a)) : F32}
      %Equal.sym(U32,B.offset(b),lane,kd) : {A.lane(Cells.read(out,Nat.add(d,j)),_) == A.lane(Cells.read(src,Nat.add(s,j)),B.offset(a)) : F32}
      %Equal.sym(U32,B.offset(a),lane,ks) : {A.lane(Cells.read(out,Nat.add(d,j)),lane) == A.lane(Cells.read(src,Nat.add(s,j)),_) : F32}
      Equal.cong(A.Cell,F32,c => A.lane(c,lane),Cells.read(out,Nat.add(d,j)),Cells.read(src,Nat.add(s,j)),
        Cells.point(Align.ceil(m),src,dst,s,d,j,quotient_lt(off,m,h),cap))

def point(+m: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+off: U32,+a: U32,+b: U32,
  ha: {U32.to_nat(a) == Nat.add(Nat.mul(8n,s),U32.to_nat(off)) : Nat},hb: {U32.to_nat(b) == Nat.add(Nat.mul(8n,d),U32.to_nat(off)) : Nat},
  h: P.lt(U32.to_nat(off),m),cap: P.le(Nat.add(d,Align.ceil(m)),B.size(dst))) ->
  {C.peek(Cells.move_cells(Align.ceil(m),src,dst,s,d),b) == C.peek(src,a) : F32}:
  point_at(m,src,dst,s,d,off,a,b,h,cap,coordinate(a,off,s,ha),coordinate(b,off,d,hb))
