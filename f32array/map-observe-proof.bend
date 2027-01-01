import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./trace-layout.bend as Trace
import ./map-cells-proof.bend as M
import ./map-lane-proof.bend as Lane
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L

def lane_from_cell(~f: F32 -> F32,+xs: List<&2,A.Cell>,+ys: List<&2,A.Cell>,+i: U32,
  at: {M.read(ys,U32.to_nat(B.slot(i))) == A.map.cell(~f,M.read(xs,U32.to_nat(B.slot(i)))) : A.Cell}) ->
  {C.peek(ys,i) == f(C.peek(xs,i)) : F32}:
  +q = U32.to_nat(B.slot(i))
  +old = M.read(xs,q)
  +mapped = A.map.cell(~f,old)
  Equal.trans(F32,C.peek(ys,i),A.lane(mapped,B.offset(i)),f(C.peek(xs,i)),
    Equal.cong(A.Cell,F32,x => A.lane(x,B.offset(i)),M.read(ys,q),mapped,at),Lane.lane(~f,old,i))

def point_zero(~f: F32 -> F32,+m: Nat,+xs: List<&2,A.Cell>,+q: Nat,+cap: Nat,
  ec: {cap == L.pow2(30n) : Nat},h: P.lt(q,m),room: P.le(m,B.size(xs)),fit: P.le(m,cap)) ->
  {M.read(M.run(~f,m,xs,0),q) == A.map.cell(~f,M.read(xs,q)) : A.Cell}:
  +n = Nat.add(U32.to_nat(0),m)
  bound : P.le(n,L.pow2(30n)) = (%ec : P.le(n,_); Trace.move_le(n,m,cap,{==},fit))
  M.point(~f,m,xs,0,q,h,Trace.move_le(n,m,B.size(xs),{==},room),bound)

def observe_cells(~f: F32 -> F32,+m: Nat,+xs: List<&2,A.Cell>,+i: U32,+cap: Nat,
  ec: {cap == L.pow2(30n) : Nat},h: P.lt(U32.to_nat(B.slot(i)),m),room: P.le(m,B.size(xs)),fit: P.le(m,cap)) ->
  {C.peek(M.run(~f,m,xs,0),i) == f(C.peek(xs,i)) : F32}:
  lane_from_cell(~f,xs,M.run(~f,m,xs,0),i,point_zero(~f,m,xs,U32.to_nat(B.slot(i)),cap,ec,h,room,fit))
