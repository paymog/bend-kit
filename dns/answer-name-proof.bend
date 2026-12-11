import Base
import ./pure.bend as D
import ./query-pack-proof.bend as Wire
import ./name-shape-proof.bend as S
import ./packet-view-proof.bend as V
import ./packet-cursor-proof.bend as C
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def end.pos(xs: List<&2,String>, +i: U32) -> U32:
  match xs:
    case Nil{}: U32.add(i,1)
    case Con{l,t}: end.pos(t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))))

def start.bytes(+xs: List<&2,String>, tail: String) -> String:
  Wire.fields(xs,SCon{Chr{0},tail})

def step.raw(+n: U32,+t: Tree.Tree<U32>,+i: U32) -> Bytes.Cursor & D.Step:
  D.name.step(Bytes.Cursor.u8(C.at(n,t,i)))

def step.bits(+w: Nat, +h: N.le(w,63n)) -> {U32.is_le(192,U32.from_nat(w)) == False{} : Bool} & {U32.is_lt(U32.from_nat(w),64) == True{} : Bool}:
  +a = U32.from_nat(w)
  +eq = S.width.nat(w,h)
  +s = N.lt_of_le_of_lt(w,63n,192n,h,{==})
  ((%Equal.sym(Bool,U32.is_le(192,a),Nat.is_le(192n,U32.to_nat(a)),L.u32_is_le_nat(192,a)) : {_ == False{} : Bool}
    %Equal.sym(Nat,U32.to_nat(a),w,eq) : {Nat.is_le(192n,_) == False{} : Bool}
    N.not_le_of_lt(w,192n,s)),
   (%Equal.sym(Bool,U32.is_lt(a,64),Nat.is_lt(U32.to_nat(a),64n),L.u32_is_lt_nat(a,64)) : {_ == True{} : Bool}
    %Equal.sym(Nat,U32.to_nat(a),w,eq) : N.lt(_,64n)
    N.lt_of_le_of_lt(w,63n,64n,h,{==})))

def label.step(+n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32, zero: {U32.is_eq(w,0) == False{} : Bool},
  bits: {U32.is_le(192,w) == False{} : Bool} & {U32.is_lt(w,64) == True{} : Bool},
  read: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{w}) : Bytes.Cursor & Maybe<&2,U32>},
  skip: {Bytes.Cursor.skip(C.at(n,t,U32.add(i,1)),w) == (C.at(n,t,U32.add(U32.add(i,1),w)),True{}) : Bytes.Cursor & Bool}) ->
  {step.raw(n,t,i) == (C.at(n,t,U32.add(U32.add(i,1),w)),D.Go{}) : Bytes.Cursor & D.Step}:
  (ptr,bound) = bits
  +j = U32.add(i,1)
  -c = C.at(n,t,j)
  -out = C.at(n,t,U32.add(j,w))
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u8(C.at(n,t,i)),(c,Some{w}),read) : {D.name.step(_) == (out,D.Go{}) : Bytes.Cursor & D.Step}
  %Equal.sym(Bool,U32.is_eq(w,0),False{},zero) : {D.name.step.zero(w,c,_) == (out,D.Go{}) : Bytes.Cursor & D.Step}
  %Equal.sym(Bool,U32.is_le(192,w),False{},ptr) : {D.name.pointer(_,w,c) == (out,D.Go{}) : Bytes.Cursor & D.Step}
  %Equal.sym(Bool,U32.is_lt(w,64),True{},bound) : {D.name.label(_,c,w) == (out,D.Go{}) : Bytes.Cursor & D.Step}
  %Equal.sym(Bytes.Cursor & Bool,Bytes.Cursor.skip(c,w),(out,True{}),skip) : {D.name.advance(False{},_) == (out,D.Go{}) : Bytes.Cursor & D.Step}
  {==}

def Walked(+fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+xs: List<&2,String>,+tail: String) -> Type:
  {D.name.walk(fuel,step.raw(n,t,i)) == (C.at(n,t,end.pos(xs,i)),True{}) : Bytes.Cursor & Bool} & V.View(n,t,end.pos(xs,i),tail)

def walk.stop(+fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+tail: String,
  got: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{0}) : Bytes.Cursor & Maybe<&2,U32>} & V.View(n,t,U32.add(i,1),tail)) ->
  Walked(1n+fuel,n,t,i,Nil{},tail):
  (read,end) = got
  -next = C.at(n,t,U32.add(i,1))
  ((%Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u8(C.at(n,t,i)),(next,Some{0}),read) :
    {D.name.walk(1n+fuel,D.name.step(_)) == (next,True{}) : Bytes.Cursor & Bool}; {==}),end)

def walk.more(+fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+l: String,+xs: List<&2,String>,+tail: String,
  e: {step.raw(n,t,i) == (C.at(n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l)))),D.Go{}) : Bytes.Cursor & D.Step},
  next: Walked(fuel,n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),xs,tail)) -> Walked(1n+fuel,n,t,i,Con{l,xs},tail):
  (step,view) = next
  +j = U32.add(U32.add(i,1),U32.from_nat(String.length(l)))
  ((%Equal.sym(Bytes.Cursor & D.Step,step.raw(n,t,i),(C.at(n,t,j),D.Go{}),e) : {D.name.walk(1n+fuel,_) == (C.at(n,t,end.pos(xs,j)),True{}) : Bytes.Cursor & Bool}; step),view)

def walk.skip(+fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+l: String,+xs: List<&2,String>,+tail: String,
  read: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{U32.from_nat(String.length(l))}) : Bytes.Cursor & Maybe<&2,U32>},
  +h: S.Label(l),
  got: {Bytes.Cursor.skip(C.at(n,t,U32.add(i,1)),U32.from_nat(String.length(l))) == (C.at(n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l)))),True{}) : Bytes.Cursor & Bool}
    & V.View(n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),start.bytes(xs,tail)),
  next: V.View(n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),start.bytes(xs,tail)) -> Walked(fuel,n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),xs,tail)) -> Walked(1n+fuel,n,t,i,Con{l,xs},tail):
  (pos,+bound,ascii) = h
  (eq,view) = got
  +w = String.length(l)
  +v = U32.from_nat(w)
  walk.more(fuel,n,t,i,l,xs,tail,label.step(n,t,i,v,S.label.zero(w,bound,pos),step.bits(w,bound),read,eq),next(view))

def walk.byte(+fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+l: String,+xs: List<&2,String>,+tail: String,
  +h: S.Label(l), got: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{U32.from_nat(String.length(l))}) : Bytes.Cursor & Maybe<&2,U32>}
    & V.View(n,t,U32.add(i,1),l ++ start.bytes(xs,tail)),
  next: V.View(n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),start.bytes(xs,tail)) -> Walked(fuel,n,t,U32.add(U32.add(i,1),U32.from_nat(String.length(l))),xs,tail)) -> Walked(1n+fuel,n,t,i,Con{l,xs},tail):
  (pos,+bound,ascii) = h
  (read,view) = got
  +w = String.length(l)
  walk.skip(fuel,n,t,i,l,xs,tail,read,(pos,bound,ascii),V.skip.step(n,t,U32.add(i,1),U32.from_nat(w),l,start.bytes(xs,tail),S.width.nat(w,bound),view),next)

def walk(fuel: Nat,+n: U32,+t: Tree.Tree<U32>,+i: U32,+xs: List<&2,String>,+tail: String,
  h: S.Labels(xs), fit: N.lt(S.twice(xs),Nat.double(fuel)), view: V.View(n,t,i,start.bytes(xs,tail))) -> Walked(fuel,n,t,i,xs,tail):
  match fuel xs:
    case 0n xx: Empty.absurd(Walked(0n,n,t,i,xx,tail),N.lt_zero(S.twice(xx))(fit))
    case 1n+ +f Nil{}: walk.stop(f,n,t,i,tail,V.u8.step(n,t,i,0,tail,view))
    case 1n+ +f Con{+l,+rest}:
      (one,ltail) = h
      +w = U32.from_nat(String.length(l))
      walk.byte(f,n,t,i,l,rest,tail,one,V.u8.step(n,t,i,w,l ++ start.bytes(rest,tail),view),
        v => walk(f,n,t,U32.add(U32.add(i,1),w),rest,tail,ltail,fit,v))
