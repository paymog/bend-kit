import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as V
import ./frame-next-proof.bend as Step
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def same(+x: U32,+y: U32,e: {x == y : U32}) -> {U32.is_eq(x,y) == True{} : Bool}:
  %Equal.sym(U32,x,y,e) : {U32.is_eq(_,y) == True{} : Bool}
  %Equal.sym(Bool,U32.is_eq(y,y),Nat.is_eq(U32.to_nat(y),U32.to_nat(y)),L.u32_is_eq_nat(y,y)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(y))

def front(+len: U32,+t: T.Tree<U32>,+end: U32,-r: C.Cur & C.Front,-m: C.Front,read: D.Read<C.Front,len,t,end,True{},r,m,SNil{}>) ->
  {C.fe.fin(r) == Some{m} : Maybe<&1,C.Front>}:
  D.Read{+i,e,span} = read
  %Equal.sym(C.Cur & C.Front,r,(K.cur(len,t,i,end,True{}),m),e) : {C.fe.fin(_) == Some{m} : Maybe<&1,C.Front>}
  %Equal.sym(Bool,U32.is_eq(i,end),True{},same(i,end,V.end_pos(len,t,i,end,span))) : {Bool.pick(Maybe<&1,C.Front>,_,Some{m},None{}) == Some{m} : Maybe<&1,C.Front>}
  {==}

def back(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,-r: C.Cur & C.Back,-m: C.Back,read: D.Read<C.Back,len,t,end,True{},r,m,SNil{}>) ->
  {C.next.body(i,r) == (Step.reader(len,t,end),C.Got{m}) : C.Reader & C.Next}:
  D.Read{+j,e,span} = read
  %Equal.sym(C.Cur & C.Back,r,(K.cur(len,t,j,end,True{}),m),e) : {C.next.body(i,_) == (Step.reader(len,t,end),C.Got{m}) : C.Reader & C.Next}
  %Equal.sym(Bool,U32.is_eq(j,end),True{},same(j,end,V.end_pos(len,t,j,end,span))) : {C.next.done(_,i,end,K.bytes(len,t),m) == (Step.reader(len,t,end),C.Got{m}) : C.Reader & C.Next}
  {==}
