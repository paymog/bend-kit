import Base
import ./myers-cell-proof.bend as C
import ./myers-row-slots-proof.bend as R
import ../collections/vec-list-model.bend as M
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+xs: C.Words(),+slot: Nat) -> U32: M.at(U32,0,xs,slot)

def Current(-xs: C.Words(),-base: Nat,-done: Nat,-eval: Nat -> U32) -> Type:
  @+i: Nat -> N.lt(i,done) -> {value(xs,R.slot(base,i)) == eval(i) : U32}

def Previous(-xs: C.Words(),-base: Nat,-radius: Nat,-eval: Nat -> U32) -> Type:
  @+i: Nat -> N.lt(i,radius) -> {value(xs,R.other(base,i)) == eval(i) : U32}

def empty(~xs: C.Words(),~base: Nat,~eval: Nat -> U32,+i: Nat,h: N.lt(i,0n)) -> {value(xs,R.slot(base,i)) == eval(i) : U32}:
  match i:
    case 0n: Empty.absurd({value(xs,R.slot(base,0n)) == eval(0n) : U32},P.ft(h))
    case 1n+p: Empty.absurd({value(xs,R.slot(base,1n+p)) == eval(1n+p) : U32},P.ft(h))

def apart(a: Nat,b: Nat,h: N.lt(b,a)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: Equal.sym(Bool,False{},True{},h)
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: apart(p,q,h)

def select(~eval: Nat -> U32,old: Bool,+xs: C.Words(),+base: Nat,+d: Nat,+i: Nat,+x: U32,
  +e: {Nat.is_lt(i,d) == old : Bool},fit: N.lt(i,1n+d),here: {x == eval(d) : U32},prior: Current(xs,base,d,eval)) ->
  {Bool.pick(U32,Nat.is_eq(d,i),x,value(xs,R.slot(base,i))) == eval(i) : U32}:
  match old:
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(d,i),False{},apart(d,i,e)) : {Bool.pick(U32,_,x,value(xs,R.slot(base,i))) == eval(i) : U32}
      prior(i,e)
    case False{}:
      +eq = N.le_antisymm(i,d,N.le_of_lt_succ(i,d,fit),N.le_of_not_lt(i,d,e))
      %Equal.sym(Nat,i,d,eq) : {Bool.pick(U32,Nat.is_eq(d,_),x,value(xs,R.slot(base,_))) == eval(_) : U32}
      %Equal.sym(Bool,Nat.is_eq(d,d),True{},N.is_eq_refl(d)) : {Bool.pick(U32,_,x,value(xs,R.slot(base,d))) == eval(d) : U32}
      here

def append_at(~eval: Nat -> U32,old: Bool,+xs: C.Words(),+base: Nat,+d: Nat,+i: Nat,+x: U32,
  e: {Nat.is_lt(i,d) == old : Bool},fit: N.lt(i,1n+d),here: {x == eval(d) : U32},prior: Current(xs,base,d,eval)) ->
  {value(M.write(U32,0,R.slot(base,d),xs,x),R.slot(base,i)) == eval(i) : U32}:
  +j = R.slot(base,i)
  +last = value(xs,j)
  %Equal.sym(U32,value(M.write(U32,0,R.slot(base,d),xs,x),j),Bool.pick(U32,Nat.is_eq(d,i),x,last),R.sweep_write(xs,base,d,i,x)) : {_ == eval(i) : U32}
  select(~eval,old,xs,base,d,i,x,e,fit,here,prior)

def new_current(~eval: Nat -> U32,~xs: C.Words(),~base: Nat,~d: Nat,~x: U32,
  here: {x == eval(d) : U32},prior: Current(xs,base,d,eval),+i: Nat,fit: N.lt(i,1n+d)) ->
  {value(M.write(U32,0,R.slot(base,d),xs,x),R.slot(base,i)) == eval(i) : U32}:
  append_at(~eval,Nat.is_lt(i,d),xs,base,d,i,x,{==},fit,here,prior)

def kept(~eval: Nat -> U32,~xs: C.Words(),~base: Nat,~d: Nat,~x: U32,~r: Nat,
  prior: Previous(xs,base,r,eval),+i: Nat,fit: N.lt(i,r)) ->
  {value(M.write(U32,0,R.slot(base,d),xs,x),R.other(base,i)) == eval(i) : U32}:
  %Equal.sym(U32,value(M.write(U32,0,R.slot(base,d),xs,x),R.other(base,i)),value(xs,R.other(base,i)),R.keep_predecessor(xs,base,d,i,x)) :
    {_ == eval(i) : U32}
  prior(i,fit)