import Base
import ./myers-cell-proof.bend as C
import ./myers-row-slots-proof.bend as R
import ../collections/vec-list-model.bend as M
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+xs: C.Words(),+slot: Nat) -> U32: M.at(U32,0,xs,slot)

def empty(-xs: C.Words(),-base: Nat,-eval: Nat -> U32,+i: Nat,h: N.lt(i,0n)) -> {value(xs,R.slot(base,i)) == eval(i) : U32}:
  match i:
    case 0n: Empty.absurd({value(xs,R.slot(base,0n)) == eval(0n) : U32},P.ft(h))
    case 1n+p: Empty.absurd({value(xs,R.slot(base,1n+p)) == eval(1n+p) : U32},P.ft(h))

def apart(a: Nat,b: Nat,h: N.lt(b,a)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: Equal.sym(Bool,False{},True{},h)
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: apart(p,q,h)

def Entries(+xs: C.Words(),+base: Nat,n: Nat,-eval: Nat -> U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+k: +Sigma<Entries(xs,base,k,eval),_ => {value(xs,R.slot(base,k)) == eval(k) : U32}>

def at_index(-xs: C.Words(),-base: Nat,+n: Nat,-eval: Nat -> U32,+i: Nat,
  fit: N.lt(i,1n+n),short: {Nat.is_lt(i,n) == False{} : Bool},last: {value(xs,R.slot(base,n)) == eval(n) : U32}) ->
  {value(xs,R.slot(base,i)) == eval(i) : U32}:
  +eq = N.le_antisymm(i,n,N.le_of_lt_succ(i,n,fit),N.le_of_not_lt(i,n,short))
  %Equal.sym(Nat,i,n,eq) : {value(xs,R.slot(base,_)) == eval(_) : U32}
  last

def opened(old: Bool,-xs: C.Words(),-base: Nat,-eval: Nat -> U32,+n: Nat,+i: Nat,
  flag: {Nat.is_lt(i,n) == old : Bool},fit: N.lt(i,1n+n),last: {value(xs,R.slot(base,n)) == eval(n) : U32},
  prior: N.lt(i,n) -> {value(xs,R.slot(base,i)) == eval(i) : U32}) -> {value(xs,R.slot(base,i)) == eval(i) : U32}:
  match old:
    case True{}: prior(flag)
    case False{}: at_index(xs,base,n,eval,i,fit,flag,last)

def get(-xs: C.Words(),-base: Nat,n: Nat,-eval: Nat -> U32,+i: Nat,fit: N.lt(i,n),proof: Entries(xs,base,n,eval)) ->
  {value(xs,R.slot(base,i)) == eval(i) : U32}:
  match n:
    case 0n: empty(xs,base,eval,i,fit)
    case 1n+ +k:
      (prior,last) = proof
      opened(Nat.is_lt(i,k),xs,base,eval,k,i,{==},fit,last,short => get(xs,base,k,eval,i,short,prior))

def keep_one(+xs: C.Words(),+base: Nat,+done: Nat,+i: Nat,+x: U32,lt: N.lt(i,done)) ->
  {value(M.write(U32,0,R.slot(base,done),xs,x),R.slot(base,i)) == value(xs,R.slot(base,i)) : U32}:
  +p = R.slot(base,i)
  %Equal.sym(U32,value(M.write(U32,0,R.slot(base,done),xs,x),p),Bool.pick(U32,Nat.is_eq(done,i),x,value(xs,p)),R.sweep_write(xs,base,done,i,x)) : {_ == value(xs,p) : U32}
  %Equal.sym(Bool,Nat.is_eq(done,i),False{},apart(done,i,lt)) : {Bool.pick(U32,_,x,value(xs,p)) == value(xs,p) : U32}
  {==}

def keep_prefix(+xs: C.Words(),+base: Nat,+done: Nat,n: Nat,+x: U32,-eval: Nat -> U32,fit: N.le(n,done),proof: Entries(xs,base,n,eval)) ->
  Entries(M.write(U32,0,R.slot(base,done),xs,x),base,n,eval):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      (before,last) = proof
      +lt = N.lt_of_lt_of_le(k,1n+k,done,N.lt_succ_self(k),fit)
      (keep_prefix(xs,base,done,k,x,eval,N.le_of_lt(k,done,lt),before),
        Equal.trans(U32,value(M.write(U32,0,R.slot(base,done),xs,x),R.slot(base,k)),value(xs,R.slot(base,k)),eval(k),keep_one(xs,base,done,k,x,lt),last))

def add(+xs: C.Words(),+base: Nat,+done: Nat,+x: U32,-eval: Nat -> U32,proof: Entries(xs,base,done,eval),e: {x == eval(done) : U32}) ->
  Entries(M.write(U32,0,R.slot(base,done),xs,x),base,1n+done,eval):
  +p = R.slot(base,done)
  (keep_prefix(xs,base,done,done,x,eval,N.le_refl(done),proof),
    (%Equal.sym(U32,value(M.write(U32,0,p,xs,x),p),Bool.pick(U32,Nat.is_eq(done,done),x,value(xs,p)),R.sweep_write(xs,base,done,done,x)) : {_ == eval(done) : U32};
     %Equal.sym(Bool,Nat.is_eq(done,done),True{},N.is_eq_refl(done)) : {Bool.pick(U32,_,x,value(xs,p)) == eval(done) : U32}; e))

def preserve(+xs: C.Words(),+base: Nat,+done: Nat,n: Nat,+x: U32,-eval: Nat -> U32,proof: Entries(xs,1n+base,n,eval)) ->
  Entries(M.write(U32,0,R.slot(base,done),xs,x),1n+base,n,eval):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      (before,last) = proof
      +p = R.other(base,k)
      (preserve(xs,base,done,k,x,eval,before),
        Equal.trans(U32,value(M.write(U32,0,R.slot(base,done),xs,x),p),value(xs,p),eval(k),R.keep_predecessor(xs,base,done,k,x),last))