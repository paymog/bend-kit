import Base
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./text.bend as T
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../collections/vec-list-model.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

# A sweep writes every second slot. Both predecessors live on the intervening row.
def slot(+base: Nat,+deletions: Nat) -> Nat:
  Nat.add(base,Nat.double(deletions))

def other(+base: Nat,+deletions: Nat) -> Nat:
  slot(1n+base,deletions)

def right(+base: Nat,+d: Nat) -> {1n+slot(base,d) == other(base,d) : Nat}:
  {==}

def left(+base: Nat,+d: Nat) -> {1n+other(base,d) == slot(base,1n+d) : Nat}:
  +n = Nat.double(d)
  %Equal.sym(Nat,Nat.add(base,1n+1n+n),1n+Nat.add(base,1n+n),N.add_succ(base,1n+n)) : {1n+1n+Nat.add(base,n) == _ : Nat}
  %Equal.sym(Nat,Nat.add(base,1n+n),1n+Nat.add(base,n),N.add_succ(base,n)) : {1n+1n+Nat.add(base,n) == 1n+_ : Nat}
  {==}

def shift_eq(base: Nat,+a: Nat,+b: Nat) -> {Nat.is_eq(Nat.add(base,a),Nat.add(base,b)) == Nat.is_eq(a,b) : Bool}:
  match base:
    case 0n: {==}
    case 1n+k: shift_eq(k,a,b)

def parity_apart(d: Nat,i: Nat) -> {Nat.is_eq(Nat.double(d),1n+Nat.double(i)) == False{} : Bool}:
  match d i:
    case 0n _: {==}
    case 1n+ _ 0n: {==}
    case 1n+p 1n+q: parity_apart(p,q)

def disjoint(+base: Nat,+d: Nat,+i: Nat) -> {Nat.is_eq(slot(base,d),other(base,i)) == False{} : Bool}:
  +x = Nat.double(d)
  +y = Nat.double(i)
  %N.add_succ(base,y) : {Nat.is_eq(Nat.add(base,x),_) == False{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(Nat.add(base,x),Nat.add(base,1n+y)),Nat.is_eq(x,1n+y),shift_eq(base,x,1n+y)) : {_ == False{} : Bool}
  parity_apart(d,i)

def keep_predecessor(+xs: C.Words(),+base: Nat,+d: Nat,+i: Nat,+value: U32) ->
  {M.at(U32,0,M.write(U32,0,slot(base,d),xs,value),other(base,i)) == M.at(U32,0,xs,other(base,i)) : U32}:
  +k = slot(base,d)
  +j = other(base,i)
  %Equal.sym(U32,M.at(U32,0,M.write(U32,0,k,xs,value),j),Bool.pick(U32,Nat.is_eq(k,j),value,M.at(U32,0,xs,j)),C.lookup(k,j,xs,value)) :
    {_ == M.at(U32,0,xs,j) : U32}
  %Equal.sym(Bool,Nat.is_eq(k,j),False{},disjoint(base,d,i)) : {Bool.pick(U32,_,value,M.at(U32,0,xs,j)) == M.at(U32,0,xs,j) : U32}
  {==}

def packed_keep(+xs: C.Words(),+k: U32,+j: U32,+base: Nat,+d: Nat,+i: Nat,+value: U32,
  wk: {U32.to_nat(k) == slot(base,d) : Nat},wj: {U32.to_nat(j) == other(base,i) : Nat}) ->
  {C.read(C.write(xs,k,value),j) == C.read(xs,j) : U32}:
  %Equal.sym(Nat,U32.to_nat(k),slot(base,d),wk) :
    {M.at(U32,0,M.write(U32,0,_,xs,value),U32.to_nat(j)) == M.at(U32,0,xs,U32.to_nat(j)) : U32}
  %Equal.sym(Nat,U32.to_nat(j),other(base,i),wj) :
    {M.at(U32,0,M.write(U32,0,slot(base,d),xs,value),_) == M.at(U32,0,xs,_) : U32}
  keep_predecessor(xs,base,d,i,value)

def run_sum(+base: Nat,+d: Nat,+i: Nat) ->
  {Nat.add(Nat.add(base,Nat.add(d,i)),d) == Nat.add(slot(base,d),i) : Nat}:
  +di = Nat.add(d,i)
  +dd = Nat.add(d,d)
  %Equal.sym(Nat,Nat.add(Nat.add(base,di),d),Nat.add(base,Nat.add(di,d)),N.add_assoc(base,di,d)) : {_ == Nat.add(slot(base,d),i) : Nat}
  %Equal.sym(Nat,Nat.add(di,d),Nat.add(d,Nat.add(i,d)),N.add_assoc(d,i,d)) : {Nat.add(base,_) == Nat.add(slot(base,d),i) : Nat}
  %N.add_comm(d,i) : {Nat.add(base,Nat.add(d,_)) == Nat.add(slot(base,d),i) : Nat}
  %N.add_assoc(d,d,i) : {Nat.add(base,_) == Nat.add(slot(base,d),i) : Nat}
  %N.add_assoc(base,dd,i) : {_ == Nat.add(slot(base,d),i) : Nat}
  %P.double_eq_add(d) : {Nat.add(Nat.add(base,_),i) == Nat.add(slot(base,d),i) : Nat}
  {==}

def packed_pos(+g: T.Geo,+dw: U32,+iw: U32,+base: Nat,+d: Nat,+i: Nat,+cap: Nat,
  +ed: {U32.to_nat(dw) == d : Nat},+ei: {U32.to_nat(iw) == i : Nat},+eo: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},
  pow: {cap == L.pow2(32n) : Nat},room: N.lt(Nat.add(slot(base,d),i),cap)) ->
  {U32.to_nat(C.at(g,U32.sub(dw,iw))) == slot(base,d) : Nat}:
  +off = T.geo.off(g)
  +sum = U32.add(off,dw)
  +n = Nat.add(slot(base,d),i)
  +same = run_sum(base,d,i)
  +small : N.lt(Nat.add(U32.to_nat(off),U32.to_nat(dw)),L.pow2(32n)) = (
    %Equal.sym(Nat,U32.to_nat(off),Nat.add(base,Nat.add(d,i)),eo) : N.lt(Nat.add(_,U32.to_nat(dw)),L.pow2(32n))
    %Equal.sym(Nat,U32.to_nat(dw),d,ed) : N.lt(Nat.add(Nat.add(base,Nat.add(d,i)),_),L.pow2(32n))
    %Equal.sym(Nat,Nat.add(Nat.add(base,Nat.add(d,i)),d),n,same) : N.lt(_,L.pow2(32n))
    %pow : N.lt(n,_)
    room)
  +word : {U32.to_nat(sum) == n : Nat} = (
    %Equal.sym(Nat,U32.to_nat(sum),Nat.add(U32.to_nat(off),U32.to_nat(dw)),L.u32_add_nat(off,dw,small)) : {_ == n : Nat}
    %Equal.sym(Nat,U32.to_nat(off),Nat.add(base,Nat.add(d,i)),eo) : {Nat.add(_,U32.to_nat(dw)) == n : Nat}
    %Equal.sym(Nat,U32.to_nat(dw),d,ed) : {Nat.add(Nat.add(base,Nat.add(d,i)),_) == n : Nat}
    same)
  +fit : N.le(U32.to_nat(iw),U32.to_nat(sum)) = (
    %Equal.sym(Nat,U32.to_nat(sum),n,word) : N.le(U32.to_nat(iw),_)
    %Equal.sym(Nat,U32.to_nat(iw),i,ei) : N.le(_,n)
    N.le_add_left(i,slot(base,d)))
  %Equal.sym(U32,C.at(g,U32.sub(dw,iw)),U32.sub(sum,iw),K.bias(off,dw,iw)) : {U32.to_nat(_) == slot(base,d) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.sub(sum,iw)),Nat.sub(U32.to_nat(sum),U32.to_nat(iw)),L.u32_sub_nat(sum,iw,fit)) : {_ == slot(base,d) : Nat}
  %Equal.sym(Nat,U32.to_nat(sum),n,word) : {Nat.sub(_,U32.to_nat(iw)) == slot(base,d) : Nat}
  %Equal.sym(Nat,U32.to_nat(iw),i,ei) : {Nat.sub(n,_) == slot(base,d) : Nat}
  N.add_sub_cancel(slot(base,d),i)

def packed_left(+g: T.Geo,+k: U32,+base: Nat,+d: Nat,pos: {U32.to_nat(C.at(g,k)) == slot(base,1n+d) : Nat}) ->
  {U32.to_nat(C.left(g,k)) == other(base,d) : Nat}:
  +at = C.at(g,k)
  +p = other(base,d)
  +e = Equal.trans(Nat,U32.to_nat(at),slot(base,1n+d),1n+p,pos,Equal.sym(Nat,1n+p,slot(base,1n+d),left(base,d)))
  +fit : N.le(1n,U32.to_nat(at)) = (%Equal.sym(Nat,U32.to_nat(at),1n+p,e) : N.le(1n,_); N.le_add_right(1n,p))
  %Equal.sym(Nat,U32.to_nat(C.left(g,k)),Nat.sub(U32.to_nat(at),1n),L.u32_sub_nat(at,1,fit)) : {_ == p : Nat}
  %Equal.sym(Nat,U32.to_nat(at),1n+p,e) : {Nat.sub(_,1n) == p : Nat}
  {==}

def packed_right(+g: T.Geo,+k: U32,+base: Nat,+d: Nat,+cap: Nat,+pos: {U32.to_nat(C.at(g,k)) == slot(base,d) : Nat},
  pow: {cap == L.pow2(32n) : Nat},room: N.lt(other(base,d),cap)) ->
  {U32.to_nat(C.right(g,k)) == other(base,d) : Nat}:
  +at = C.at(g,k)
  +s = slot(base,d)
  %Equal.sym(U32,C.right(g,k),U32.inc(at),L.u32_add_one(at)) : {U32.to_nat(_) == other(base,d) : Nat}
  %right(base,d) : {U32.to_nat(U32.inc(at)) == _ : Nat}
  %pos : {U32.to_nat(U32.inc(at)) == 1n+_ : Nat}
  L.u32_inc_nat(at,(%Equal.sym(Nat,U32.to_nat(at),s,pos) : N.lt(1n+_,L.pow2(32n)); %Equal.sym(Nat,1n+s,other(base,d),right(base,d)) : N.lt(_,L.pow2(32n)); %pow : N.lt(other(base,d),_); room))

def double_eq(a: Nat,b: Nat) -> {Nat.is_eq(Nat.double(a),Nat.double(b)) == Nat.is_eq(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: double_eq(p,q)

def sweep_write(+xs: C.Words(),+base: Nat,+d: Nat,+i: Nat,+x: U32) ->
  {M.at(U32,0,M.write(U32,0,slot(base,d),xs,x),slot(base,i)) ==
    Bool.pick(U32,Nat.is_eq(d,i),x,M.at(U32,0,xs,slot(base,i))) : U32}:
  +k = slot(base,d)
  +j = slot(base,i)
  +old = M.at(U32,0,xs,j)
  %Equal.sym(U32,M.at(U32,0,M.write(U32,0,k,xs,x),j),Bool.pick(U32,Nat.is_eq(k,j),x,old),C.lookup(k,j,xs,x)) :
    {_ == Bool.pick(U32,Nat.is_eq(d,i),x,old) : U32}
  %Equal.sym(Bool,Nat.is_eq(k,j),Nat.is_eq(Nat.double(d),Nat.double(i)),shift_eq(base,Nat.double(d),Nat.double(i))) :
    {Bool.pick(U32,_,x,old) == Bool.pick(U32,Nat.is_eq(d,i),x,old) : U32}
  Equal.cong(Bool,U32,t => Bool.pick(U32,t,x,old),Nat.is_eq(Nat.double(d),Nat.double(i)),Nat.is_eq(d,i),double_eq(d,i))
