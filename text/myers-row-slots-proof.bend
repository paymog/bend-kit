import Base
import ./myers-cell-proof.bend as C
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
