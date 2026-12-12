import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# Each entry is a checked read equation. The evidence is data, so replay can
# consult it repeatedly without treating a captured runtime closure as a template.
def Entries(-item: Nat -> Data,n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+p: +Sigma<Entries(item,p),_ => item(p)>

def choose(-item: Nat -> Data,earlier: Bool,+i: Nat,+n: Nat,flag: {Nat.is_lt(i,n) == earlier : Bool},fit: N.lt(i,1n+n),
  prev: N.lt(i,n) -> item(i),here: item(n)) -> item(i):
  match earlier:
    case True{}: prev(flag)
    case False{}:
      +e = N.le_antisymm(i,n,N.le_of_lt_succ(i,n,fit),N.le_of_not_lt(i,n,flag))
      %Equal.sym(Nat,i,n,e) : item(_)
      here

def lookup(-item: Nat -> Data,n: Nat,+i: Nat,fit: N.lt(i,n),table: Entries(item,n)) -> item(i):
  match n:
    case 0n: Empty.absurd(item(i),N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,i,0n,N.zero_le(i),fit)))
    case 1n+ +p:
      (earlier,last) = table
      choose(item,Nat.is_lt(i,p),i,p,{==},fit,small => lookup(item,p,i,small,earlier),last)
