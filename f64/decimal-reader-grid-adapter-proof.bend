import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-normalized-proof.bend as Left
import ./decimal-reader-right-proof.bend as Right
import ./decimal-reader-division-exact-proof.bend as Division
import ./decimal-reader-subnormal-proof.bend as Sub
import ./decimal-reader-binade-proof.bend as Binade
import ./decimal-reader-midpoint-band-proof.bend as Scale
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def even(+base: Nat,+w: F.W2) -> Bool:
  Bool.not(Cell.odd(Inc.decode(base,w)))

def packed(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W2) -> F.F64:
  Near.carry_of(s,e,w,Nat.is_lt(Inc.decode(base,w),Nat.mul(lim,base)))

def cell_at(+base: Nat,+w: F.W2,+num: Nat,+denom: Nat) -> Type:
  Cell.Cell(even(base,w),Inc.decode(base,w),Nat.double(num),denom)

def left(+base: Nat,+lim: Nat,+s: U32,+e: U32,+shift: U32,+whole: Nat,+d: Nat,+r: Nat,+goal: F.F64,+n: Nat,+target: F.W2,
    balance: {Nat.add(Nat.mul(whole,d),r) == n : Nat},
    cell: cell_at(base,target,n,Binade.edge(d,1n+Left.remaining(shift))),emit: {packed(base,lim,s,e,target) == goal : F.F64}) ->
    Left.Expected<base,lim,s,e,shift,whole,d,r,goal>:
  +k = Left.remaining(shift)
  +sum = Nat.add(Nat.mul(whole,d),r)
  Left.Expected{target,
    (%Equal.sym(Nat,sum,n,balance) : cell_at(base,target,_,Nat.double(Binade.edge(d,k))); %Scale.next_stride(d,k) : cell_at(base,target,n,_); cell),emit}

def stride(+base: Nat,+k: Nat,+w: Nat,+d: Nat,power: {L.pow2(w) == Nat.mul(base,base) : Nat}) ->
    {Binade.edge(d,Nat.add(w,k)) == Nat.mul(Nat.mul(base,base),Nat.mul(L.pow2(k),d)) : Nat}:
  +u = L.pow2(w)
  +v = L.pow2(k)
  +b = Nat.mul(base,base)
  %Equal.sym(Nat,L.pow2(Nat.add(w,k)),Nat.mul(u,v),W.pow2_add(w,k)) : {Nat.mul(_,d) == Nat.mul(b,Nat.mul(v,d)) : Nat}
  %power : {Nat.mul(Nat.mul(u,v),d) == Nat.mul(_,Nat.mul(v,d)) : Nat}
  N.mul_assoc(u,v,d)

def right(+base: Nat,+lim: Nat,+s: U32,+e: U32,+k: Nat,+whole: Nat,+d: Nat,+r: Nat,+goal: F.F64,+n: Nat,+target: F.W2,
    power: {L.pow2(64n) == Nat.mul(base,base) : Nat},balance: {Nat.add(Nat.mul(whole,d),r) == n : Nat},
    cell: cell_at(base,target,n,Binade.edge(d,Nat.add(64n,k))),emit: {packed(base,lim,s,e,target) == goal : F.F64}) ->
    Right.Expected<base,lim,s,e,L.pow2(k),whole,d,r,goal>:
  +sum = Nat.add(Nat.mul(whole,d),r)
  +p = Nat.mul(Nat.mul(base,base),Nat.mul(L.pow2(k),d))
  Right.Expected{target,(%Equal.sym(Nat,sum,n,balance) : cell_at(base,target,_,p); %stride(base,k,64n,d,power) : cell_at(base,target,n,_); cell),emit}

def floor(+base: Nat,+lim: Nat,+s: U32,+e: U32,+n: Nat,+d: Nat,+goal: F.F64,+target: F.W2,
    power: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    cell: cell_at(base,target,n,Binade.edge(d,Nat.add(64n,U32.to_nat(U32.sub(4097,e))))),emit: {packed(base,lim,s,4097,target) == goal : F.F64}) ->
    Division.LowCell<base,lim,s,e,n,d,goal>:
  Division.LowCell{target,(%stride(base,U32.to_nat(U32.sub(4097,e)),64n,d,power) : cell_at(base,target,n,_); cell),emit}
