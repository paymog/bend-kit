import Base
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-negative-scale-proof.bend as Scale
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def subtract_conserve(+stride: Nat,+need: Nat,+exp: Nat,+adjusted: Nat,+grid: Nat,
    shift: {Nat.add(stride,need) == grid : Nat},ep: {Nat.add(adjusted,need) == exp : Nat}) ->
    {Nat.add(stride,exp) == Nat.add(grid,adjusted) : Nat}:
  %ep : {Nat.add(stride,_) == Nat.add(grid,adjusted) : Nat}
  %shift : {Nat.add(stride,Nat.add(adjusted,need)) == Nat.add(_,adjusted) : Nat}
  Equal.trans(Nat,Nat.add(stride,Nat.add(adjusted,need)),Nat.add(Nat.add(stride,adjusted),need),Nat.add(Nat.add(stride,need),adjusted),
    Equal.sym(Nat,Nat.add(Nat.add(stride,adjusted),need),Nat.add(stride,Nat.add(adjusted,need)),N.add_assoc(stride,adjusted,need)),
    Scale.swapped(stride,adjusted,need))

def left(+e: U32,+k: U32,+out: U32,fit: N.le(U32.to_nat(k),63n),exact: Exp.Fits(e,k,out)) ->
    {Nat.add(1n+Normal.remaining(k),U32.to_nat(e)) == Nat.add(64n,U32.to_nat(out)) : Nat}:
  (floor,ep) = exact
  +n = U32.to_nat(k)
  subtract_conserve(1n+Normal.remaining(k),n,U32.to_nat(e),U32.to_nat(out),64n,
    Equal.cong(Nat,Nat,t => 1n+t,Nat.add(Normal.remaining(k),n),63n,N.sub_add_cancel(63n,n,fit)),ep)

def add_conserve(+grid: Nat,+input: Nat,+k: Nat,+out: Nat,shift: {Nat.add(input,k) == out : Nat}) ->
    {Nat.add(Nat.add(grid,k),input) == Nat.add(grid,out) : Nat}:
  %shift : {Nat.add(Nat.add(grid,k),input) == Nat.add(grid,_) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(grid,k),input),Nat.add(Nat.add(grid,input),k),Nat.add(grid,Nat.add(input,k)),
    Scale.swapped(grid,k,input),N.add_assoc(grid,input,k))

def right(+e: U32,+k: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},room: N.lt(Nat.add(U32.to_nat(e),U32.to_nat(k)),cap)) ->
    {Nat.add(Nat.add(64n,U32.to_nat(k)),U32.to_nat(e)) == Nat.add(64n,U32.to_nat(U32.add(e,k))) : Nat}:
  +n = U32.to_nat(e)
  +sh = U32.to_nat(k)
  add_conserve(64n,n,sh,U32.to_nat(U32.add(e,k)),
    Equal.sym(Nat,U32.to_nat(U32.add(e,k)),Nat.add(n,sh),Align.add_width(e,k,n,sh,cap,word,{==},{==},room)))

def clipped(+e: U32,+fit: N.le(U32.to_nat(e),4097n)) ->
    {Nat.add(Nat.add(64n,U32.to_nat(U32.sub(4097,e))),U32.to_nat(e)) == 4161n : Nat}:
  +n = U32.to_nat(e)
  +k = U32.to_nat(U32.sub(4097,e))
  +r = Nat.sub(4097n,n)
  +step : {Nat.add(n,k) == 4097n : Nat} = Equal.trans(Nat,Nat.add(n,k),Nat.add(k,n),4097n,N.add_comm(n,k),
    (%Equal.sym(Nat,k,r,L.u32_sub_nat(4097,e,fit)) : {Nat.add(_,n) == 4097n : Nat}; N.sub_add_cancel(4097n,n,fit)))
  add_conserve(64n,n,k,4097n,step)
