import Base
import ./f64.bend as F
import ./decimal-fast-grid-ratio-proof.bend as Grid
import ./decimal-fast-seed-align-proof.bend as Seed
import ./decimal-fast-midpoint-operands-proof.bend as Operands
import ./decimal-fast-rational-ledger-proof.bend as Ledger
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-fast-format-proof.bend as Format
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-limb-proof.bend as Big
import ./decimal-nearest-proof.bend as W
import ./decimal-positive-cut-proof.bend as Positive
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def binary_at(+s: Nat,+p: Nat,+k: Nat,+K: Nat,+q: Nat,key: {L.pow2(k) == K : Nat},sum: {Nat.add(s,p) == Nat.add(k,q) : Nat}) ->
    {Nat.mul(L.pow2(s),L.pow2(p)) == Nat.mul(K,L.pow2(q)) : Nat}:
  %key : {Nat.mul(L.pow2(s),L.pow2(p)) == Nat.mul(_,L.pow2(q)) : Nat}
  Ledger.binary_mul(s,p,k,q,sum)

def offset(+j: U32,+at: U32,+direction: Bool,proof: Offset.Offset<j,at,direction>) ->
    {Nat.add(Offset.plus(j,at),U32.to_nat(at)) == Nat.add(Offset.minus(j,at),U32.to_nat(j)) : Nat}:
  Offset.Offset{split,_,_} = proof
  split

def printed(+even: Bool,+v: Nat,+l: Nat,+h: Nat,+m: Nat,+delta: Nat,+C: Nat,+d: Nat,+D: Nat,+K: Nat,+i: Nat,+b: Nat,+p: Nat,+q: Nat,+k: Nat,+j: U32,
    C_pos: N.lt(0n,C),lower: {Nat.add(l,delta) == m : Nat},upper: {Nat.add(m,2n) == h : Nat},
    d_eq: {d == Nat.mul(L.pow2(b),D) : Nat},C_eq: {C == Nat.mul(Nat.pow(10n,i),K) : Nat},
    bin: {Nat.mul(L.pow2(b),L.pow2(p)) == Nat.mul(K,L.pow2(q)) : Nat},den: {Nat.pow(10n,350n) == D : Nat},index: {Nat.add(U32.to_nat(j),k) == i : Nat},
    inside: Sym.Symmetric(even,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(v,Nat.mul(Nat.pow(10n,k),d)))) ->
    Mid.rational_at(even,Grid.model(m,delta,p,q),Format.ratio_num(j,v),Format.ratio_den(j)):
  +a = Format.plus(j)
  +z = Format.minus(j)
  +f = U32.to_nat(j)
  +decimal = Ledger.decimal_mul(i,k,D,a,z,350n,den,Ledger.decimal(i,f,k,a,z,index,offset(j,350,U32.is_ge(j,350),Offset.exact(j,350))))
  Grid.member(even,l,h,m,delta,C,Nat.mul(Nat.pow(10n,k),d),v,p,q,Format.ratio_num(j,v),Format.ratio_den(j),C_pos,Positive.power_pos(a,10n,{==}),
    lower,upper,Grid.cross(v,k,D,K,i,a,q,b,p,d,C,d_eq,C_eq,bin,z,decimal),inside)

def native(+base: Nat,+cap: Nat,+even: Bool,+near: Bool,+f: List<&2,U32>,+be: U32,+s: Nat,+e: Nat,+index: U32,+l: Nat,+h: Nat,+m: Nat,+C: Nat,+d: Nat,+D: Nat,+K: Nat,
    +C_pos: N.lt(0n,C),+lo: {Nat.add(l,Operands.delta(near)) == m : Nat},+hi: {Nat.add(m,2n) == h : Nat},+scale: {m == Nat.mul(Big.value(base,f),4n) : Nat},
    +d_eq: {d == Nat.mul(L.pow2(Nat.add(Nat.add(s,64n),e)),D) : Nat},+C_eq: {C == Nat.mul(Nat.pow(10n,U32.to_nat(index)),K) : Nat},
    +den: {Nat.pow(10n,350n) == D : Nat},+key: {L.pow2(2048n) == K : Nat},+shift: {Nat.add(s,Nat.add(U32.to_nat(be),e)) == 3061n : Nat},
    +shifts: Shift.Shifts<be,F.u01(near)>,+t: Trace.State,+k: Nat,count: {Nat.add(U32.to_nat(Trace.cursor(t)),k) == U32.to_nat(index) : Nat},
    inside: Sym.Symmetric(even,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(W.rank(cap,Trace.picked(t)),Nat.mul(Nat.pow(10n,k),d)))) ->
    Mid.rational_at(even,Print.seed(base,f,be,F.u01(near)),Format.ratio_num(Trace.cursor(t),W.rank(cap,Trace.picked(t))),Format.ratio_den(Trace.cursor(t))):
  +p = Offset.plus(be,1075)
  +q = Offset.minus(be,1075)
  +b = Nat.add(Nat.add(s,64n),e)
  +z = Nat.add(q,2n)
  +i = U32.to_nat(index)
  +v = W.rank(cap,Trace.picked(t))
  +j = Trace.cursor(t)
  +ratio = Print.seed(base,f,be,F.u01(near))
  +magnitude = L.pow2(Seed.extra(near))
  +grid = Grid.model(m,Operands.delta(near),p,z)
  +bin = binary_at(b,p,2048n,K,z,key,Ledger.binary(s,U32.to_nat(be),e,p,q,shift,offset(be,1075,U32.is_ge(be,1075),Offset.exact(be,1075))))
  Seed.retarget(ratio,even,magnitude,grid,Format.ratio_num(j,v),Format.ratio_den(j),Field.pow2_pos(Seed.extra(near)),Seed.align(base,m,f,be,near,scale,shifts),
    printed(even,v,l,h,m,Operands.delta(near),C,d,D,K,i,b,p,z,k,j,C_pos,lo,hi,d_eq,C_eq,bin,den,count,inside))
