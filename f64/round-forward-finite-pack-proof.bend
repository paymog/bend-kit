import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-finite-window-proof.bend as Window
import ./round-forward-output-window-proof.bend as Output
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-reader-midpoint-transport-proof.bend as Cell
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-reader-repack-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def retarget(+C: Nat,+D: Nat,+b: Bool,+even: Bool,+native: Sc.Ratio,+model: Sc.Ratio,
    parity: {b == even : Bool},seed: {native == model : Sc.Ratio},cell: Mid.rational_at(even,model,C,D)) -> Mid.rational_at(b,native,C,D):
  %Equal.sym(Bool,b,even,parity) : Mid.rational_at(_,native,C,D)
  %Equal.sym(Sc.Ratio,native,model,seed) : Mid.rational_at(even,_,C,D)
  cell

def placed(+radix: Nat,+h: U32,+lo: U32,+C: Nat,+D: Nat,+even: Bool,+model: Sc.Ratio,
    parity: {Packed.parity(lo) == even : Bool},
    seed: {Print.seed(radix,Packed.coeff(h,lo),Fields.biased(h),Packed.adjust(h,lo)) == model : Sc.Ratio},
    cell: Mid.rational_at(even,model,C,D)) ->
    Mid.rational_at(Packed.parity(lo),Print.seed(radix,Packed.coeff(h,lo),Fields.biased(h),Packed.adjust(h,lo)),C,D):
  retarget(C,D,Packed.parity(lo),even,Print.seed(radix,Packed.coeff(h,lo),Fields.biased(h),Packed.adjust(h,lo)),model,parity,seed,cell)

def finish(+s: U32,+h: U32,+lo: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+even: Bool,+m: Nat,+p: Nat,+q: Nat,+t: Nat,
    sign: {Bits.sign(h) == s : U32},fin: {M.exponent_all(h) == False{} : Bool},nz: {Packed.zero(h,lo) == False{} : Bool},
    parity: {Packed.parity(lo) == even : Bool},
    seed: {Print.seed(radix,Packed.coeff(h,lo),Fields.biased(h),Packed.adjust(h,lo)) == Seed.model(m,p,q,t) : Sc.Ratio},
    cell: Mid.rational_at(even,Seed.model(m,p,q,t),C,D)) -> M.rne_with(s,C,D,z,o,radix,F.F64{h,lo}):
  Output.finite(s,h,lo,C,D,z,o,radix,sign,fin,nz,placed(radix,h,lo,C,D,even,Seed.model(m,p,q,t),parity,seed,cell))

def exact(+s: U32,+h: U32,+lo: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+even: Bool,+m: Nat,+p: Nat,+q: Nat,+t: Nat,
    +n: Nat,+d: Nat,+x: Nat,+bias: Nat,+k: Nat,
    sign: {Bits.sign(h) == s : U32},fin: {M.exponent_all(h) == False{} : Bool},nz: {Packed.zero(h,lo) == False{} : Bool},
    parity: {Packed.parity(lo) == even : Bool},
    seed: {Print.seed(radix,Packed.coeff(h,lo),Fields.biased(h),Packed.adjust(h,lo)) == Seed.model(m,p,q,t) : Sc.Ratio},
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),exp: {Nat.add(p,bias) == Nat.add(k,Nat.add(x,q)) : Nat},
    margins: Cell.Margins(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),Nat.mul(L.pow2(k),d)),Nat.mul(n,2n),Nat.mul(L.pow2(k),d),Nat.mul(L.pow2(t),Nat.mul(L.pow2(k),d)))) ->
    M.rne_with(s,C,D,z,o,radix,F.F64{h,lo}):
  finish(s,h,lo,C,D,z,o,radix,even,m,p,q,t,sign,fin,nz,parity,seed,Window.exact(even,m,n,d,C,D,x,bias,p,q,t,k,dp,Dp,ratio,exp,margins))
