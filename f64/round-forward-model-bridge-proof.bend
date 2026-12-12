import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def specialize(+big: Bool,+zero: Bool,+h: U32,+l: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+Z: Nat,+O: Nat,+R: Nat,
    ze: {Z == z : Nat},oe: {O == o : Nat},re: {R == radix : Nat},proof: M.midpoint_with(big,zero,h,l,C,D,z,o,radix)) ->
    M.midpoint_with(big,zero,h,l,C,D,Z,O,R):
  %Equal.sym(Nat,Z,z,ze) : M.midpoint_with(big,zero,h,l,C,D,_,O,R)
  %Equal.sym(Nat,O,o,oe) : M.midpoint_with(big,zero,h,l,C,D,z,_,R)
  %Equal.sym(Nat,R,radix,re) : M.midpoint_with(big,zero,h,l,C,D,z,o,_)
  proof

def exact(+s: U32,+C: Nat,+D: Nat,out: F.F64,
    proof: M.rne_with(s,C,D,L.pow2(1075n),M.overflow_midpoint(),L.pow2(16n),out)) -> M.rne(s,C,D,out):
  match out:
    case F.F64{h,l}: proof
