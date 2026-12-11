import Base
import ./f64.bend as F
import ./round-adjust-normal-proof.bend as Z
import ./round-adjust-output-proof.bend as O
import ./round-adjust-witness-proof.bend as W
import ./round-pack-rank-proof.bend as K
import ./round-packed-value-proof.bend as V
import ./round-normal-proof.bend as P
import ./round-exponent-proof.bend as E
import ./round-increment-proof.bend as I
import ./round-remainder-proof.bend as J
import ./round-unit-add-proof.bend as U
import ./round-clz-proof.bend as C
import ../bits/field-proof.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def convert_interval(+w: Nat, +lo: Nat, +hi: Nat, +m: Nat, +v: Nat,
    low: {Nat.mul(lo,m) == w : Nat}, high: {Nat.mul(hi,m) == Nat.add(w,w) : Nat},
    limits: N.le(w,v) & N.le(v,Nat.add(w,w))) -> N.le(Nat.mul(lo,m),v) & N.le(v,Nat.mul(hi,m)):
  %Equal.sym(Nat,Nat.mul(lo,m),w,low) : N.le(_,v) & N.le(v,Nat.mul(hi,m))
  %Equal.sym(Nat,Nat.mul(hi,m),Nat.add(w,w),high) : N.le(w,v) & N.le(v,_)
  limits

def upper_word() -> {U32.to_nat(2097152) == Nat.double(L.pow2(20n)) : Nat}:
  C.nat_of_equal(U32.shln(1,21n),2097152,Nat.double(L.pow2(20n)),{==},B.shln_one_nat(21n,{==}))

def selected(+s: Bool, +e: U32, +a: U32, +b: U32, +c: U32, +d: U32, +r: Nat, +u: Nat,
    hi: N.lt(U32.to_nat(e),1075n),
    source: {r == Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),
      K.frac(L.pow2(32n),a,b)) : Nat},
    sum: {I.decode(L.pow2(32n),F.W2{c,d}) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(a),b}),u) : Nat},
    chosen: Z.PackedCase(F.u01(s),U32.add(e,4096),c,d,L.pow2(32n),L.pow2(20n),Nat.double(L.pow2(20n)))) ->
    W.Witness(s,U32.to_nat(e),Nat.add(r,u),F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{c,d,0,0},False{}})):
  match chosen:
    case Inl{p}:
      (eq,(lo,up)) = p
      +y = F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{c,d,0,0},False{}})
      O.normal_case(s,e,a,b,c,d,r,u,y,hi,lo,up,source,sum,eq)
    case Inr{p}:
      (eq,edge) = p
      +y = F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{c,d,0,0},False{}})
      O.carry_case(s,e,a,b,r,u,I.decode(L.pow2(32n),F.W2{c,d}),y,hi,source,sum,edge,eq)

def guards(+e: U32, +hi: N.lt(U32.to_nat(e),1075n)) -> {U32.is_ge(U32.sub(U32.add(e,4096),4096),2047) == False{} : Bool}:
  %Equal.sym(U32,U32.sub(U32.add(e,4096),4096),e,E.debias(e,hi)) : {U32.is_ge(_,2047) == False{} : Bool}
  E.finite(e,N.lt_trans(U32.to_nat(e),1075n,1076n,hi,{==}))

def lower_product() -> {Nat.mul(L.pow2(20n),L.pow2(32n)) == L.pow2(Nat.add(20n,32n)) : Nat}:
  Equal.sym(Nat,L.pow2(Nat.add(20n,32n)),Nat.mul(L.pow2(20n),L.pow2(32n)),V.combined_power())

def known(+s: Bool, +e: U32, +a: U32, +b: U32, +c: U32, +d: U32, +r: Nat, +u: Nat,
    +hi: N.lt(U32.to_nat(e),1075n),
    source: {r == Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),
      K.frac(L.pow2(32n),a,b)) : Nat},
    sum: {I.decode(L.pow2(32n),F.W2{c,d}) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(a),b}),u) : Nat},
    interval: N.le(L.pow2(Nat.add(20n,32n)),I.decode(L.pow2(32n),F.W2{c,d})) &
      N.le(I.decode(L.pow2(32n),F.W2{c,d}),Nat.add(L.pow2(Nat.add(20n,32n)),L.pow2(Nat.add(20n,32n))))) ->
    W.Witness(s,U32.to_nat(e),Nat.add(r,u),F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{c,d,0,0},False{}})):
  +m = L.pow2(32n)
  +w = L.pow2(Nat.add(20n,32n))
  +h = L.pow2(20n)
  +x = Nat.double(h)
  +v = I.decode(m,F.W2{c,d})
  +s0 = F.u01(s)
  +ee = U32.add(e,4096)
  selected(s,e,a,b,c,d,r,u,hi,source,sum,Z.dispatch(Nat.is_lt(v,Nat.mul(x,m)),s0,ee,c,d,m,h,x,{==},L.u32_to_nat_lt(d),B.pow2_pos(32n),upper_word(),
    convert_interval(w,h,x,m,v,lower_product(),O.double_width(m,h,w,V.combined_power()),interval),
    l => h1 => P.exact_pack(s0,ee,c,d,l,h1,guards(e,hi)),
    E.finite(U32.sub(U32.add(ee,1),4096),E.bumped_room(e,hi))))
