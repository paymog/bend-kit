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

def upper_word_pow() -> {U32.to_nat(2097152) == L.pow2(21n) : Nat}:
  C.nat_of_equal(U32.shln(1,21n),2097152,L.pow2(21n),{==},B.shln_one_nat(21n,{==}))

def upper_at(+a: U32, +n: Nat, eq: {U32.to_nat(a) == L.pow2(1n+n) : Nat}) ->
    {U32.to_nat(a) == Nat.double(L.pow2(n)) : Nat}:
  eq

def upper_word() -> {U32.to_nat(2097152) == Nat.double(L.pow2(20n)) : Nat}:
  upper_at(2097152,20n,upper_word_pow())

def edge_value(+m: Nat, +upper: Nat, +c: U32, +d: U32,
    e: {J.value(m,U32.to_nat(c),U32.to_nat(d)) == Nat.mul(upper,m) : Nat}) ->
    {I.decode(m,F.W2{c,d}) == Nat.mul(upper,m) : Nat}:
  e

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
      O.carry_case(s,e,a,b,r,u,I.decode(L.pow2(32n),F.W2{c,d}),y,hi,source,sum,edge_value(L.pow2(32n),Nat.double(L.pow2(20n)),c,d,edge),eq)

def guards(+e: U32, +hi: N.lt(U32.to_nat(e),1075n)) -> {U32.is_ge(U32.sub(U32.add(e,4096),4096),2047) == False{} : Bool}:
  %Equal.sym(U32,U32.sub(U32.add(e,4096),4096),e,E.debias(e,hi)) : {U32.is_ge(_,2047) == False{} : Bool}
  E.finite(e,N.lt_trans(U32.to_nat(e),1075n,1076n,hi,{==}))

def lower_product() -> {Nat.mul(L.pow2(20n),L.pow2(32n)) == L.pow2(Nat.add(20n,32n)) : Nat}:
  Equal.sym(Nat,L.pow2(Nat.add(20n,32n)),Nat.mul(L.pow2(20n),L.pow2(32n)),V.combined_power())

def dispatch_at(+s: U32, +e: U32, +a: U32, +b: U32, +m: Nat, +lo: Nat, +hi: Nat,
    bound: N.lt(U32.to_nat(b),m), pos: N.lt(0n,m), limit: {U32.to_nat(2097152) == hi : Nat},
    interval: N.le(Nat.mul(lo,m),I.decode(m,F.W2{a,b})) & N.le(I.decode(m,F.W2{a,b}),Nat.mul(hi,m)),
    pack: (N.le(lo,U32.to_nat(a)) -> N.lt(U32.to_nat(a),hi) ->
      {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}),
    fin: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) -> Z.PackedCase(s,e,a,b,m,lo,hi):
  +v = J.value(m,U32.to_nat(a),U32.to_nat(b))
  Z.dispatch(Nat.is_lt(v,Nat.mul(hi,m)),s,e,a,b,m,lo,hi,{==},bound,pos,limit,interval,pack,fin)

def power_lt(+x: Nat, +n: Nat, h: N.lt(x,Nat.double(L.pow2(n)))) -> N.lt(x,L.pow2(1n+n)):
  h

def upper_lt(+a: U32, h: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n)))) -> N.lt(U32.to_nat(a),L.pow2(21n)):
  power_lt(U32.to_nat(a),20n,h)

def actual_pack(+s: U32, +e: U32, +a: U32, +b: U32,
    l: N.le(L.pow2(20n),U32.to_nat(a)), h: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n))),
    f: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  P.exact_pack(s,e,a,b,l,upper_lt(a,h),f)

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
  choices = dispatch_at(s0,ee,c,d,m,h,x,L.u32_to_nat_lt(d),B.pow2_pos(32n),upper_word(),
    convert_interval(w,h,x,m,v,lower_product(),O.double_width(m,h,w,V.combined_power()),interval),
    l => h1 => actual_pack(s0,ee,c,d,l,h1,guards(e,hi)),
    E.finite(U32.sub(U32.add(ee,1),4096),E.bumped_room(e,hi)))
  selected(s,e,a,b,c,d,r,u,hi,source,sum,choices)
