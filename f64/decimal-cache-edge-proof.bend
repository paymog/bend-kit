import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Radix<-base: Nat,-word: Nat> is Data:
  Radix{base_eq: {L.pow2(16n) == base : Nat},word_eq: {L.pow2(32n) == word : Nat},square: {word == Nat.mul(base,base) : Nat},
    pos: N.lt(0n,base)}

def w4(p: P.Power) -> F.W4:
  match p:
    case P.Power{a,b,c,d,e,is_exact}: F.W4{a,b,c,d}

def lo(+x: U32) -> U32:
  U32.and(x,65535)

def hi(+x: U32) -> U32:
  U32.shrn(x,16n)

def high_bound(+base: Nat,+word: Nat,+x: U32,r: Radix<base,word>) -> N.lt(U32.to_nat(hi(x)),base):
  Radix{radix,cap,square,pos} = r
  +a = U32.to_nat(hi(x))
  +b = U32.to_nat(lo(x))
  Big.carry_bound(x,base,word,a,b,Sub.split_at(x,base,radix),cap,square)

def limb_step(+base: Nat,+word: Nat,+x: U32,+t: List<&2,U32>,+r: Radix<base,word>,valid: Big.limbs(t,base)) -> Big.limbs(E.extend(x,t),base):
  Radix{radix,cap,square,pos} = r
  (Sub.low_at(x,base,radix),(high_bound(base,word,x,r),valid))

def endpoint_fit(+base: Nat,+word: Nat,p: P.Power,+t: U32,+r: Radix<base,word>) -> Big.limbs(E.endpoint(p,t),base):
  match p:
    case P.Power{+a,+b,+c,+d,e,is_exact}:
      Radix{radix,cap,square,pos} = r
      (Sub.low_at(t,base,radix),limb_step(base,word,d,E.extend(c,E.extend(b,E.extend(a,Nil{}))),r,
        limb_step(base,word,c,E.extend(b,E.extend(a,Nil{})),r,limb_step(base,word,b,E.extend(a,Nil{}),r,limb_step(base,word,a,Nil{},r,Unit{})))))

def extend_rank(+base: Nat,+word: Nat,+t: List<&2,U32>,+x: U32,radix: {L.pow2(16n) == base : Nat},square: {word == Nat.mul(base,base) : Nat}) ->
    {Big.value(base,E.extend(x,t)) == W.push(word,Big.value(base,t),U32.to_nat(x)) : Nat}:
  +n = Big.value(base,t)
  +a = U32.to_nat(hi(x))
  +b = U32.to_nat(lo(x))
  +bb = Nat.mul(base,base)
  +z = W.push(bb,n,Nat.add(Nat.mul(a,base),b))
  +u = W.push(bb,n,U32.to_nat(x))
  Equal.trans(Nat,Big.value(base,E.extend(x,t)),z,W.push(word,n,U32.to_nat(x)),Whole.group_two(base,n,a,b),
    Equal.trans(Nat,z,u,W.push(word,n,U32.to_nat(x)),
      Equal.cong(Nat,Nat,y => W.push(bb,n,y),Nat.add(Nat.mul(a,base),b),U32.to_nat(x),Sub.split_at(x,base,radix)),
      Equal.cong(Nat,Nat,y => W.push(y,n,U32.to_nat(x)),bb,word,Equal.sym(Nat,word,bb,square))))

def endpoint_rank(+base: Nat,+word: Nat,p: P.Power,+t: U32,+radix: {L.pow2(16n) == base : Nat},+square: {word == Nat.mul(base,base) : Nat}) ->
    {Big.value(base,E.endpoint(p,t)) == W.push(base,W.rank(w4(p),word),U32.to_nat(lo(t))) : Nat}:
  match p:
    case P.Power{+a,+b,+c,+d,e,is_exact}:
      +u = E.extend(a,Nil{})
      +v = E.extend(b,u)
      +w = E.extend(c,v)
      +s = U32.to_nat(lo(t))
      +goal = W.push(base,W.rank(F.W4{a,b,c,d},word),s)
      %Equal.sym(Nat,Big.value(base,E.extend(d,w)),W.push(word,Big.value(base,w),U32.to_nat(d)),extend_rank(base,word,w,d,radix,square)) : {W.push(base,_,s) == goal : Nat}
      %Equal.sym(Nat,Big.value(base,w),W.push(word,Big.value(base,v),U32.to_nat(c)),extend_rank(base,word,v,c,radix,square)) : {W.push(base,W.push(word,_,U32.to_nat(d)),s) == goal : Nat}
      %Equal.sym(Nat,Big.value(base,v),W.push(word,Big.value(base,u),U32.to_nat(b)),extend_rank(base,word,u,b,radix,square)) : {W.push(base,W.push(word,W.push(word,_,U32.to_nat(c)),U32.to_nat(d)),s) == goal : Nat}
      %Equal.sym(Nat,Big.value(base,u),W.push(word,0n,U32.to_nat(a)),extend_rank(base,word,Nil{},a,radix,square)) : {W.push(base,W.push(word,W.push(word,W.push(word,_,U32.to_nat(b)),U32.to_nat(c)),U32.to_nat(d)),s) == goal : Nat}
      %Whole.leading_zero(word,U32.to_nat(a)) : {W.push(base,W.push(word,W.push(word,W.push(word,_,U32.to_nat(b)),U32.to_nat(c)),U32.to_nat(d)),s) == goal : Nat}
      {==}

def swap(+m: U32,+x: U32) -> {U32.mul(m,x) == U32.mul(x,m) : U32}:
  +a = U32.to_nat(m)
  +b = U32.to_nat(x)
  +p = U32.to_nat(U32.mul(m,x))
  +q = U32.to_nat(U32.mul(x,m))
  +r = Nat.mod(Nat.mul(a,b),L.pow2(32n))
  L.u32_to_nat_inj(U32.mul(m,x),U32.mul(x,m),
    Equal.trans(Nat,p,r,q,L.u32_mul_mod(m,x),
      Equal.sym(Nat,q,r,(%N.mul_comm(b,a) : {q == Nat.mod(_,L.pow2(32n)) : Nat}; L.u32_mul_mod(x,m)))))

def product_eq(+a: List<&2,U32>,+m: U32,+c: U32) -> {E.product(a,m,c) == F.Big.mul1(a,m,c) : List<&2,U32>}:
  match a:
    case Nil{}: {==}
    case Con{+x,+xs}:
      +t = U32.add(U32.mul(x,m),c)
      %Equal.sym(U32,U32.mul(m,x),U32.mul(x,m),swap(m,x)) :
        {Con{U32.and(U32.add(_,c),65535),E.product(xs,m,U32.shrn(U32.add(_,c),16n))} == F.Big.mul1(Con{x,xs},m,c) : List<&2,U32>}
      Equal.cong(List<&2,U32>,List<&2,U32>,ys => Con{U32.and(t,65535),ys},
        E.product(xs,m,U32.shrn(t,16n)),F.Big.mul1(xs,m,U32.shrn(t,16n)),product_eq(xs,m,U32.shrn(t,16n)))

def scaled_value(+base: Nat,+a: List<&2,U32>,+m: U32,
    both: {Big.value(base,F.Big.mul1(a,m,0)) == Nat.add(Nat.mul(Big.value(base,a),U32.to_nat(m)),0n) : Nat} & Big.limbs(F.Big.mul1(a,m,0),base)) ->
    Big.limbs(F.Big.mul1(a,m,0),base) & {Big.value(base,F.Big.mul1(a,m,0)) == Nat.mul(Big.value(base,a),U32.to_nat(m)) : Nat}:
  (eq,valid) = both
  +v = Nat.mul(Big.value(base,a),U32.to_nat(m))
  (valid,Equal.trans(Nat,Big.value(base,F.Big.mul1(a,m,0)),Nat.add(v,0n),v,eq,N.add_zero(v)))

def compare(+base: Nat,+a: List<&2,U32>,+m: U32,+b: List<&2,U32>,+n: U32,pos: N.lt(0n,base),
    ax: Big.limbs(F.Big.mul1(a,m,0),base) & {Big.value(base,F.Big.mul1(a,m,0)) == Nat.mul(Big.value(base,a),U32.to_nat(m)) : Nat},
    bx: Big.limbs(F.Big.mul1(b,n,0),base) & {Big.value(base,F.Big.mul1(b,n,0)) == Nat.mul(Big.value(base,b),U32.to_nat(n)) : Nat},
    test: {E.le(a,m,b,n) == True{} : Bool}) -> N.le(Nat.mul(Big.value(base,a),U32.to_nat(m)),Nat.mul(Big.value(base,b),U32.to_nat(n))):
  (va,ae) = ax
  (vb,be) = bx
  +x = F.Big.mul1(a,m,0)
  +y = F.Big.mul1(b,n,0)
  %ae : N.le(_,Nat.mul(Big.value(base,b),U32.to_nat(n)))
  %be : N.le(Big.value(base,x),_)
  %Canon.cmp_norm(x,y,base,pos,va,vb) : {Cmp.is_le(_) == True{} : Bool}
  %product_eq(a,m,0) : {Cmp.is_le(F.Big.cmp(F.Big.norm(_),F.Big.norm(y))) == True{} : Bool}
  %product_eq(b,n,0) : {Cmp.is_le(F.Big.cmp(E.scaled(a,m),F.Big.norm(_))) == True{} : Bool}
  test

def cmp_le(+base: Nat,+word: Nat,+a: List<&2,U32>,+m: U32,+b: List<&2,U32>,+n: U32,r: Radix<base,word>,
    m_fit: N.le(U32.to_nat(m),base),n_fit: N.le(U32.to_nat(n),base),a_fit: Big.limbs(a,base),b_fit: Big.limbs(b,base),
    test: {E.le(a,m,b,n) == True{} : Bool}) -> N.le(Nat.mul(Big.value(base,a),U32.to_nat(m)),Nat.mul(Big.value(base,b),U32.to_nat(n))):
  Radix{+radix,+cap,+square,+pos} = r
  compare(base,a,m,b,n,pos,scaled_value(base,a,m,Big.mul1_at(a,m,0,base,word,radix,cap,square,m_fit,pos,a_fit)),
    scaled_value(base,b,n,Big.mul1_at(b,n,0,base,word,radix,cap,square,n_fit,pos,b_fit)),test)
