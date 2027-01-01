import Base
import ./f64.bend as F
import ./decimal-under-proof.bend as Under
import ./decimal-reader-residue-proof.bend as Res
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def left_product(+n: Nat,+A: Nat,+D: Nat,+K: Nat) ->
    {Nat.mul(Nat.mul(Nat.mul(n,A),D),K) == Nat.mul(Nat.mul(n,Nat.mul(A,K)),D) : Nat}:
  +v = Nat.mul(n,A)
  +p = Nat.mul(v,K)
  +q = Nat.mul(n,Nat.mul(A,K))
  Equal.trans(Nat,Nat.mul(Nat.mul(v,D),K),Nat.mul(p,D),Nat.mul(q,D),Big.product_order(v,D,K),
    Equal.cong(Nat,Nat,t => Nat.mul(t,D),p,q,N.mul_assoc(n,A,K)))

def right_product(+C: Nat,+d: Nat,+B: Nat,+K: Nat) ->
    {Nat.mul(Nat.mul(C,Nat.mul(d,B)),K) == Nat.mul(C,Nat.mul(Nat.mul(K,d),B)) : Nat}:
  +u = Nat.mul(d,B)
  +v = Nat.mul(u,K)
  +p = Nat.mul(Nat.mul(d,K),B)
  +q = Nat.mul(Nat.mul(K,d),B)
  Equal.trans(Nat,Nat.mul(Nat.mul(C,u),K),Nat.mul(C,v),Nat.mul(C,q),N.mul_assoc(C,u,K),
    Equal.cong(Nat,Nat,t => Nat.mul(C,t),v,q,Equal.trans(Nat,v,p,q,Big.product_order(d,B,K),
      Equal.cong(Nat,Nat,t => Nat.mul(t,B),Nat.mul(d,K),Nat.mul(K,d),N.mul_comm(d,K)))))

def preserve(+e: Nat,+k: Nat,+floor: Nat,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+bias: Nat,
    exp: {Nat.add(e,k) == floor : Nat},cross: {Nat.mul(Nat.mul(n,L.pow2(e)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) ->
    {Nat.mul(Nat.mul(n,L.pow2(floor)),D) == Nat.mul(C,Nat.mul(Nat.mul(L.pow2(k),d),L.pow2(bias))) : Nat}:
  +A = L.pow2(e)
  +B = L.pow2(bias)
  +K = L.pow2(k)
  +p = Nat.mul(Nat.mul(n,A),D)
  +q = Nat.mul(C,Nat.mul(d,B))
  +r = Nat.mul(C,Nat.mul(Nat.mul(K,d),B))
  +index = Nat.add(e,k)
  +power = Equal.trans(Nat,L.pow2(floor),L.pow2(index),Nat.mul(A,K),Equal.cong(Nat,Nat,L.pow2,floor,index,Equal.sym(Nat,index,floor,exp)),Field.pow2_add(e,k))
  %Equal.sym(Nat,L.pow2(floor),Nat.mul(A,K),power) : {Nat.mul(Nat.mul(n,_),D) == r : Nat}
  Equal.trans(Nat,Nat.mul(Nat.mul(n,Nat.mul(A,K)),D),Nat.mul(p,K),r,
    Equal.sym(Nat,Nat.mul(p,K),Nat.mul(Nat.mul(n,Nat.mul(A,K)),D),left_product(n,A,D,K)),
    Equal.trans(Nat,Nat.mul(p,K),Nat.mul(q,K),r,Equal.cong(Nat,Nat,t => Nat.mul(t,K),p,q,cross),right_product(C,d,B,K)))

type Floor<-base: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool,-n: Nat,-d: Nat,-C: Nat,-D: Nat,-bias: Nat> is Type:
  Floor{q: F.W4,lost: Bool,r: Nat,den: Nat,
    balance: {Nat.add(Nat.mul(W.rank(q,base),den),r) == n : Nat},fit: N.lt(r,den),
    loss: {Bool.or(sticky,lost) == Nat.is_lt(0n,r) : Bool},
    den_pos: N.lt(0n,den),ratio: {Nat.mul(Nat.mul(n,L.pow2(4097n)),D) == Nat.mul(C,Nat.mul(den,L.pow2(bias))) : Nat},
    entry: {F.under(s,e,w,sticky) == F.norm.go(F.Norm{s,4097,q,Bool.or(sticky,lost)}) : F.F64}}

def from_residue(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+q: F.W4,+lost: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,+k: Nat,
    bal: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},dp: N.lt(0n,d),exp: {Nat.add(U32.to_nat(e),k) == 4097n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    step: {F.under(s,e,w,sticky) == F.norm.go(F.Norm{s,4097,q,Bool.or(sticky,lost)}) : F.F64},
    res: Res.Shift<W.rank(q,base),W.rank(w,base),L.pow2(k),d,r,sticky,lost>) -> Floor<base,s,e,w,sticky,n,d,C,D,bias>:
  Res.Shift{+rem,rank,fit,loss} = res
  +old = Nat.add(Nat.mul(W.rank(w,base),d),r)
  +den = Nat.mul(L.pow2(k),d)
  +value = Nat.add(Nat.mul(W.rank(q,base),den),rem)
  Floor{q,lost,rem,den,Equal.trans(Nat,value,old,n,rank,bal),fit,loss,Large.product_positive(L.pow2(k),d,Field.pow2_pos(k),dp),
    preserve(U32.to_nat(e),k,4097n,n,d,C,D,bias,exp,ratio),step}

def after_shift(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    bal: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},+dp: N.lt(0n,d),r_fit: N.lt(r,d),r_loss: {sticky == Nat.is_lt(0n,r) : Bool},
    exp: {Nat.add(U32.to_nat(e),U32.to_nat(U32.sub(4097,e))) == 4097n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    shifted: Under.Shifted<base,s,e,w,sticky>) -> Floor<base,s,e,w,sticky,n,d,C,D,bias>:
  Under.Shifted{+q,+lost,+h,rank,bound,loss,step} = shifted
  +k = U32.to_nat(U32.sub(4097,e))
  from_residue(base,s,e,w,sticky,q,lost,n,d,r,C,D,bias,k,bal,dp,exp,ratio,step,
    Res.shifted(W.rank(q,base),W.rank(w,base),L.pow2(k),d,r,h,sticky,lost,rank,bound,r_fit,dp,loss,r_loss))

def exact(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),+guard: {U32.is_lt(e,4097) == True{} : Bool},
    bal: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},dp: N.lt(0n,d),r_fit: N.lt(r,d),r_loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) -> Floor<base,s,e,w,sticky,n,d,C,D,bias>:
  +x = U32.to_nat(e)
  +low : N.lt(x,4097n) = (%L.u32_is_lt_nat(e,4097) : {_ == True{} : Bool}; guard)
  after_shift(base,s,e,w,sticky,n,d,r,C,D,bias,bal,dp,r_fit,r_loss,L.u32_sub_prefix(4097,e,4097n,N.le_of_lt(x,4097n,low),{==}),ratio,
    Under.shifted(base,s,e,w,sticky,guard,word,bp))
