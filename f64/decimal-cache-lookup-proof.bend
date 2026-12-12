import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-chain.bend as C
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-seed-proof.bend as Seed
import ./decimal-cache-walk-proof.bend as Walk
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-cache-scale-proof.bend as S
import ./decimal-cache-tail-proof.bend as Tail
import ./decimal-cache-narrow-proof.bend as Cell
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Enclosure(+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power) -> Type:
  Cell.TableCell<W.rank(B.w4(p),word),S.den(D,U32.to_nat(E.exp(p))),S.num(K,i),E.exact(p)>

def narrow_at(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,+l: U32,+h: U32,
    r: B.Radix<base,word>,pos: N.lt(0n,D),cert: M.Reached<base,D,Nat.mul(K,base),i,p,l,h>) -> Enclosure(word,D,K,i,p):
  M.Reached{region,tail} = cert
  +e = U32.to_nat(E.exp(p))
  +d = S.den(D,e)
  +num = S.num(K,i)
  +v = Nat.pow(10n,i)
  Tail.narrowed(base,word,p,l,h,d,num,r,Large.product_positive(L.pow2(e),D,Field.pow2_pos(e),pos),tail,
    (%Equal.sym(Nat,Nat.mul(num,base),S.num(Nat.mul(K,base),i),N.mul_assoc(v,K,base)) : A.Range<d,_,Tail.value(base,p,l),Tail.value(base,p,h)>;
      region))

def narrow(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,r: B.Radix<base,word>,pos: N.lt(0n,D),
    at: Walk.At<base,D,Nat.mul(K,base),i>) -> Enclosure(word,D,K,i,C.get(i)):
  Walk.At{+l,+h,cert} = at
  narrow_at(base,word,D,K,i,C.get(i),l,h,r,pos,cert)

def below_index(+i: Nat,+center: Nat,le: N.le(i,center)) -> {Nat.sub(center,Nat.sub(center,i)) == i : Nat}:
  +k = Nat.sub(center,i)
  +sum = Equal.trans(Nat,Nat.add(i,k),Nat.add(k,i),center,N.add_comm(i,k),N.sub_add_cancel(center,i,le))
  %sum : {Nat.sub(_,k) == i : Nat}
  N.add_sub_cancel(i,k)

def choose(low: Bool,+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,+r: B.Radix<base,word>,
    high: N.le(i,700n),split: {Nat.is_lt(i,350n) == low : Bool},
    up: C.Chain<True{},350n,0,0,350n>,down: C.Chain<False{},350n,0,0,350n>,seed: M.Reached<base,D,Nat.mul(K,base),350n,C.get(350n),0,0>) ->
    Walk.At<base,D,Nat.mul(K,base),i>:
  match low:
    case True{}:
      +k = Nat.sub(350n,i)
      +fit = N.sub_le(350n,i)
      %below_index(i,350n,N.le_of_lt(i,350n,split)) : Walk.At<base,D,Nat.mul(K,base),_>
      Walk.down(k,350n,base,word,D,Nat.mul(K,base),0,0,350n,r,down,seed,fit,N.sub_le(350n,i))
    case False{}:
      +k = Nat.sub(i,350n)
      %N.sub_add_cancel(i,350n,N.le_of_not_lt(i,350n,split)) : Walk.At<base,D,Nat.mul(K,base),_>
      Walk.up(k,base,word,D,Nat.mul(K,base),350n,0,0,350n,r,up,seed,N.sub_le_sub_right(i,700n,high,350n))

def with_rows(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+idx: U32,+r: B.Radix<base,word>,
    den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},pos: N.lt(0n,D),fit: N.le(U32.to_nat(idx),700n),
    up: C.Chain<True{},350n,0,0,350n>,down: C.Chain<False{},350n,0,0,350n>) -> Enclosure(word,D,K,U32.to_nat(idx),P.get(idx)):
  +i = U32.to_nat(idx)
  %L.u32_from_to_nat(idx) : Enclosure(word,D,K,i,P.get(_))
  narrow(base,word,D,K,i,r,pos,choose(Nat.is_lt(i,350n),base,word,D,K,i,r,fit,{==},up,down,Seed.at(base,word,D,K,r,den,key)))
