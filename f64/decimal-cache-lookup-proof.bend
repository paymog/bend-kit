import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-chain.bend as C
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-edge-check-proof.bend as Check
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

def Verified(+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power) -> Type:
  Enclosure(word,D,K,i,p) & {E.leading(p) == True{} : Bool}

def enclosure(+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,proof: Verified(word,D,K,i,p)) -> Enclosure(word,D,K,i,p):
  (cell,leading) = proof
  cell

def narrow_checked(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,+l: U32,+h: U32,
    r: B.Radix<base,word>,pos: N.lt(0n,D),region: M.Region(base,D,Nat.mul(K,base),i,p,l,h),
    flags: {E.leading(p) == True{} : Bool} & {E.bits_ok(p,l,h) == True{} : Bool}) -> Verified(word,D,K,i,p):
  (leading,bits) = flags
  +e = U32.to_nat(E.exp(p))
  +d = S.den(D,e)
  +num = S.num(K,i)
  +v = Nat.pow(10n,i)
  (Tail.narrowed(base,word,p,l,h,d,num,r,Large.product_positive(L.pow2(e),D,Field.pow2_pos(e),pos),bits,
    (%Equal.sym(Nat,Nat.mul(num,base),S.num(Nat.mul(K,base),i),N.mul_assoc(v,K,base)) : A.Range<d,_,Tail.value(base,p,l),Tail.value(base,p,h)>;
      region)),leading)

def narrow_at(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,+l: U32,+h: U32,
    r: B.Radix<base,word>,pos: N.lt(0n,D),cert: M.Reached<base,D,Nat.mul(K,base),i,p,l,h>) -> Verified(word,D,K,i,p):
  M.Reached{region,tail} = cert
  narrow_checked(base,word,D,K,i,p,l,h,r,pos,region,Check.both(E.leading(p),E.bits_ok(p,l,h),tail))

def narrow(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,r: B.Radix<base,word>,pos: N.lt(0n,D),
    at: Walk.At<base,D,Nat.mul(K,base),i>) -> Verified(word,D,K,i,C.get(i)):
  Walk.At{+l,+h,cert} = at
  narrow_at(base,word,D,K,i,C.get(i),l,h,r,pos,cert)

def below_index(+i: Nat,+center: Nat,le: N.le(i,center)) -> {Nat.sub(center,Nat.sub(center,i)) == i : Nat}:
  +k = Nat.sub(center,i)
  +sum = Equal.trans(Nat,Nat.add(i,k),Nat.add(k,i),center,N.add_comm(i,k),N.sub_add_cancel(center,i,le))
  %sum : {Nat.sub(_,k) == i : Nat}
  N.add_sub_cancel(i,k)

