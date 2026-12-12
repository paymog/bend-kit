import Base
import ./powers.bend as P
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-lookup-proof.bend as Cache
import ./decimal-cache-up-rows-proof.bend as Up
import ./decimal-cache-down-rows-proof.bend as Down
import ./decimal-cache-chain.bend as C
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-range-proof.bend as Range
import ./decimal-cache-seed-proof.bend as Seed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def verified(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+idx: U32,+r: B.Radix<base,word>,
    den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},+pos: N.lt(0n,D),fit: N.le(U32.to_nat(idx),700n)) ->
    Cache.Verified(word,D,K,U32.to_nat(idx),P.get(idx)):
  +i = U32.to_nat(idx)
  %L.u32_from_to_nat(idx) : Cache.Verified(word,D,K,i,P.get(_))
  Range.choose(Nat.is_le(i,350n),Cache.Verified(word,D,K,i,C.get(i)),
    M.Reached<base,D,Nat.mul(K,base),350n,C.get(350n),0,0>,i,350n,{==},Seed.at(base,word,D,K,r,den,key),
    lower => state => Down.lookup(base,word,D,K,i,r,pos,lower,state),
    higher => state => Up.lookup(base,word,D,K,i,r,pos,N.le_of_lt(350n,i,higher),fit,state))

def exact(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+idx: U32,r: B.Radix<base,word>,
    den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},pos: N.lt(0n,D),fit: N.le(U32.to_nat(idx),700n)) ->
    Cache.Enclosure(word,D,K,U32.to_nat(idx),P.get(idx)):
  Cache.enclosure(word,D,K,U32.to_nat(idx),P.get(idx),verified(base,word,D,K,idx,r,den,key,pos,fit))
