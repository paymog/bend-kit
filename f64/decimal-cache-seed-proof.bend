import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-cache-chain.bend as C
import ./decimal-cache-edges.bend as E
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-cache-tail-proof.bend as Tail
import ./decimal-cache-scale-proof.bend as S
import ./decimal-cache-motion-proof.bend as M
import ./decimal-quotient-word-proof.bend as W
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-rational-scale-proof.bend as Ratio
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def push0(+a: Nat,+word: Nat) -> {W.push(word,a,0n) == Nat.mul(a,word) : Nat}:
  N.add_zero(Nat.mul(a,word))

def top_rank(+word: Nat,+a: U32) ->
    {W.rank(F.W4{a,0,0,0},word) == Nat.mul(Nat.mul(Nat.mul(U32.to_nat(a),word),word),word) : Nat}:
  +u = U32.to_nat(a)
  +x = Nat.mul(u,word)
  +y = Nat.mul(x,word)
  +f = W.push(word,u,0n)
  +g = W.push(word,f,0n)
  +h = W.push(word,g,0n)
  +t = W.push(word,x,0n)
  Equal.trans(Nat,h,Nat.mul(g,word),Nat.mul(y,word),push0(g,word),
    Equal.cong(Nat,Nat,k => Nat.mul(k,word),g,y,
      Equal.trans(Nat,g,t,y,Equal.cong(Nat,Nat,k => W.push(word,k,0n),f,x,push0(u,word)),push0(x,word))))

def spread(+u: Nat,+v: Nat,+w: Nat,+a: Nat,eq: {L.pow2(v) == w : Nat},x: {a == L.pow2(u) : Nat}) ->
    {Nat.mul(a,w) == L.pow2(Nat.add(u,v)) : Nat}:
  %Equal.sym(Nat,a,L.pow2(u),x) : {Nat.mul(_,w) == L.pow2(Nat.add(u,v)) : Nat}
  %eq : {Nat.mul(L.pow2(u),_) == L.pow2(Nat.add(u,v)) : Nat}
  Equal.sym(Nat,L.pow2(Nat.add(u,v)),Nat.mul(L.pow2(u),L.pow2(v)),Field.pow2_add(u,v))

def high_rank(+a: U32,+word: Nat,+e: Nat,+bits: Nat,+word_eq: {L.pow2(bits) == word : Nat},eq: {U32.to_nat(a) == L.pow2(e) : Nat}) ->
    {W.rank(F.W4{a,0,0,0},word) == L.pow2(Nat.add(Nat.add(Nat.add(e,bits),bits),bits)) : Nat}:
  +u = Nat.add(e,bits)
  +v = Nat.add(u,bits)
  +w = Nat.add(v,bits)
  +n = U32.to_nat(a)
  +z = Nat.mul(Nat.mul(Nat.mul(n,word),word),word)
  Equal.trans(Nat,W.rank(F.W4{a,0,0,0},word),z,L.pow2(w),top_rank(word,a),
    spread(v,bits,word,Nat.mul(Nat.mul(n,word),word),word_eq,spread(u,bits,word,Nat.mul(n,word),word_eq,spread(e,bits,word,n,word_eq,eq))))

def seed_balance(+B0: Nat,+D: Nat,+Z: Nat,+p: Nat,+f: Nat,+K: Nat,
    center: {Nat.mul(p,f) == K : Nat},den: {Z == D : Nat}) ->
    {Nat.mul(Nat.mul(p,B0),Nat.mul(f,D)) == Nat.mul(Z,Nat.mul(K,B0)) : Nat}:
  +x = Nat.mul(p,f)
  +y = Nat.mul(B0,D)
  +src = Nat.mul(Nat.mul(p,B0),Nat.mul(f,D))
  +t = Nat.mul(K,B0)
  +m = Nat.mul(K,y)
  +q = Nat.mul(D,t)
  +swap = Equal.trans(Nat,m,Nat.mul(t,D),q,Equal.sym(Nat,Nat.mul(t,D),m,N.mul_assoc(K,B0,D)),N.mul_comm(t,D))
  Equal.trans(Nat,src,Nat.mul(x,y),Nat.mul(Z,t),Ratio.pair_product(p,B0,f,D),
    Equal.trans(Nat,Nat.mul(x,y),m,Nat.mul(Z,t),Equal.cong(Nat,Nat,u => Nat.mul(u,y),x,K,center),
      Equal.trans(Nat,m,q,Nat.mul(Z,t),swap,Equal.cong(Nat,Nat,u => Nat.mul(u,t),D,Z,Equal.sym(Nat,Z,D,den)))))

def weighted(+word: Nat,+p: P.Power) -> Nat:
  Nat.mul(W.rank(B.w4(p),word),L.pow2(U32.to_nat(E.exp(p))))

def with_seed(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,+r: B.Radix<base,word>,
    exact: {E.tail_ok(p,0,0) == True{} : Bool},den: {Nat.pow(10n,i) == D : Nat},
    balance: {weighted(word,p) == K : Nat}) ->
    M.Reached<base,D,Nat.mul(K,base),i,p,0,0>:
  B.Radix{radix,cap,square,pos} = r
  +w = W.rank(B.w4(p),word)
  +e = U32.to_nat(E.exp(p))
  +x = Tail.value(base,p,0)
  +u = Nat.mul(w,base)
  +v = S.den(D,e)
  +n = S.num(Nat.mul(K,base),i)
  +rank = Equal.trans(Nat,x,Nat.add(u,0n),u,B.endpoint_rank(base,word,p,0,radix,square),N.add_zero(u))
  +eq : {Nat.mul(x,v) == n : Nat} = Equal.trans(Nat,Nat.mul(x,v),Nat.mul(u,v),n,
    Equal.cong(Nat,Nat,t => Nat.mul(t,v),x,u,rank),seed_balance(base,D,Nat.pow(10n,i),w,L.pow2(e),K,balance,den))
  +p0 = Nat.mul(x,v)
  a_le : N.le(p0,n) = (%Equal.sym(Nat,p0,n,eq) : N.le(_,n); N.le_refl(n))
  b_le : N.le(n,p0) = (%eq : N.le(_,p0); N.le_refl(p0))
  M.Reached{A.Range{a_le,b_le},exact}

def zero_row() -> {C.get(350n) == P.Power{2147483648,0,0,0,1921,True{}} : P.Power}:
  {==}

def zero_hi() -> {U32.to_nat(2147483648) == L.pow2(31n) : Nat}:
  %Equal.sym(U32,2147483648,U32.shln(1,31n),{==}) : {U32.to_nat(_) == L.pow2(31n) : Nat}
  Field.shln_one_nat(31n,{==})

def normalized_at(+word: Nat,+K: Nat,+e: Nat,+a: Nat,+sum: Nat,+hi: U32,
    rank: {W.rank(F.W4{hi,0,0,0},word) == L.pow2(a) : Nat},
    index: {Nat.add(a,e) == sum : Nat},key: {L.pow2(sum) == K : Nat}) ->
    {Nat.mul(W.rank(F.W4{hi,0,0,0},word),L.pow2(e)) == K : Nat}:
  +v = W.rank(F.W4{hi,0,0,0},word)
  +p = L.pow2(a)
  +q = L.pow2(e)
  +prod = Nat.mul(p,q)
  Equal.trans(Nat,Nat.mul(v,q),prod,K,Equal.cong(Nat,Nat,t => Nat.mul(t,q),v,p,rank),
    Equal.trans(Nat,prod,L.pow2(Nat.add(a,e)),K,Equal.sym(Nat,L.pow2(Nat.add(a,e)),prod,Field.pow2_add(a,e)),
      Equal.trans(Nat,L.pow2(Nat.add(a,e)),L.pow2(sum),K,Equal.cong(Nat,Nat,L.pow2,Nat.add(a,e),sum,index),key)))

def rank_index() -> Nat:
  Nat.add(Nat.add(Nat.add(31n,32n),32n),32n)

def seed_index() -> {Nat.add(rank_index(),U32.to_nat(1921)) == 2048n : Nat}:
  {==}

def normalized_power(+word: Nat,+K: Nat,+e: U32,+hi: U32,+rank: Nat,+sum: Nat,
    value: {W.rank(F.W4{hi,0,0,0},word) == L.pow2(rank) : Nat},
    index: {Nat.add(rank,U32.to_nat(e)) == sum : Nat},key: {L.pow2(sum) == K : Nat}) ->
    {weighted(word,P.Power{hi,0,0,0,e,True{}}) == K : Nat}:
  normalized_at(word,K,U32.to_nat(e),rank,sum,hi,value,index,key)

def native_rank(+word: Nat,+hi: U32,word_eq: {L.pow2(32n) == word : Nat},hi_eq: {U32.to_nat(hi) == L.pow2(31n) : Nat}) ->
    {W.rank(F.W4{hi,0,0,0},word) == L.pow2(Nat.add(Nat.add(Nat.add(31n,32n),32n),32n)) : Nat}:
  high_rank(hi,word,31n,32n,word_eq,hi_eq)

def normalized(+word: Nat,+K: Nat,word_eq: {L.pow2(32n) == word : Nat},key: {L.pow2(2048n) == K : Nat}) -> {weighted(word,C.get(350n)) == K : Nat}:
  +h = U32.shln(1,31n)
  +row : P.Power = P.Power{h,0,0,0,1921,True{}}
  +native : {C.get(350n) == row : P.Power} = {==}
  +eq = Equal.cong(P.Power,Nat,p => weighted(word,p),C.get(350n),row,native)
  Equal.trans(Nat,weighted(word,C.get(350n)),weighted(word,row),K,eq,
    normalized_power(word,K,1921,h,Nat.add(Nat.add(Nat.add(31n,32n),32n),32n),2048n,
      native_rank(word,h,word_eq,Field.shln_one_nat(31n,{==})),seed_index(),key))

def zero_tail() -> {E.tail_ok(C.get(350n),0,0) == True{} : Bool}:
  {==}

def at(+base: Nat,+word: Nat,+D: Nat,+K: Nat,+r: B.Radix<base,word>,
    den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat}) ->
    M.Reached<base,D,Nat.mul(K,base),350n,C.get(350n),0,0>:
  B.Radix{radix,word_eq,square,pos} = r
  with_seed(base,word,D,K,350n,C.get(350n),r,zero_tail(),den,normalized(word,K,word_eq,key))
