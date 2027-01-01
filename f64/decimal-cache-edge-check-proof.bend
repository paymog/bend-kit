import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-edge-proof.bend as B
import ./decimal-reader-align-proof.bend as Align
import ../bytes/append-proof.bend as U
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def both(a: Bool,b: Bool,proof: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==},proof)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool},T.false_true(proof))

def nat_le(+a: U32,+b: U32,proof: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  proof

def word_step(+a: U32,+b: U32,+k: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    eq: {U32.is_eq(U32.add(a,k),b) == True{} : Bool},before: N.le(U32.to_nat(a),4096n),size: N.le(U32.to_nat(k),4n)) ->
    {Nat.add(U32.to_nat(a),U32.to_nat(k)) == U32.to_nat(b) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(k)
  +u = U32.add(a,k)
  +p = Nat.add(x,y)
  +le = N.le_trans(p,Nat.add(4096n,y),4100n,N.add_le_add_right(x,4096n,y,before),N.add_le_add_left(y,4n,4096n,size))
  +lit : N.lt(4100n,cap) = (%word : N.lt(4100n,_); L.u32_to_nat_lt(4100))
  +fit = N.lt_of_le_of_lt(p,4100n,cap,le,lit)
  Equal.trans(Nat,p,U32.to_nat(u),U32.to_nat(b),
    Equal.sym(Nat,U32.to_nat(u),p,Align.add_width(a,k,x,y,cap,word,{==},{==},fit)),
    Equal.cong(U32,Nat,U32.to_nat,u,b,U.u32_eq_true(u,b,eq)))

type Step<-base: Nat,-p: P.Power,-q: P.Power,-k: U32> is Data:
  Step{exp: {Nat.add(U32.to_nat(E.exp(p)),U32.to_nat(k)) == U32.to_nat(E.exp(q)) : Nat},
    factor: {U32.to_nat(U32.shln(1,U32.to_nat(k))) == L.pow2(U32.to_nat(k)) : Nat},
    small: N.le(U32.to_nat(U32.shln(1,U32.to_nat(k))),base)}

def factor_fit(+base: Nat,+m: Nat,+s: Nat,+j: Nat,eq: {m == L.pow2(s) : Nat},radix: {L.pow2(j) == base : Nat},span: N.lt(s,j)) ->
    N.le(m,base):
  %Equal.sym(Nat,m,L.pow2(s),eq) : N.le(_,base)
  %radix : N.le(L.pow2(s),_)
  N.le_of_lt(L.pow2(s),L.pow2(j),Field.pow2_lt(s,j,span))

def step_at(+base: Nat,+cap: Nat,+p: P.Power,+q: P.Power,+k: U32,
    radix: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    eq: {U32.is_eq(U32.add(E.exp(p),k),E.exp(q)) == True{} : Bool},before: N.le(U32.to_nat(E.exp(p)),4096n),+size: N.le(U32.to_nat(k),4n)) -> Step<base,p,q,k>:
  +s = U32.to_nat(k)
  +m = U32.to_nat(U32.shln(1,s))
  +span : N.lt(s,16n) = N.lt_of_le_of_lt(s,4n,16n,size,{==})
  +pw : {m == L.pow2(s) : Nat} = Field.shln_one_nat(s,N.lt_trans(s,16n,32n,span,{==}))
  fit = factor_fit(base,m,s,16n,pw,radix,span)
  Step{word_step(E.exp(p),E.exp(q),k,cap,word,eq,before,size),pw,fit}

def step_bounds(+p: P.Power,+k: U32,checks: {U32.is_le(E.exp(p),4096) == True{} : Bool} & {U32.is_le(k,4) == True{} : Bool}) ->
    N.le(U32.to_nat(E.exp(p)),4096n) & N.le(U32.to_nat(k),4n):
  (a,b) = checks
  (nat_le(E.exp(p),4096,a),nat_le(k,4,b))

def step_flags(+p: P.Power,+q: P.Power,+k: U32,
    test: {U32.is_eq(U32.add(E.exp(p),k),E.exp(q)) == True{} : Bool} & {Bool.and(U32.is_le(E.exp(p),4096),U32.is_le(k,4)) == True{} : Bool}) ->
    {U32.is_eq(U32.add(E.exp(p),k),E.exp(q)) == True{} : Bool} & (N.le(U32.to_nat(E.exp(p)),4096n) & N.le(U32.to_nat(k),4n)):
  (eq,checks) = test
  (eq,step_bounds(p,k,both(U32.is_le(E.exp(p),4096),U32.is_le(k,4),checks)))

def decode(+base: Nat,+cap: Nat,+p: P.Power,+q: P.Power,+k: U32,
    radix: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    proof: {U32.is_eq(U32.add(E.exp(p),k),E.exp(q)) == True{} : Bool} & (N.le(U32.to_nat(E.exp(p)),4096n) & N.le(U32.to_nat(k),4n))) -> Step<base,p,q,k>:
  (eq,(before,size)) = proof
  step_at(base,cap,p,q,k,radix,word,eq,before,size)

def step(+base: Nat,+cap: Nat,+p: P.Power,+q: P.Power,+k: U32,r: B.Radix<base,cap>,proof: {E.shift_ok(p,q,k) == True{} : Bool}) -> Step<base,p,q,k>:
  B.Radix{radix,word,square,pos} = r
  decode(base,cap,p,q,k,radix,word,
    step_flags(p,q,k,both(U32.is_eq(U32.add(E.exp(p),k),E.exp(q)),Bool.and(U32.is_le(E.exp(p),4096),U32.is_le(k,4)),proof)))
