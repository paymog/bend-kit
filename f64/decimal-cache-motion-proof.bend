import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-edge-check-proof.bend as Check
import ./decimal-cache-tail-proof.bend as Tail
import ./decimal-cache-scale-proof.bend as S
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-cache-chain.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Lower(+p: P.Power,+q: P.Power,+l: U32,+lo: U32,+m: U32,+v: U32) -> Bool:
  E.le(E.endpoint(q,lo),m,E.endpoint(p,l),v)

def Upper(+p: P.Power,+q: P.Power,+h: U32,+hi: U32,+m: U32,+v: U32) -> Bool:
  E.le(E.endpoint(p,h),v,E.endpoint(q,hi),m)

type Evidence<-base: Nat,-p: P.Power,-q: P.Power,-l: U32,-h: U32,-lo: U32,-hi: U32,-m: U32,-v: U32> is Data:
  Evidence{lo_bound: N.le(Nat.mul(Tail.value(base,q,lo),U32.to_nat(m)),Nat.mul(Tail.value(base,p,l),U32.to_nat(v))),
    hi_bound: N.le(Nat.mul(Tail.value(base,p,h),U32.to_nat(v)),Nat.mul(Tail.value(base,q,hi),U32.to_nat(m)))}

def evidence(+base: Nat,+word: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+m: U32,+v: U32,
    +r: B.Radix<base,word>,+m_ok: N.le(U32.to_nat(m),base),+v_ok: N.le(U32.to_nat(v),base),
    tests: {Lower(p,q,l,lo,m,v) == True{} : Bool} & {Upper(p,q,h,hi,m,v) == True{} : Bool}) -> Evidence<base,p,q,l,h,lo,hi,m,v>:
  (lower,upper) = tests
  +ll = E.endpoint(p,l)
  +lh = E.endpoint(p,h)
  +rl = E.endpoint(q,lo)
  +rh = E.endpoint(q,hi)
  Evidence{B.cmp_le(base,word,rl,m,ll,v,r,m_ok,v_ok,B.endpoint_fit(base,word,q,lo,r),B.endpoint_fit(base,word,p,l,r),lower),
    B.cmp_le(base,word,lh,v,rh,m,r,v_ok,m_ok,B.endpoint_fit(base,word,p,h,r),B.endpoint_fit(base,word,q,hi,r),upper)}

def ten_fit(+base: Nat,r: {L.pow2(16n) == base : Nat}) -> N.le(U32.to_nat(10),base):
  N.le_trans(10n,L.pow2(4n),base,{==},Check.factor_fit(base,L.pow2(4n),4n,16n,{==},r,{==}))

def Region(+base: Nat,+d: Nat,+n: Nat,+idx: Nat,+p: P.Power,+l: U32,+h: U32) -> Type:
  A.Range<S.den(d,U32.to_nat(E.exp(p))),S.num(n,idx),Tail.value(base,p,l),Tail.value(base,p,h)>

def apply_up(+base: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    shift: {Nat.add(U32.to_nat(E.exp(p)),U32.to_nat(k)) == U32.to_nat(E.exp(q)) : Nat},
    +factor: {U32.to_nat(U32.shln(1,U32.to_nat(k))) == L.pow2(U32.to_nat(k)) : Nat},
    edge: Evidence<base,p,q,l,h,lo,hi,U32.shln(1,U32.to_nat(k)),10>,old: Region(base,d,n,i,p,l,h)) -> Region(base,d,n,1n+i,q,lo,hi):
  Evidence{down,up} = edge
  +a = Tail.value(base,p,l)
  +b = Tail.value(base,p,h)
  +c = Tail.value(base,q,lo)
  +f = Tail.value(base,q,hi)
  +k0 = U32.to_nat(k)
  +m = L.pow2(k0)
  S.up(d,n,i,U32.to_nat(E.exp(p)),U32.to_nat(E.exp(q)),k0,a,b,c,f,shift,
    (%factor : N.le(Nat.mul(c,_),Nat.mul(a,10n)); down),(%factor : N.le(Nat.mul(b,10n),Nat.mul(f,_)); up),old)

def apply_down(+base: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    shift: {Nat.add(U32.to_nat(E.exp(q)),U32.to_nat(k)) == U32.to_nat(E.exp(p)) : Nat},
    +factor: {U32.to_nat(U32.shln(1,U32.to_nat(k))) == L.pow2(U32.to_nat(k)) : Nat},
    edge: Evidence<base,p,q,l,h,lo,hi,10,U32.shln(1,U32.to_nat(k))>,old: Region(base,d,n,1n+i,p,l,h)) -> Region(base,d,n,i,q,lo,hi):
  Evidence{down,up} = edge
  +a = Tail.value(base,p,l)
  +b = Tail.value(base,p,h)
  +c = Tail.value(base,q,lo)
  +f = Tail.value(base,q,hi)
  +k0 = U32.to_nat(k)
  S.down(d,n,i,U32.to_nat(E.exp(p)),U32.to_nat(E.exp(q)),k0,a,b,c,f,shift,
    (%factor : N.le(Nat.mul(c,10n),Nat.mul(a,_)); down),(%factor : N.le(Nat.mul(b,_),Nat.mul(f,10n)); up),old)

def Checks(+s: Bool,+t: Bool,+a: Bool,+b: Bool) -> Type:
  {s == True{} : Bool} & ({t == True{} : Bool} & {Bool.and(a,b) == True{} : Bool})

def expose(+s: Bool,+t: Bool,+a: Bool,+b: Bool,pair: {s == True{} : Bool} & {Bool.and(t,Bool.and(a,b)) == True{} : Bool}) ->
    Checks(s,t,a,b):
  (shift,other) = pair
  (shift,Check.both(t,Bool.and(a,b),other))

def checks(+s: Bool,+t: Bool,+a: Bool,+b: Bool,proof: {Bool.and(s,Bool.and(t,Bool.and(a,b))) == True{} : Bool}) -> Checks(s,t,a,b):
  expose(s,t,a,b,Check.both(s,Bool.and(t,Bool.and(a,b)),proof))

type Reached<-base: Nat,-d: Nat,-n: Nat,-idx: Nat,-p: P.Power,-l: U32,-h: U32> is Type:
  Reached{region: Region(base,d,n,idx,p,l,h),tail: {E.tail_ok(p,l,h) == True{} : Bool}}

def step_up(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    +r: B.Radix<base,word>,tail: {E.tail_ok(q,lo,hi) == True{} : Bool},scope: Check.Step<base,p,q,k>,
    proof: {Bool.and(Lower(p,q,l,lo,U32.shln(1,U32.to_nat(k)),10),Upper(p,q,h,hi,U32.shln(1,U32.to_nat(k)),10)) == True{} : Bool},
    old: Region(base,d,n,i,p,l,h)) -> Reached<base,d,n,1n+i,q,lo,hi>:
  B.Radix{radix,cap,square,pos} = r
  Check.Step{exp,factor,fit} = scope
  +m = U32.shln(1,U32.to_nat(k))
  Reached{apply_up(base,d,n,i,p,q,l,h,lo,hi,k,exp,factor,
    evidence(base,word,p,q,l,h,lo,hi,m,10,r,fit,ten_fit(base,radix),
      Check.both(Lower(p,q,l,lo,m,10),Upper(p,q,h,hi,m,10),proof)),old),tail}

def step_down(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    +r: B.Radix<base,word>,tail: {E.tail_ok(q,lo,hi) == True{} : Bool},scope: Check.Step<base,q,p,k>,
    proof: {Bool.and(Lower(p,q,l,lo,10,U32.shln(1,U32.to_nat(k))),Upper(p,q,h,hi,10,U32.shln(1,U32.to_nat(k)))) == True{} : Bool},
    old: Region(base,d,n,1n+i,p,l,h)) -> Reached<base,d,n,i,q,lo,hi>:
  B.Radix{radix,cap,square,pos} = r
  Check.Step{exp,factor,fit} = scope
  +m = U32.shln(1,U32.to_nat(k))
  Reached{apply_down(base,d,n,i,p,q,l,h,lo,hi,k,exp,factor,
    evidence(base,word,p,q,l,h,lo,hi,10,m,r,ten_fit(base,radix),fit,
      Check.both(Lower(p,q,l,lo,10,m),Upper(p,q,h,hi,10,m),proof)),old),tail}

def up_checked(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    +r: B.Radix<base,word>,old: Region(base,d,n,i,p,l,h),
    proof: Checks(E.shift_ok(p,q,k),E.tail_ok(q,lo,hi),Lower(p,q,l,lo,U32.shln(1,U32.to_nat(k)),10),Upper(p,q,h,hi,U32.shln(1,U32.to_nat(k)),10))) ->
    Reached<base,d,n,1n+i,q,lo,hi>:
  (guard,(tail,edges)) = proof
  step_up(base,word,d,n,i,p,q,l,h,lo,hi,k,r,tail,Check.step(base,word,p,q,k,r,guard),edges,old)

def down_checked(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+p: P.Power,+q: P.Power,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    +r: B.Radix<base,word>,old: Region(base,d,n,1n+i,p,l,h),
    proof: Checks(E.shift_ok(q,p,k),E.tail_ok(q,lo,hi),Lower(p,q,l,lo,10,U32.shln(1,U32.to_nat(k))),Upper(p,q,h,hi,10,U32.shln(1,U32.to_nat(k))))) ->
    Reached<base,d,n,i,q,lo,hi>:
  (guard,(tail,edges)) = proof
  step_down(base,word,d,n,i,p,q,l,h,lo,hi,k,r,tail,Check.step(base,word,q,p,k,r,guard),edges,old)

def up(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    r: B.Radix<base,word>,old: Region(base,d,n,i,C.get(i),l,h),proof: {C.edge(True{},i,l,h,lo,hi,k) == True{} : Bool}) ->
    Reached<base,d,n,1n+i,C.get(1n+i),lo,hi>:
  +p = C.get(i)
  +q = C.get(1n+i)
  +m = U32.shln(1,U32.to_nat(k))
  up_checked(base,word,d,n,i,p,q,l,h,lo,hi,k,r,old,
    checks(E.shift_ok(p,q,k),E.tail_ok(q,lo,hi),Lower(p,q,l,lo,m,10),Upper(p,q,h,hi,m,10),proof))

def down(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+l: U32,+h: U32,+lo: U32,+hi: U32,+k: U32,
    r: B.Radix<base,word>,old: Region(base,d,n,1n+i,C.get(1n+i),l,h),proof: {C.edge(False{},1n+i,l,h,lo,hi,k) == True{} : Bool}) ->
    Reached<base,d,n,i,C.get(i),lo,hi>:
  +p = C.get(1n+i)
  +q = C.get(i)
  +m = U32.shln(1,U32.to_nat(k))
  down_checked(base,word,d,n,i,p,q,l,h,lo,hi,k,r,old,
    checks(E.shift_ok(q,p,k),E.tail_ok(q,lo,hi),Lower(p,q,l,lo,10,m),Upper(p,q,h,hi,10,m),proof))
