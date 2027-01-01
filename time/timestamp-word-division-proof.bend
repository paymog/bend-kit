import Base
import ../int/word-model.bend as M
import ../int/div-core-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def unique(+n: Nat,+a: Word(n),+b: Word(n),+q: Word(n),+r: Word(n),+x: Nat,+u: Nat,+v: Nat,+d: Nat,
  +ea: {Word.to_nat(n,a) == x : Nat},+eb: {Word.to_nat(n,b) == d : Nat},eq: {Word.to_nat(n,q) == u : Nat},er: {Word.to_nat(n,r) == v : Nat},
  +hp: N.lt(0n,d),+hr: N.lt(v,d),+ex: {Nat.add(Nat.mul(u,d),v) == x : Nat},pair: Word(n) & Word(n),
  pf: D.div_spec(n,n,a,b,pair)) -> {pair == (q,r) : Word(n) & Word(n)}:
  (+cq,+cr) = pair
  (+repr,+lim) = pf
  +an = Word.to_nat(n,a)
  +bn = Word.to_nat(n,b)
  +qn = Word.to_nat(n,cq)
  +rn = Word.to_nat(n,cr)
  +bpos : N.lt(0n,bn) = (%Equal.sym(Nat,bn,d,eb) : N.lt(0n,_); hp)
  +p1 = L.div_unique(bn,qn,rn,an,bpos,lim,repr)
  +p2 = L.mod_unique(qn,rn,an,bn,lim,repr)
  +dq = Nat.div(x,d)
  +dr = Nat.mod(x,d)
  +qv : {qn == dq : Nat} = (%ea : {qn == Nat.div(_,d) : Nat}; %eb : {qn == Nat.div(an,_) : Nat}; p1)
  +rv : {rn == dr : Nat} = (%ea : {rn == Nat.mod(_,d) : Nat}; %eb : {rn == Nat.mod(an,_) : Nat}; p2)
  +uq = Equal.trans(Nat,qn,dq,Word.to_nat(n,q),qv,
    Equal.sym(Nat,Word.to_nat(n,q),dq,Equal.trans(Nat,Word.to_nat(n,q),u,dq,eq,L.div_unique(d,u,v,x,hp,hr,ex))))
  +ur = Equal.trans(Nat,rn,dr,Word.to_nat(n,r),rv,
    Equal.sym(Nat,Word.to_nat(n,r),dr,Equal.trans(Nat,Word.to_nat(n,r),v,dr,er,L.mod_unique(u,v,x,d,hr,ex))))
  Equal.trans(Word(n) & Word(n),(cq,cr),(q,cr),(q,r),
    Equal.cong(Word(n),Word(n) & Word(n),w => (w,cr),cq,q,L.word_to_nat_inj(n,cq,q,uq)),
    Equal.cong(Word(n),Word(n) & Word(n),w => (q,w),cr,r,L.word_to_nat_inj(n,cr,r,ur)))

def packed(+n: Nat,+a: Word(n),+b: Word(n),+q: Word(n),+r: Word(n),+x: Nat,+u: Nat,+v: Nat,+d: Nat,
  ea: {Word.to_nat(n,a) == x : Nat},+eb: {Word.to_nat(n,b) == d : Nat},eq: {Word.to_nat(n,q) == u : Nat},er: {Word.to_nat(n,r) == v : Nat},
  +hp: N.lt(0n,d),hr: N.lt(v,d),ex: {Nat.add(Nat.mul(u,d),v) == x : Nat}) ->
  {M.Int.udivmod.go(n,a,n,b) == (q,r) : Word(n) & Word(n)}:
  +bpos : N.lt(0n,Word.to_nat(n,b)) = (%Equal.sym(Nat,Word.to_nat(n,b),d,eb) : N.lt(0n,_); hp)
  unique(n,a,b,q,r,x,u,v,d,ea,eb,eq,er,hp,hr,ex,M.Int.udivmod.go(n,a,n,b),D.div_word(n,n,a,b,bpos))

def signed(+n: Nat,+a: Word(n),+b: Word(n),+aa: Word(n),+q: Word(n),+r: Word(n),+neg: Bool,
  zn: {M.Int.is_zero(n,b) == False{} : Bool},sgn: {M.Int.msb(n,a) == neg : Bool},+den: {M.Int.msb(n,b) == False{} : Bool},
  abs: {M.Int.abs(n,a) == aa : Word(n)},p: {M.Int.udivmod.go(n,aa,n,b) == (q,r) : Word(n) & Word(n)}) ->
  {M.Int.divmod(n,True{},a,b) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}:
  %Equal.sym(Bool,M.Int.is_zero(n,b),False{},zn) : {M.Int.divmod.if(_,True{},n,a,b) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Word(n),M.Int.abs(n,a),aa,abs) :
    {M.Int.sdivmod.fix(n,M.Int.msb(n,a),M.Int.msb(n,b),M.Int.udivmod.go(n,_,n,M.Int.abs(n,b))) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Bool,M.Int.msb(n,b),False{},den) :
    {M.Int.sdivmod.fix(n,M.Int.msb(n,a),_,M.Int.udivmod.go(n,aa,n,M.Int.neg_if(n,_,b))) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Bool,M.Int.msb(n,a),neg,sgn) :
    {M.Int.sdivmod.fix(n,_,False{},M.Int.udivmod.go(n,aa,n,b)) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Word(n) & Word(n),M.Int.udivmod.go(n,aa,n,b),(q,r),p) :
    {M.Int.sdivmod.fix(n,neg,False{},_) == (M.Int.neg_if(n,Bool.xor(neg,False{}),q),M.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  {==}
