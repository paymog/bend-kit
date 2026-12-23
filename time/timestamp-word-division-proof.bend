import Base
import ../int/word-model.bend as Source
import ../int/div-core-proof.bend as D
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def final_step(+m: Nat,+q: Word(m),+n: Nat,+s: Word(n),+b: Word(n),g: Bool) ->
  {I.Int.udivmod.fin(m,q,n,s,b,g) == Source.Int.udivmod.fin(m,q,n,s,b,g) : Word(1n+m) & Word(n)}:
  match g:
    case False{}: {==}
    case True{}: {==}

def shift_step(+m: Nat,+q: Word(m),+n: Nat,+b: Word(n),ts: Bool & Word(n)) ->
  {I.Int.udivmod.shl(m,q,n,b,ts) == Source.Int.udivmod.shl(m,q,n,b,ts) : Word(1n+m) & Word(n)}:
  (c,+s) = ts
  final_step(m,q,n,s,b,Bool.or(c,Cmp.is_ge(Word.cmp(n,s,b))))

def step(+m: Nat,+n: Nat,+a: Bool,+b: Word(n),qr: Word(m) & Word(n)) ->
  {I.Int.udivmod.rec(m,a,n,b,qr) == Source.Int.udivmod.rec(m,a,n,b,qr) : Word(1n+m) & Word(n)}:
  (q,r) = qr
  shift_step(m,q,n,b,Word.shl.out(n,a,r))

def same(m: Nat,+n: Nat,+a: Word(m),+b: Word(n)) ->
  {I.Int.udivmod.go(m,a,n,b) == Source.Int.udivmod.go(m,a,n,b) : Word(m) & Word(n)}:
  match m a:
    case 0n WNil{}: {==}
    case 1n+ +k WCon{+c,+w}:
      x = I.Int.udivmod.go(k,w,n,b)
      y = Source.Int.udivmod.go(k,w,n,b)
      Equal.trans(Word(1n+k) & Word(n),I.Int.udivmod.rec(k,c,n,b,x),I.Int.udivmod.rec(k,c,n,b,y),Source.Int.udivmod.rec(k,c,n,b,y),
        Equal.cong(Word(k) & Word(n),Word(1n+k) & Word(n),z => I.Int.udivmod.rec(k,c,n,b,z),I.Int.udivmod.go(k,w,n,b),Source.Int.udivmod.go(k,w,n,b),same(k,n,w,b)),
        step(k,n,c,b,Source.Int.udivmod.go(k,w,n,b)))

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
  {I.Int.udivmod.go(n,a,n,b) == (q,r) : Word(n) & Word(n)}:
  +bpos : N.lt(0n,Word.to_nat(n,b)) = (%Equal.sym(Nat,Word.to_nat(n,b),d,eb) : N.lt(0n,_); hp)
  %Equal.sym(Word(n) & Word(n),I.Int.udivmod.go(n,a,n,b),Source.Int.udivmod.go(n,a,n,b),same(n,n,a,b)) : {_ == (q,r) : Word(n) & Word(n)}
  unique(n,a,b,q,r,x,u,v,d,ea,eb,eq,er,hp,hr,ex,Source.Int.udivmod.go(n,a,n,b),D.div_word(n,n,a,b,bpos))

def signed(+n: Nat,+a: Word(n),+b: Word(n),+aa: Word(n),+q: Word(n),+r: Word(n),+neg: Bool,
  zn: {I.Int.is_zero(n,b) == False{} : Bool},sgn: {I.Int.msb(n,a) == neg : Bool},+den: {I.Int.msb(n,b) == False{} : Bool},
  abs: {I.Int.abs(n,a) == aa : Word(n)},p: {I.Int.udivmod.go(n,aa,n,b) == (q,r) : Word(n) & Word(n)}) ->
  {I.Int.divmod(n,True{},a,b) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}:
  %Equal.sym(Bool,I.Int.is_zero(n,b),False{},zn) : {I.Int.divmod.if(_,True{},n,a,b) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Word(n),I.Int.abs(n,a),aa,abs) :
    {I.Int.sdivmod.fix(n,I.Int.msb(n,a),I.Int.msb(n,b),I.Int.udivmod.go(n,_,n,I.Int.abs(n,b))) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Bool,I.Int.msb(n,b),False{},den) :
    {I.Int.sdivmod.fix(n,I.Int.msb(n,a),_,I.Int.udivmod.go(n,aa,n,I.Int.neg_if(n,_,b))) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Bool,I.Int.msb(n,a),neg,sgn) :
    {I.Int.sdivmod.fix(n,_,False{},I.Int.udivmod.go(n,aa,n,b)) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  %Equal.sym(Word(n) & Word(n),I.Int.udivmod.go(n,aa,n,b),(q,r),p) :
    {I.Int.sdivmod.fix(n,neg,False{},_) == (I.Int.neg_if(n,Bool.xor(neg,False{}),q),I.Int.neg_if(n,neg,r)) : Word(n) & Word(n)}
  {==}
