import Base
import ./pure.bend as T
import ./duration-proof.bend as D
import ./duration-carry-proof.bend as C
import ./duration-seconds-proof.bend as S
import bend-kit-int@0.3.0.0/int.bend as I
import ./word64-proof.bend as B64
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sec(d: T.Duration) -> I.I64:
  T.Duration{s,n} = d
  s

def tick(n: Nat) -> I.I64: T.i64(U32.from_nat(n))

def tick.sum(a: Bool,b: Bool) -> {I.I64.add(tick(C.bit(a)),tick(C.bit(b))) == tick(Nat.add(C.bit(a),C.bit(b))) : I.I64}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def word.zero(+n: Nat,+x: Word(n)) -> {Word.add(n,x,Word.zero(n)) == x : Word(n)}:
  L.adc_zero(n,x,False{})

def add.zero(+s: I.I64) -> {I.I64.add(s,tick(0n)) == s : I.I64}:
  +v = s
  B64.by_bits(I.I64.add(v,tick(0n)),v,
    Equal.trans(Word(64n),B64.bits(I.I64.add(v,tick(0n))),Word.add(64n,B64.bits(v),Word.zero(64n)),B64.bits(v),B64.add(v,tick(0n)),word.zero(64n,B64.bits(v))))

def carry.seconds(c: Bool,+s: I.I64,n: U32) -> {sec(T.Duration.carry(c,s,n)) == I.I64.add(s,tick(C.bit(c))) : I.I64}:
  match c:
    case False{}: Equal.sym(I.I64,I.I64.add(s,tick(0n)),s,add.zero(s))
    case True{}: {==}

def nano(d: T.Duration) -> Nat: U32.to_nat(D.nanos(d))

type Step<-r: Nat,-a: T.Duration,-b: T.Duration,-out: T.Duration> is Data:
  Step{carry: Bool, normal: D.below(r,out), balance: {C.pack(r,C.bit(carry),nano(out)) == Nat.add(nano(a),nano(b)) : Nat},
    second: {sec(out) == I.I64.add(I.I64.add(sec(a),sec(b)),tick(C.bit(carry))) : I.I64}}

def add.case(+r: Nat,+base: U32,+a: T.Duration,+b: T.Duration,+out: T.Duration,+n: U32,+c: Bool,
  aligned: {D.nanos(out) == D.carry.nanos(c,base,n) : U32},+e: {U32.to_nat(base) == r : Nat},
  operands: {U32.to_nat(n) == Nat.add(nano(a),nano(b)) : Nat},small: N.lt(U32.to_nat(n),D.twice(r)),+test: {U32.is_ge(n,base) == c : Bool},
  seconds: {sec(out) == I.I64.add(I.I64.add(sec(a),sec(b)),tick(C.bit(c))) : I.I64}) -> Step<r,a,b,out>:
  +m = U32.to_nat(D.carry.nanos(c,base,n))
  +x = nano(out)
  +count = C.bit(c)
  +e0 = Equal.cong(U32,Nat,U32.to_nat,D.nanos(out),D.carry.nanos(c,base,n),aligned)
  +norm = D.lt.lower(m,x,r,Equal.sym(Nat,x,m,e0),D.carry(c,base,n,r,e,small,test))
  +sum = Equal.trans(Nat,C.pack(r,count,x),C.pack(r,count,m),Nat.add(nano(a),nano(b)),
    Equal.cong(Nat,Nat,v => C.pack(r,count,v),x,m,e0),
    Equal.trans(Nat,C.pack(r,count,m),U32.to_nat(n),Nat.add(nano(a),nano(b)),C.balance(c,base,n,r,e,test),operands))
  Step{c,norm,sum,seconds}

def add(+r: Nat,+cap: Nat,e: {U32.to_nat(1000000000) == r : Nat},ec: {cap == L.pow2(32n) : Nat},
  fit: N.le(D.twice(r),cap),+a: T.Duration,+b: T.Duration,ha: D.below(r,a),hb: D.below(r,b)) -> Step<r,a,b,T.Duration.add(a,b)>:
  match a b:
    case T.Duration{+sa,+na} T.Duration{+sb,+nb}:
      +a0 : T.Duration = T.Duration{sa,na}
      +b0 : T.Duration = T.Duration{sb,nb}
      +sum = Nat.add(U32.to_nat(na),U32.to_nat(nb))
      +n = U32.add(na,nb)
      +h = D.sum_bound(U32.to_nat(na),U32.to_nat(nb),r,ha,hb)
      +en = D.sum.exact(r,cap,na,nb,ec,fit,h)
      +c = U32.is_ge(n,1000000000)
      +s = I.I64.add(sa,sb)
      add.case(r,1000000000,a0,b0,T.Duration.carry(c,s,n),n,c,D.carry.runtime(c,s,n),e,en,
        D.lt.lower(sum,U32.to_nat(n),D.twice(r),Equal.sym(Nat,U32.to_nat(n),sum,en),h),{==},carry.seconds(c,s,n))

def normalized(+r: Nat,a: T.Duration,b: T.Duration,+out: T.Duration,h: Step<r,a,b,out>) -> D.below(r,out):
  Step{c,n,v,s} = h
  n

def sec.swap(+a: I.I64,+b: I.I64,+c: I.I64) ->
  {I.I64.add(I.I64.add(a,b),c) == I.I64.add(I.I64.add(a,c),b) : I.I64}:
  +l = I.I64.add(I.I64.add(a,b),c)
  +m = I.I64.add(a,I.I64.add(b,c))
  +n = I.I64.add(a,I.I64.add(c,b))
  +r = I.I64.add(I.I64.add(a,c),b)
  Equal.trans(I.I64,l,m,r,S.assoc(a,b,c),
    Equal.trans(I.I64,m,n,r,Equal.cong(I.I64,I.I64,x => I.I64.add(a,x),I.I64.add(b,c),I.I64.add(c,b),S.comm(b,c)),
      Equal.sym(I.I64,r,n,S.assoc(a,c,b))))

def sec.total(+a: I.I64,+b: I.I64,+c: I.I64,+p: I.I64,+q: I.I64,+x: Bool,+y: Bool,
  first: {p == I.I64.add(I.I64.add(a,b),tick(C.bit(x))) : I.I64},
  last: {q == I.I64.add(I.I64.add(p,c),tick(C.bit(y))) : I.I64}) ->
  {q == I.I64.add(I.I64.add(I.I64.add(a,b),c),tick(Nat.add(C.bit(x),C.bit(y)))) : I.I64}:
  +ab = I.I64.add(a,b)
  +dx = tick(C.bit(x))
  +dy = tick(C.bit(y))
  +start = I.I64.add(I.I64.add(p,c),dy)
  +replaced = I.I64.add(I.I64.add(I.I64.add(ab,dx),c),dy)
  +abc = I.I64.add(ab,c)
  +swapped = I.I64.add(I.I64.add(abc,dx),dy)
  +plain = I.I64.add(abc,I.I64.add(dx,dy))
  +out = I.I64.add(abc,tick(Nat.add(C.bit(x),C.bit(y))))
  Equal.trans(I.I64,q,start,out,last,
    Equal.trans(I.I64,start,replaced,out,Equal.cong(I.I64,I.I64,w => I.I64.add(I.I64.add(w,c),dy),p,I.I64.add(ab,dx),first),
      Equal.trans(I.I64,replaced,swapped,out,
        Equal.cong(I.I64,I.I64,w => I.I64.add(w,dy),I.I64.add(I.I64.add(ab,dx),c),I.I64.add(abc,dx),sec.swap(ab,dx,c)),
        Equal.trans(I.I64,swapped,plain,out,S.assoc(abc,dx,dy),
          Equal.cong(I.I64,I.I64,w => I.I64.add(abc,w),I.I64.add(dx,dy),tick(Nat.add(C.bit(x),C.bit(y))),tick.sum(x,y))))))

def fields(+a: T.Duration,+b: T.Duration,es: {sec(a) == sec(b) : I.I64},en: {nano(a) == nano(b) : Nat}) ->
  {a == b : T.Duration}:
  match a b:
    case T.Duration{+sa,+na} T.Duration{+sb,+nb}:
      Equal.trans(T.Duration,T.Duration{sa,na},T.Duration{sb,na},T.Duration{sb,nb},
        Equal.cong(I.I64,T.Duration,s => T.Duration{s,na},sa,sb,es),
        Equal.cong(U32,T.Duration,n => T.Duration{sb,n},na,nb,L.u32_to_nat_inj(na,nb,en)))

def eq.total(+l: I.I64,+r: I.I64,+c: Nat,+d: Nat,+a: I.I64,+b: I.I64,+z: I.I64,
  el: {l == I.I64.add(I.I64.add(I.I64.add(a,b),z),tick(c)) : I.I64},
  er: {r == I.I64.add(I.I64.add(I.I64.add(b,z),a),tick(d)) : I.I64},ec: {c == d : Nat}) ->
  {l == r : I.I64}:
  +abz = I.I64.add(I.I64.add(a,b),z)
  +bza = I.I64.add(I.I64.add(b,z),a)
  +abz2 = I.I64.add(a,I.I64.add(b,z))
  +x = I.I64.add(abz,tick(c))
  +y = I.I64.add(bza,tick(c))
  +w = I.I64.add(bza,tick(d))
  +rotate = Equal.trans(I.I64,abz,abz2,bza,S.assoc(a,b,z),S.comm(a,I.I64.add(b,z)))
  Equal.trans(I.I64,l,x,r,el,
    Equal.trans(I.I64,x,y,r,Equal.cong(I.I64,I.I64,v => I.I64.add(v,tick(c)),abz,bza,rotate),
      Equal.trans(I.I64,y,w,r,Equal.cong(Nat,I.I64,v => I.I64.add(bza,tick(v)),c,d,ec),Equal.sym(I.I64,r,w,er))))

def finish(+r: Nat,+a: T.Duration,+b: T.Duration,+c: T.Duration,+ab: T.Duration,+bc: T.Duration,+l: T.Duration,+rr: T.Duration,
  first: Step<r,a,b,ab>,second: Step<r,ab,c,l>,third: Step<r,b,c,bc>,fourth: Step<r,a,bc,rr>) ->
  {l == rr : T.Duration}:
  Step{+x,_,left0,s0} = first
  Step{+y,+ln,left1,s1} = second
  Step{+w,_,right0,s2} = third
  Step{+z,+rn,right1,s3} = fourth
  +na = nano(a)
  +nb = nano(b)
  +nc = nano(c)
  +nab = nano(ab)
  +nbc = nano(bc)
  +lc = Nat.add(C.bit(x),C.bit(y))
  +rc = Nat.add(C.bit(w),C.bit(z))
  +sl = Nat.add(Nat.add(na,nb),nc)
  +sr = Nat.add(Nat.add(nb,nc),na)
  +lp = C.pack(r,lc,nano(l))
  +rp = C.pack(r,rc,nano(rr))
  +right = Equal.trans(Nat,C.pack(r,C.bit(z),nano(rr)),Nat.add(na,nbc),Nat.add(nbc,na),right1,N.add_comm(na,nbc))
  +rev = C.add.extra(r,Nat.add(nb,nc),na,C.bit(w),C.bit(z),nbc,nano(rr),right0,right)
  +cycle = Equal.trans(Nat,sl,Nat.add(na,Nat.add(nb,nc)),sr,N.add_assoc(na,nb,nc),N.add_comm(na,Nat.add(nb,nc)))
  +balance = Equal.trans(Nat,lp,sl,rp,C.add.extra(r,Nat.add(na,nb),nc,C.bit(x),C.bit(y),nab,nano(l),left0,left1),
    Equal.trans(Nat,sl,sr,rp,cycle,Equal.sym(Nat,rp,sr,rev)))
  +sa = sec(a)
  +sb = sec(b)
  +sc = sec(c)
  +sbc = sec(bc)
  +dz = tick(C.bit(z))
  +s3r = Equal.trans(I.I64,sec(rr),I.I64.add(I.I64.add(sa,sbc),dz),I.I64.add(I.I64.add(sbc,sa),dz),s3,
    Equal.cong(I.I64,I.I64,v => I.I64.add(v,dz),I.I64.add(sa,sbc),I.I64.add(sbc,sa),S.comm(sa,sbc)))
  fields(l,rr,eq.total(sec(l),sec(rr),lc,rc,sa,sb,sc,
    sec.total(sa,sb,sc,sec(ab),sec(l),x,y,s0,s1),sec.total(sb,sc,sa,sbc,sec(rr),w,z,s2,s3r),
    C.same_carry(r,lc,rc,nano(l),nano(rr),ln,rn,balance)),
    C.same_nanos(r,lc,rc,nano(l),nano(rr),ln,rn,balance))

def assoc(+r: Nat,+cap: Nat,+e: {U32.to_nat(1000000000) == r : Nat},+ec: {cap == L.pow2(32n) : Nat},
  +fit: N.le(D.twice(r),cap),+a: T.Duration,+b: T.Duration,+c: T.Duration,+ha: D.below(r,a),+hb: D.below(r,b),+hc: D.below(r,c)) ->
  {T.Duration.add(T.Duration.add(a,b),c) == T.Duration.add(a,T.Duration.add(b,c)) : T.Duration}:
  +ab = T.Duration.add(a,b)
  +bc = T.Duration.add(b,c)
  +first : Step<r,a,b,ab> = add(r,cap,e,ec,fit,a,b,ha,hb)
  +third : Step<r,b,c,bc> = add(r,cap,e,ec,fit,b,c,hb,hc)
  finish(r,a,b,c,ab,bc,T.Duration.add(ab,c),T.Duration.add(a,bc),first,
    add(r,cap,e,ec,fit,ab,c,normalized(r,a,b,ab,first),hc),third,
    add(r,cap,e,ec,fit,a,bc,ha,normalized(r,b,c,bc,third)))
