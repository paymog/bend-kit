import Base
import ./pure.bend as T
import ./duration-proof.bend as D
import ./duration-carry-proof.bend as C
import ./duration-seconds-proof.bend as S
import bend-kit-int@0.2.0.0/int.bend as I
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
  match s:
    case I.I64{+x}:
      Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,x,Word.zero(64n)),x,word.zero(64n,x))

def carry.seconds(c: Bool,+s: I.I64,n: U32) -> {sec(T.Duration.carry(c,s,n)) == I.I64.add(s,tick(C.bit(c))) : I.I64}:
  match c:
    case False{}: Equal.sym(I.I64,I.I64.add(s,tick(0n)),s,add.zero(s))
    case True{}: {==}

def nano(d: T.Duration) -> Nat: U32.to_nat(D.nanos(d))

type Step<-r: Nat,-a: T.Duration,-b: T.Duration,-out: T.Duration> is Data:
  Step{carry: Bool, normal: D.below(r,out), balance: {C.pack(r,C.bit(carry),nano(out)) == Nat.add(nano(a),nano(b)) : Nat},
    second: {sec(out) == I.I64.add(I.I64.add(sec(a),sec(b)),tick(C.bit(carry))) : I.I64}}

def add.case(+r: Nat,+a: T.Duration,+b: T.Duration,+out: T.Duration,+n: U32,+c: Bool,
  aligned: {D.nanos(out) == D.carry.nanos(c,1000000000,n) : U32},e: {U32.to_nat(1000000000) == r : Nat},
  operands: {U32.to_nat(n) == Nat.add(nano(a),nano(b)) : Nat},small: N.lt(U32.to_nat(n),D.twice(r)),test: {U32.is_ge(n,1000000000) == c : Bool},
  seconds: {sec(out) == I.I64.add(I.I64.add(sec(a),sec(b)),tick(C.bit(c))) : I.I64}) -> Step<r,a,b,out>:
  +m = U32.to_nat(D.carry.nanos(c,1000000000,n))
  +x = nano(out)
  +count = C.bit(c)
  +e0 = Equal.cong(U32,Nat,U32.to_nat,D.nanos(out),D.carry.nanos(c,1000000000,n),aligned)
  +norm = D.lt.lower(m,x,r,Equal.sym(Nat,x,m,e0),D.carry(c,1000000000,n,r,e,small,test))
  +sum = Equal.trans(Nat,C.pack(r,count,x),C.pack(r,count,m),Nat.add(nano(a),nano(b)),
    Equal.cong(Nat,Nat,v => C.pack(r,count,v),x,m,e0),
    Equal.trans(Nat,C.pack(r,count,m),U32.to_nat(n),Nat.add(nano(a),nano(b)),C.balance(c,1000000000,n,r,e,test),operands))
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
      add.case(r,a0,b0,T.Duration.carry(c,s,n),n,c,D.carry.runtime(c,s,n),e,en,
        D.lt.lower(sum,U32.to_nat(n),D.twice(r),Equal.sym(Nat,U32.to_nat(n),sum,en),h),{==},carry.seconds(c,s,n))

def normalized(+r: Nat,a: T.Duration,b: T.Duration,+out: T.Duration,h: Step<r,a,b,out>) -> D.below(r,out):
  Step{c,n,v,s} = h
  n
