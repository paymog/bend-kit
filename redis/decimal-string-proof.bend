import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-zero-proof.bend as Z
import ./render-octets-proof.bend as O
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Chain(s: String,+from: Nat,+to: Nat) -> Data:
  match s:
    case SNil{}: {from == to : Nat}
    case SCon{Chr{c},t}:
      +Sigma<U32,d => +Sigma<N.lt(U32.to_nat(d),10n),_ =>
        +Sigma<{c == U32.add(48,d) : U32},_ => Chain(t,D.pair(10n,from,U32.to_nat(d)),to)>>>

def shrink(f: Nat,+n: Nat) -> Nat:
  match f:
    case 0n: n
    case 1n+p: shrink(p,Nat.div(n,10n))

def Stop(z: Bool,+n: Nat) -> Data:
  match z:
    case False{}: Unit
    case True{}: {n == 0n : Nat}

def stopped_at(+cap: Nat,+h: U32,+l: U32,p: {h == 0 : U32} & {l == 0 : U32}) -> {D.number(cap,h,l) == 0n : Nat}:
  (eh,el) = p
  %Equal.sym(U32,h,0,eh) : {D.number(cap,_,l) == 0n : Nat}
  %Equal.sym(U32,l,0,el) : {D.number(cap,0,_) == 0n : Nat}
  %Equal.sym(Nat,Nat.mul(0n,cap),0n,N.zero_mul(cap)) : {Nat.add(_,0n) == 0n : Nat}
  {==}

def stops(z: Bool,+cap: Nat,+h: U32,+l: U32,e: {U32.is_eq(U32.or(h,l),0) == z : Bool}) -> Stop(z,D.number(cap,h,l)):
  match z:
    case False{}: Unit{}
    case True{}: stopped_at(cap,h,l,Z.native(h,l,e))

type DivView<-cap: Nat,-hi: U32,-lo: U32,-qh: U32,-ql: U32,-d: U32> is Data:
  DivView{value: D.divided(D.number(cap,hi,lo),D.number(cap,qh,ql),U32.to_nat(d)),digit: N.lt(U32.to_nat(d),10n)}

def from_pair(+cap: Nat,+hi: U32,+lo: U32,out: U32 & U32 & U32,p: D.Certified(cap,hi,lo,out)) ->
    DivView<cap,hi,lo,O.hi_word(out),O.lo_word(out),O.rem_word(out)>:
  (h,l,d) = out
  (value,digit) = p
  DivView{value,digit}

def division(+cap: Nat,+hi: U32,+lo: U32,+k: U32,+b: Nat,width: {k == 16 : U32},env: D.Radix<k,b,cap>) ->
    DivView<cap,hi,lo,O.hi_word(R.u64.div10(hi,lo)),O.lo_word(R.u64.div10(hi,lo)),O.rem_word(R.u64.div10(hi,lo))>:
  from_pair(cap,hi,lo,R.u64.div10(hi,lo),D.exact(hi,lo,k,b,cap,width,env))

def prepend(+s: String,+n: Nat,+q: Nat,+r: U32,+to: Nat,
    cert: D.divided(n,q,U32.to_nat(r)),digit: N.lt(U32.to_nat(r),10n),rest: Chain(s,n,to)) ->
    Chain(SCon{Chr{U32.add(48,r)},s},q,to):
  (r,digit,{==},(%Equal.sym(Nat,D.pair(10n,q,U32.to_nat(r)),n,cert) : Chain(s,_,to); rest))

def enough_rest(+f: Nat,+n: Nat,+q: Nat,+r: Nat,relation: D.divided(n,q,r),small: N.lt(r,10n),
    enough: {shrink(1n+f,n) == 0n : Nat}) -> {shrink(f,q) == 0n : Nat}:
  +e = L.div_unique(10n,q,r,n,{==},small,relation)
  %Equal.sym(Nat,q,Nat.div(n,10n),e) : {shrink(f,_) == 0n : Nat}
  enough

def skip(+s: String,+n: Nat,+end: Nat,eq: {n == 0n : Nat},rest: Chain(s,n,end)) -> Chain(s,0n,end):
  %eq : Chain(s,_,end)
  rest

def go(f: Nat,z: Bool,+hi: U32,+lo: U32,+cap: Nat,+k: U32,+b: Nat,+width: {k == 16 : U32},+env: D.Radix<k,b,cap>,
    +s: String,+end: Nat,stop: Stop(z,D.number(cap,hi,lo)),fuel: {shrink(f,D.number(cap,hi,lo)) == 0n : Nat},rest: Chain(s,D.number(cap,hi,lo),end),
    seen: DivView<cap,hi,lo,O.hi_word(R.u64.div10(hi,lo)),O.lo_word(R.u64.div10(hi,lo)),O.rem_word(R.u64.div10(hi,lo))>) ->
    Chain(R.u64.show.go(f,R.u64.div10(hi,lo),s,z),0n,end):
  match f z seen:
    case 0n _ _: skip(s,D.number(cap,hi,lo),end,fuel,rest)
    case 1n+ +p True{} _: skip(s,D.number(cap,hi,lo),end,stop,rest)
    case 1n+ +p False{} DivView{+rel,+bound}:
      +n = D.number(cap,hi,lo)
      +qh = O.hi_word(R.u64.div10(hi,lo))
      +ql = O.lo_word(R.u64.div10(hi,lo))
      +r = O.rem_word(R.u64.div10(hi,lo))
      +q = D.number(cap,qh,ql)
      +text = R.digit.put(False{},r,s)
      +zero = U32.is_eq(U32.or(qh,ql),0)
      go(p,zero,qh,ql,cap,k,b,width,env,text,end,stops(zero,cap,qh,ql,{==}),
        enough_rest(p,n,q,U32.to_nat(r),rel,bound,fuel),prepend(s,n,q,r,end,rel,bound,rest),division(cap,qh,ql,k,b,width,env))
