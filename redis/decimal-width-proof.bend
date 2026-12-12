import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-string-proof.bend as S
import ./render-octets-proof.bend as O
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-parse-proof.bend as Parse
import bend-mathlib@0.8.0.0/nat.bend as N

def le_zero(+n: Nat,h: N.le(n,0n)) -> {n == 0n : Nat}:
  N.le_antisymm(n,0n,h,N.zero_le(n))

def div_le(+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(Nat.div(a,10n),Nat.div(b,10n)):
  +q = Nat.div(a,10n)
  %Equal.sym(Bool,Nat.is_le(q,Nat.div(b,10n)),Nat.is_le(Nat.mul(q,10n),b),N.le_div_iff_mul_le(q,b,9n)) : {_ == True{} : Bool}
  N.le_trans(Nat.mul(q,10n),a,b,N.div_mul_le_self(a,10n),h)

def monotone(f: Nat,+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(S.shrink(f,a),S.shrink(f,b)):
  match f:
    case 0n: h
    case 1n+ +p: monotone(p,Nat.div(a,10n),Nat.div(b,10n),div_le(a,b,h))

def quotient(+cap: Nat,+hi: U32,+lo: U32,+qh: U32,+ql: U32,+r: U32,s: S.DivView<cap,hi,lo,qh,ql,r>) ->
    {D.number(cap,qh,ql) == Nat.div(D.number(cap,hi,lo),10n) : Nat}:
  S.DivView{value,digit} = s
  L.div_unique(10n,D.number(cap,qh,ql),U32.to_nat(r),D.number(cap,hi,lo),{==},digit,value)

def remaining(n: Nat,+hi: U32,+lo: U32) -> U32 & U32:
  match n:
    case 0n: (hi,lo)
    case 1n+p: remaining(p,O.hi_word(R.u64.div10(hi,lo)),O.lo_word(R.u64.div10(hi,lo)))

def value(+cap: Nat,w: U32 & U32) -> Nat:
  (hi,lo) = w
  D.number(cap,hi,lo)

def reflect(f: Nat,+hi: U32,+lo: U32,+cap: Nat,+k: U32,+b: Nat,+width: {k == 16 : U32},+env: D.Radix<k,b,cap>) ->
    {S.shrink(f,D.number(cap,hi,lo)) == value(cap,remaining(f,hi,lo)) : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +p:
      +h = O.hi_word(R.u64.div10(hi,lo))
      +l = O.lo_word(R.u64.div10(hi,lo))
      +r = O.rem_word(R.u64.div10(hi,lo))
      %quotient(cap,hi,lo,h,l,r,S.division(cap,hi,lo,k,b,width,env)) : {S.shrink(p,_) == value(cap,remaining(p,h,l)) : Nat}
      reflect(p,h,l,cap,k,b,width,env)

def max_zero() -> {remaining(19n,2147483648,0) == (0,0) : U32 & U32}:
  {==}

def zero_value(+cap: Nat) -> {value(cap,(0,0)) == 0n : Nat}:
  %Equal.sym(Nat,Nat.mul(0n,cap),0n,N.zero_mul(cap)) : {Nat.add(_,0n) == 0n : Nat}
  {==}

def enough_max(+cap: Nat,+k: U32,+b: Nat,width: {k == 16 : U32},env: D.Radix<k,b,cap>) ->
    {S.shrink(19n,D.number(cap,2147483648,0)) == 0n : Nat}:
  Equal.trans(Nat,S.shrink(19n,D.number(cap,2147483648,0)),value(cap,remaining(19n,2147483648,0)),0n,
    reflect(19n,2147483648,0,cap,k,b,width,env),
    Equal.trans(Nat,value(cap,remaining(19n,2147483648,0)),value(cap,(0,0)),0n,
      Equal.cong(U32 & U32,Nat,value(cap),remaining(19n,2147483648,0),(0,0),max_zero()),zero_value(cap)))

def enough(+f: Nat,+a: Nat,+b: Nat,h: N.le(a,b),bound: {S.shrink(f,b) == 0n : Nat}) -> {S.shrink(f,a) == 0n : Nat}:
  le_zero(S.shrink(f,a),(%bound : N.le(S.shrink(f,a),_); monotone(f,a,b,h)))

def zero_test(+cap: Nat,+hi: U32,+lo: U32,+width: {L.pow2(32n) == cap : Nat},pos: N.lt(0n,cap),
    eq: {D.number(cap,hi,lo) == 0n : Nat}) -> {U32.is_eq(U32.or(hi,lo),0) == True{} : Bool}:
  +both = Equal.trans(Nat,D.number(cap,hi,lo),0n,D.number(cap,0,0),eq,Equal.sym(Nat,D.number(cap,0,0),0n,zero_value(cap)))
  eh : {hi == 0 : U32} = Parse.hi_inj(cap,hi,lo,0,0,width,pos,both)
  el : {lo == 0 : U32} = Parse.lo_inj(cap,hi,lo,0,0,width,both)
  %Equal.sym(U32,hi,0,eh) : {U32.is_eq(U32.or(_,lo),0) == True{} : Bool}
  %Equal.sym(U32,lo,0,el) : {U32.is_eq(U32.or(0,_),0) == True{} : Bool}
  {==}

def Last(f: Nat,+z: Bool) -> Data:
  match f:
    case 0n: {z == True{} : Bool}
    case 1n+p: Unit

def last(f: Nat,+cap: Nat,+hi: U32,+lo: U32,width: {L.pow2(32n) == cap : Nat},pos: N.lt(0n,cap),
    e: {S.shrink(f,D.number(cap,hi,lo)) == 0n : Nat}) -> Last(f,U32.is_eq(U32.or(hi,lo),0)):
  match f:
    case 0n: zero_test(cap,hi,lo,width,pos,e)
    case 1n+p: Unit{}

def pad(f: Nat,z: Bool,+cap: Nat,+hi: U32,+lo: U32,+k: U32,+b: Nat,+width: {k == 16 : U32},+env: D.Radix<k,b,cap>,+pos: N.lt(0n,cap),
    +s: String,final: Last(f,z),fuel: {S.shrink(f,D.number(cap,hi,lo)) == 0n : Nat},
    view: S.DivView<cap,hi,lo,O.hi_word(R.u64.div10(hi,lo)),O.lo_word(R.u64.div10(hi,lo)),O.rem_word(R.u64.div10(hi,lo))>) ->
    {R.u64.show.go(1n+f,R.u64.div10(hi,lo),s,z) == R.u64.show.go(f,R.u64.div10(hi,lo),s,z) : String}:
  match f z view:
    case 0n z0 _:
      %Equal.sym(Bool,z0,True{},final) : {R.u64.show.go(1n,R.u64.div10(hi,lo),s,_) == s : String}
      {==}
    case 1n+ +p True{} _: {==}
    case 1n+ +p False{} S.DivView{rel,bound}:
      +qh = O.hi_word(R.u64.div10(hi,lo))
      +ql = O.lo_word(R.u64.div10(hi,lo))
      +r = O.rem_word(R.u64.div10(hi,lo))
      +zero = U32.is_eq(U32.or(qh,ql),0)
      +text = R.digit.put(False{},r,s)
      +small : {S.shrink(p,D.number(cap,qh,ql)) == 0n : Nat} =
        S.enough_rest(p,D.number(cap,hi,lo),D.number(cap,qh,ql),U32.to_nat(r),rel,bound,fuel)
      pad(p,zero,cap,qh,ql,k,b,width,env,pos,text,last(p,cap,qh,ql,Parse.cap_of(k,b,cap,env),pos,small),small,
        S.division(cap,qh,ql,k,b,width,env))

def length(+f: Nat,+h: U32,+l: U32,+r: U32,+s: String,z: Bool) ->
    N.le(String.length(R.u64.show.go(f,(h,l,r),s,z)),Nat.add(f,String.length(s))):
  match f z:
    case 0n _: N.le_refl(String.length(s))
    case 1n+ +p True{}: N.le_add_left(String.length(s),1n+p)
    case 1n+ +p False{}:
      +t = R.digit.put(False{},r,s)
      %N.add_succ(p,String.length(s)) :
        N.le(String.length(R.u64.show.go(p,R.u64.div10(h,l),t,U32.is_eq(U32.or(h,l),0))),_)
      length(p,O.hi_word(R.u64.div10(h,l)),O.lo_word(R.u64.div10(h,l)),O.rem_word(R.u64.div10(h,l)),t,U32.is_eq(U32.or(h,l),0))

def at_most(+hi: U32,+lo: U32,+cap: Nat,+k: U32,+b: Nat,+width: {k == 16 : U32},+env: D.Radix<k,b,cap>,pos: N.lt(0n,cap),
    fuel: {S.shrink(19n,D.number(cap,hi,lo)) == 0n : Nat}) -> N.le(String.length(R.u64.show(hi,lo)),19n):
  +qhi = O.hi_word(R.u64.div10(hi,lo))
  +qlo = O.lo_word(R.u64.div10(hi,lo))
  +digit = O.rem_word(R.u64.div10(hi,lo))
  +long = R.u64.show(hi,lo)
  +short = R.u64.show.go(19n,R.u64.div10(hi,lo),"",False{})
  %Equal.sym(String,long,short,pad(19n,False{},cap,hi,lo,k,b,width,env,pos,"",Unit{},fuel,S.division(cap,hi,lo,k,b,width,env))) :
    N.le(String.length(_),19n)
  length(19n,qhi,qlo,digit,"",False{})

def suffix_kept(f: Nat,+h: U32,+l: U32,+r: U32,+s: String,z: Bool) ->
    N.le(String.length(s),String.length(R.u64.show.go(f,(h,l,r),s,z))):
  match f z:
    case 0n _: N.le_refl(String.length(s))
    case 1n+ +p True{}: N.le_refl(String.length(s))
    case 1n+ +p False{}:
      +acc = R.digit.put(False{},r,s)
      +size = String.length(s)
      +zero = U32.is_eq(U32.or(h,l),0)
      N.le_trans(size,1n+size,String.length(R.u64.show.go(p,R.u64.div10(h,l),acc,zero)),N.le_of_lt(size,1n+size,N.lt_succ_self(size)),
        suffix_kept(p,O.hi_word(R.u64.div10(h,l)),O.lo_word(R.u64.div10(h,l)),O.rem_word(R.u64.div10(h,l)),acc,zero))

def shown_nonempty(+h: U32,+l: U32) -> N.lt(0n,String.length(R.u64.show(h,l))):
  +qh = O.hi_word(R.u64.div10(h,l))
  +ql = O.lo_word(R.u64.div10(h,l))
  +r = O.rem_word(R.u64.div10(h,l))
  +acc = R.digit.put(False{},r,"")
  +zero = U32.is_eq(U32.or(qh,ql),0)
  N.lt_of_lt_of_le(0n,1n,String.length(R.u64.show(h,l)),{==},
    suffix_kept(19n,O.hi_word(R.u64.div10(qh,ql)),O.lo_word(R.u64.div10(qh,ql)),O.rem_word(R.u64.div10(qh,ql)),acc,zero))
