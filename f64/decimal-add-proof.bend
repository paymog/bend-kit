import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Radix<-base: Nat,-cap: Nat> is Data:
  Radix{width: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},three: N.le(3n,base)}

def add_bound(+x: Nat,+y: Nat,+c: Nat,+base: Nat,xf: N.lt(x,base),yf: N.lt(y,base),cf: N.lt(c,base),three: N.le(3n,base)) ->
    N.lt(Nat.add(Nat.add(x,y),c),Nat.mul(base,base)):
  +sum = Nat.add(Nat.add(x,y),c)
  +two = Nat.add(base,base)
  +t = Nat.add(two,base)
  +p = Nat.mul(3n,base)
  +e : {p == t : Nat} =
    (%Equal.sym(Nat,Nat.add(base,0n),base,N.add_zero(base)) : {Nat.add(base,Nat.add(base,_)) == t : Nat};
     Equal.sym(Nat,t,Nat.add(base,two),N.add_assoc(base,base,base)))
  +hi = N.add_lt_add(Nat.add(x,y),c,two,base,N.add_lt_add(x,y,base,base,xf,yf),cf)
  N.lt_of_lt_of_le(sum,t,Nat.mul(base,base),hi,
    (%e : N.le(_,Nat.mul(base,base)); N.mul_le_mul_right(3n,base,base,three)))

def add_nat(+x: U32,+y: U32,+c: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +fit: N.lt(Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)),cap)) ->
    {U32.to_nat(U32.add(U32.add(x,y),c)) == Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)) : Nat}:
  +p = Nat.add(U32.to_nat(x),U32.to_nat(y))
  +r = U32.to_nat(c)
  +n = Nat.add(p,r)
  +a = U32.add(x,y)
  +u = U32.to_nat(a)
  +e = L.u32_add_nat(x,y,Big.below_word(p,cap,word,N.lt_of_le_of_lt(p,n,cap,N.le_add_right(p,r),fit)))
  +outer_fit : N.lt(Nat.add(u,r),cap) = (%Equal.sym(Nat,u,p,e) : N.lt(Nat.add(_,r),cap); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(a,c)),Nat.add(u,r),n,L.u32_add_nat(a,c,Big.below_word(Nat.add(u,r),cap,word,outer_fit)),
    Equal.cong(Nat,Nat,v => Nat.add(v,r),u,p,e))

def Split(+base: Nat,+t: U32,+target: Nat) -> Type:
  N.lt(U32.to_nat(U32.shrn(t,16n)),base) & N.lt(U32.to_nat(U32.and(t,65535)),base) &
  {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(U32.and(t,65535))) == target : Nat}

def split(+base: Nat,+cap: Nat,+t: U32,+target: Nat,radix: Radix<base,cap>,exact: {U32.to_nat(t) == target : Nat}) -> Split(base,t,target):
  Radix{+width,word,square,three} = radix
  +q = U32.to_nat(U32.shrn(t,16n))
  +r = U32.to_nat(U32.and(t,65535))
  +p = Nat.add(Nat.mul(q,base),r)
  +e : {p == U32.to_nat(t) : Nat} = (%width : {Nat.add(Nat.mul(q,_),r) == U32.to_nat(t) : Nat}; Big.split16(t))
  (Big.carry_bound(t,base,cap,q,r,e,word,square),
    (%width : N.lt(r,_); Big.low_bound(t,16,16n,65535,{==},{==})),
    Equal.trans(Nat,p,U32.to_nat(t),target,e,exact))

def fold(+base: Nat,+hi: Nat,+carry: Nat,+digit: Nat,+x: Nat,+c: Nat,
    lower: {Nat.add(Nat.mul(carry,base),digit) == Nat.add(x,c) : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(hi,carry),base),digit) == Nat.add(Nat.add(Nat.mul(hi,base),x),c) : Nat}:
  +p = Nat.mul(hi,base)
  +q = Nat.mul(carry,base)
  %Equal.sym(Nat,Nat.mul(Nat.add(hi,carry),base),Nat.add(p,q),N.add_mul(hi,carry,base)) :
    {Nat.add(_,digit) == Nat.add(Nat.add(p,x),c) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,q),digit),Nat.add(p,Nat.add(q,digit)),N.add_assoc(p,q,digit)) : {_ == Nat.add(Nat.add(p,x),c) : Nat}
  %Equal.sym(Nat,Nat.add(q,digit),Nat.add(x,c),lower) : {Nat.add(p,_) == Nat.add(Nat.add(p,x),c) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(p,x),c),Nat.add(p,Nat.add(x,c)),N.add_assoc(p,x,c))

def Exact(+base: Nat,+out: List<&2,U32>,+target: Nat) -> Type:
  {Big.value(base,out) == target : Nat} & Canon.canonical(out,base)

def inc_join(+base: Nat,+x: U32,+xs: List<&2,U32>,+c: U32,+t: U32,
    runtime: {t == U32.add(x,c) : U32},pos: N.lt(0n,Big.value(base,Con{x,xs})),
    digit_fit: N.lt(U32.to_nat(U32.and(t,65535)),base),
    lo: {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(U32.and(t,65535))) == Nat.add(U32.to_nat(x),U32.to_nat(c)) : Nat},
    rec: Exact(base,F.Big.inc(xs,U32.is_zero(U32.shrn(t,16n)),U32.shrn(t,16n)),Nat.add(Big.value(base,xs),U32.to_nat(U32.shrn(t,16n))))) ->
    Exact(base,F.Big.inc(Con{x,xs},False{},c),Nat.add(Big.value(base,Con{x,xs}),U32.to_nat(c))):
  (+value,tail) = rec
  +k = U32.shrn(t,16n)
  +d = U32.and(t,65535)
  +a = Big.value(base,Con{x,xs})
  +u = Nat.add(a,U32.to_nat(c))
  +s = F.Big.inc(xs,U32.is_zero(k),k)
  +v = Big.value(base,Con{d,s})
  +exact : {v == u : Nat} = (%Equal.sym(Nat,Big.value(base,s),Nat.add(Big.value(base,xs),U32.to_nat(k)),value) :
    {Nat.add(Nat.mul(_,base),U32.to_nat(d)) == u : Nat}; fold(base,Big.value(base,xs),U32.to_nat(k),U32.to_nat(d),U32.to_nat(x),U32.to_nat(c),lo))
  +positive : N.lt(0n,v) = (%Equal.sym(Nat,v,u,exact) : N.lt(0n,_); N.lt_of_lt_of_le(0n,a,u,pos,N.le_add_right(a,U32.to_nat(c))))
  %runtime : Exact(base,Con{U32.and(_,65535),F.Big.inc(xs,U32.is_zero(U32.shrn(_,16n)),U32.shrn(_,16n))},u)
  (exact,(digit_fit,positive,tail))

def inc_identity(a: List<&2,U32>,c: U32) -> {F.Big.inc(a,True{},c) == a : List<&2,U32>}:
  match a:
    case Nil{}: {==}
    case Con{x,xs}: {==}

def inc_noop(+a: List<&2,U32>,+c: U32,+base: Nat,z: {U32.is_zero(c) == True{} : Bool},valid: Canon.canonical(a,base)) ->
    Exact(base,F.Big.inc(a,True{},c),Nat.add(Big.value(base,a),U32.to_nat(c))):
  +v = Big.value(base,a)
  +eq = N.eq_of_is_eq(U32.to_nat(c),0n,(%L.u32_is_eq_nat(c,0) : {_ == True{} : Bool}; z))
  %Equal.sym(List<&2,U32>,F.Big.inc(a,True{},c),a,inc_identity(a,c)) : Exact(base,_,Nat.add(v,U32.to_nat(c)))
  ((%Equal.sym(Nat,U32.to_nat(c),0n,eq) : {v == Nat.add(v,_) : Nat}; N.add_zero_sym(v)),valid)

def inc_split(+base: Nat,+cap: Nat,+x: U32,+c: U32,radix: Radix<base,cap>,xf: N.lt(U32.to_nat(x),base),cf: N.lt(U32.to_nat(c),base)) ->
    Split(base,U32.add(x,c),Nat.add(U32.to_nat(x),U32.to_nat(c))):
  Radix{width,+word,+square,+three} = radix
  +a = U32.to_nat(x)
  +b = U32.to_nat(c)
  +p = Nat.add(a,b)
  +pos = N.lt_of_lt_of_le(0n,3n,base,{==},three)
  +bound : N.lt(p,cap) =
    (%Equal.sym(Nat,cap,Nat.mul(base,base),square) : N.lt(p,_);
     %N.add_zero(a) : N.lt(Nat.add(_,b),Nat.mul(base,base))
     add_bound(a,0n,b,base,xf,pos,cf,three))
  split(base,cap,U32.add(x,c),p,radix,L.u32_add_nat(x,c,Big.below_word(p,cap,word,bound)))

def inc_step(+base: Nat,+x: U32,+xs: List<&2,U32>,+c: U32,+t: U32,runtime: {t == U32.add(x,c) : U32},
    pos: N.lt(0n,Big.value(base,Con{x,xs})),e: Split(base,t,Nat.add(U32.to_nat(x),U32.to_nat(c))),
    recur: N.lt(U32.to_nat(U32.shrn(t,16n)),base) ->
      Exact(base,F.Big.inc(xs,U32.is_zero(U32.shrn(t,16n)),U32.shrn(t,16n)),Nat.add(Big.value(base,xs),U32.to_nat(U32.shrn(t,16n))))) ->
    Exact(base,F.Big.inc(Con{x,xs},False{},c),Nat.add(Big.value(base,Con{x,xs}),U32.to_nat(c))):
  (carry,digit,exact) = e
  inc_join(base,x,xs,c,t,runtime,pos,digit,exact,recur(carry))

def inc(a: List<&2,U32>,z: Bool,+c: U32,+base: Nat,+cap: Nat,+radix: Radix<base,cap>,
    test: {U32.is_zero(c) == z : Bool},fit: N.lt(U32.to_nat(c),base),valid: Canon.canonical(a,base)) ->
    Exact(base,F.Big.inc(a,z,c),Nat.add(Big.value(base,a),U32.to_nat(c))):
  match a z:
    case Nil{} True{}: inc_noop(Nil{},c,base,test,valid)
    case Con{x,xs} True{}: inc_noop(Con{x,xs},c,base,test,valid)
    case Nil{} False{}: (Big.limb(base,c),Canon.lone_canonical(False{},base,c,test,fit))
    case Con{+x,+xs} False{}:
      (xf,pos,tail) = valid
      +t = U32.add(x,c)
      +k = U32.shrn(t,16n)
      inc_step(base,x,xs,c,t,{==},pos,inc_split(base,cap,x,c,radix,xf,fit),
        f => inc(xs,U32.is_zero(k),k,base,cap,radix,{==},f,tail))

def shuffle(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),N.add_assoc(a,b,Nat.add(c,d))) : {_ == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(b,Nat.add(c,d)),Nat.add(Nat.add(b,c),d),Equal.sym(Nat,Nat.add(Nat.add(b,c),d),Nat.add(b,Nat.add(c,d)),N.add_assoc(b,c,d))) :
    {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)) : {Nat.add(a,Nat.add(_,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(c,b),d),Nat.add(c,Nat.add(b,d)),N.add_assoc(c,b,d)) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,c),Nat.add(b,d)),Nat.add(a,Nat.add(c,Nat.add(b,d))),N.add_assoc(a,c,Nat.add(b,d)))

def fold_sum(+base: Nat,+a: Nat,+b: Nat,+carry: Nat,+digit: Nat,+x: Nat,+y: Nat,+c: Nat,
    lower: {Nat.add(Nat.mul(carry,base),digit) == Nat.add(Nat.add(x,y),c) : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(Nat.add(a,b),carry),base),digit) == Nat.add(Nat.add(Nat.add(Nat.mul(a,base),x),Nat.add(Nat.mul(b,base),y)),c) : Nat}:
  +v = Nat.mul(a,base)
  +w = Nat.mul(b,base)
  +p = Nat.mul(Nat.add(a,b),base)
  +sum = Nat.add(v,w)
  %shuffle(v,w,x,y) : {Nat.add(Nat.mul(Nat.add(Nat.add(a,b),carry),base),digit) == Nat.add(_,c) : Nat}
  %N.add_mul(a,b,base) : {Nat.add(Nat.mul(Nat.add(Nat.add(a,b),carry),base),digit) == Nat.add(Nat.add(_,Nat.add(x,y)),c) : Nat}
  fold(base,Nat.add(a,b),carry,digit,Nat.add(x,y),c,lower)

def Sum(+base: Nat,+a: List<&2,U32>,+b: List<&2,U32>,+c: U32) -> Type:
  Exact(base,F.Big.add(a,b,c),Nat.add(Nat.add(Big.value(base,a),Big.value(base,b)),U32.to_nat(c)))

def add_split(+base: Nat,+cap: Nat,+x: U32,+y: U32,+c: U32,radix: Radix<base,cap>,
    xf: N.lt(U32.to_nat(x),base),yf: N.lt(U32.to_nat(y),base),cf: N.lt(U32.to_nat(c),base)) ->
    Split(base,U32.add(U32.add(x,y),c),Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c))):
  Radix{width,+word,+square,+three} = radix
  +sum = Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c))
  +room : N.lt(sum,cap) = (%Equal.sym(Nat,cap,Nat.mul(base,base),square) : N.lt(sum,_);
    add_bound(U32.to_nat(x),U32.to_nat(y),U32.to_nat(c),base,xf,yf,cf,three))
  split(base,cap,U32.add(U32.add(x,y),c),sum,Radix{width,word,square,three},add_nat(x,y,c,cap,word,room))

def add_join(+base: Nat,+x: U32,+xs: List<&2,U32>,+y: U32,+ys: List<&2,U32>,+c: U32,+t: U32,
    runtime: {t == U32.add(U32.add(x,y),c) : U32},pos: N.lt(0n,Big.value(base,Con{x,xs})),
    fit: N.lt(U32.to_nat(U32.and(t,65535)),base),
    lo: {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(U32.and(t,65535))) ==
      Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)) : Nat},
    rec: Sum(base,xs,ys,U32.shrn(t,16n))) -> Sum(base,Con{x,xs},Con{y,ys},c):
  (+value,tail) = rec
  +k = U32.shrn(t,16n)
  +d = U32.and(t,65535)
  +a = Big.value(base,Con{x,xs})
  +b = Big.value(base,Con{y,ys})
  +u = Nat.add(Nat.add(a,b),U32.to_nat(c))
  +s = F.Big.add(xs,ys,k)
  +v = Big.value(base,Con{d,s})
  +exact : {v == u : Nat} =
    (%Equal.sym(Nat,Big.value(base,s),Nat.add(Nat.add(Big.value(base,xs),Big.value(base,ys)),U32.to_nat(k)),value) :
      {Nat.add(Nat.mul(_,base),U32.to_nat(d)) == u : Nat};
      fold_sum(base,Big.value(base,xs),Big.value(base,ys),U32.to_nat(k),U32.to_nat(d),U32.to_nat(x),U32.to_nat(y),U32.to_nat(c),lo))
  +positive : N.lt(0n,v) = (%Equal.sym(Nat,v,u,exact) : N.lt(0n,_);
    N.lt_of_lt_of_le(0n,a,u,pos,N.le_trans(a,Nat.add(a,b),u,N.le_add_right(a,b),N.le_add_right(Nat.add(a,b),U32.to_nat(c)))))
  %runtime : Exact(base,Con{U32.and(_,65535),F.Big.add(xs,ys,U32.shrn(_,16n))},u)
  (exact,(fit,positive,tail))

def add_step(+base: Nat,+x: U32,+xs: List<&2,U32>,+y: U32,+ys: List<&2,U32>,+c: U32,+t: U32,
    runtime: {t == U32.add(U32.add(x,y),c) : U32},pos: N.lt(0n,Big.value(base,Con{x,xs})),
    facts: Split(base,t,Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c))),
    recur: N.lt(U32.to_nat(U32.shrn(t,16n)),base) -> Sum(base,xs,ys,U32.shrn(t,16n))) -> Sum(base,Con{x,xs},Con{y,ys},c):
  (carry,digit,exact) = facts
  add_join(base,x,xs,y,ys,c,t,runtime,pos,digit,exact,recur(carry))

def add_nil(+c: U32,b: List<&2,U32>) -> {F.Big.add(Nil{},b,c) == F.Big.inc(b,U32.is_zero(c),c) : List<&2,U32>}:
  match b:
    case Nil{}: {==}
    case Con{x,xs}: {==}

def add(a: List<&2,U32>,b: List<&2,U32>,+c: U32,+base: Nat,+cap: Nat,+radix: Radix<base,cap>,
    fit: N.lt(U32.to_nat(c),base),a_valid: Canon.canonical(a,base),b_valid: Canon.canonical(b,base)) -> Sum(base,a,b,c):
  match a b:
    case Nil{} +ys:
      %Equal.sym(List<&2,U32>,F.Big.add(Nil{},ys,c),F.Big.inc(ys,U32.is_zero(c),c),add_nil(c,ys)) :
        Exact(base,_,Nat.add(Big.value(base,ys),U32.to_nat(c)))
      inc(ys,U32.is_zero(c),c,base,cap,radix,{==},fit,b_valid)
    case Con{+x,+xs} Nil{}:
      +v = Big.value(base,Con{x,xs})
      %Equal.sym(Nat,Nat.add(v,0n),v,N.add_zero(v)) : Exact(base,F.Big.inc(Con{x,xs},U32.is_zero(c),c),Nat.add(_,U32.to_nat(c)))
      inc(Con{x,xs},U32.is_zero(c),c,base,cap,radix,{==},fit,a_valid)
    case Con{+x,+xs} Con{+y,+ys}:
      (xf,pos,at) = a_valid
      (yf,yp,bt) = b_valid
      +t = U32.add(U32.add(x,y),c)
      +k = U32.shrn(t,16n)
      add_step(base,x,xs,y,ys,c,t,{==},pos,add_split(base,cap,x,y,c,radix,xf,yf,fit),
        f => add(xs,ys,k,base,cap,radix,f,at,bt))
