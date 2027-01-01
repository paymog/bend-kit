import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ./round-increment-proof.bend as Inc
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def split_cons(+x: U32,+t: List<&2,U32>,+base: Nat,+fit: N.lt(U32.to_nat(x),base),+pos: N.lt(0n,Big.value(base,Con{x,t})),
    tail: Canon.canonical(t,base) & Canon.canonical(t,base) & Big.limbs(t,base)) ->
    Canon.canonical(Con{x,t},base) & Canon.canonical(Con{x,t},base) & Big.limbs(Con{x,t},base):
  (a,b,c) = tail
  ((fit,pos,a),(fit,pos,b),(fit,c))

def split(xs: List<&2,U32>,+base: Nat,c: Canon.canonical(xs,base)) ->
    Canon.canonical(xs,base) & Canon.canonical(xs,base) & Big.limbs(xs,base):
  match xs:
    case Nil{}: (Unit{},Unit{},Unit{})
    case Con{+x,+t}:
      (+fit,+pos,tail) = c
      split_cons(x,t,base,fit,pos,split(t,base,tail))

def lt_case(c: Cmp,h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({Cmp.is_lt(c) == True{} : Bool},T.false_true(Equal.sym(Bool,True{},False{},h)))
    case GT{}: Empty.absurd({Cmp.is_lt(c) == True{} : Bool},T.false_true(Equal.sym(Bool,True{},False{},h)))

def ge_case(c: Cmp,h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: Empty.absurd({Cmp.is_lt(c) == False{} : Bool},T.false_true(h))
    case EQ{}: {==}
    case GT{}: {==}

def comparison(+t: List<&2,U32>,+s: List<&2,U32>,+base: Nat,tc: Canon.canonical(t,base),sc: Canon.canonical(s,base)) ->
    {Cmp.is_ge(F.Big.cmp(t,s)) == Cmp.is_ge(Nat.cmp(Big.value(base,t),Big.value(base,s))) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_ge,F.Big.cmp(t,s),Nat.cmp(Big.value(base,t),Big.value(base,s)),Canon.cmp(t,s,base,tc,sc))

def Digit(+base: Nat,+target: Nat,+d: Nat,out: U32 & List<&2,U32>) -> Type:
  (+q,+r) = out
  {Nat.add(Nat.mul(U32.to_nat(q),d),Big.value(base,r)) == target : Nat} &
    N.lt(Big.value(base,r),d) & Canon.canonical(r,base)

def target_step(+q: Nat,+r: Nat,+t: Nat,+d: Nat,eq: {Nat.add(r,d) == t : Nat}) ->
    {Nat.add(Nat.mul(1n+q,d),r) == Nat.add(Nat.mul(q,d),t) : Nat}:
  +p = Nat.mul(q,d)
  %Equal.sym(Nat,Nat.mul(1n+q,d),Nat.add(p,d),N.succ_mul(q,d)) : {Nat.add(_,r) == Nat.add(p,t) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,d),r),Nat.add(p,Nat.add(d,r)),N.add_assoc(p,d,r)) : {_ == Nat.add(p,t) : Nat}
  Equal.cong(Nat,Nat,x => Nat.add(p,x),Nat.add(d,r),t,Equal.trans(Nat,Nat.add(d,r),Nat.add(r,d),t,N.add_comm(d,r),eq))

def remainder_bound(+f: Nat,+r: Nat,+t: Nat,+d: Nat,eq: {Nat.add(r,d) == t : Nat},lt: N.lt(t,Nat.mul(2n+f,d))) ->
    N.lt(r,Nat.mul(1n+f,d)):
  +p = Nat.mul(1n+f,d)
  N.lt_of_add_lt_add_right(r,p,d,(%Equal.sym(Nat,Nat.add(r,d),t,eq) : N.lt(_,Nat.add(p,d));
    %N.succ_mul(1n+f,d) : N.lt(t,_); lt))

def prefix_succ(q: Nat,+f: Nat) -> N.le(1n+q,Nat.add(q,1n+f)):
  match q:
    case 0n: N.zero_le(f)
    case 1n+p: prefix_succ(p,f)

def inc_with_room(+q: U32,+cap: Nat,width: {L.pow2(32n) == cap : Nat},room: N.lt(1n+U32.to_nat(q),cap)) ->
    {U32.to_nat(U32.add(q,1)) == 1n+U32.to_nat(q) : Nat}:
  %Equal.sym(U32,U32.add(q,1),U32.inc(q),Inc.add_one(q)) :
    {U32.to_nat(_) == 1n+U32.to_nat(q) : Nat}
  L.u32_inc_nat(q,Big.below_word(1n+U32.to_nat(q),cap,width,room))

def inc_bound(+q: Nat,+f: Nat,+cap: Nat,room: N.lt(Nat.add(q,1n+f),cap)) -> N.lt(1n+q,cap):
  N.lt_of_le_of_lt(1n+q,Nat.add(q,1n+f),cap,prefix_succ(q,f),room)

def increment(+q: U32,+f: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},room: N.lt(Nat.add(U32.to_nat(q),1n+f),cap)) ->
    {U32.to_nat(U32.add(q,1)) == 1n+U32.to_nat(q) : Nat}:
  inc_with_room(q,cap,width,inc_bound(U32.to_nat(q),f,cap,room))

def Next(+f: Nat,+q: U32,+s: List<&2,U32>,+base: Nat,+cap: Nat) -> Type:
  @+r: List<&2,U32> -> {Cmp.is_ge(F.Big.cmp(r,s)) == Cmp.is_ge(Nat.cmp(Big.value(base,r),Big.value(base,s))) : Bool} ->
    Canon.canonical(r,base) -> Canon.canonical(s,base) -> N.lt(Nat.add(U32.to_nat(q),f),cap) ->
    N.lt(Big.value(base,r),Nat.mul(1n+f,Big.value(base,s))) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),Big.value(base,s)),Big.value(base,r)),Big.value(base,s),
      F.Big.digit(f,Cmp.is_ge(F.Big.cmp(r,s)),q,r,s))

def shift_target(+base: Nat,+a: Nat,+b: Nat,+d: Nat,-out: U32 & List<&2,U32>,eq: {a == b : Nat},h: Digit(base,a,d,out)) -> Digit(base,b,d,out):
  %eq : Digit(base,_,d,out)
  h

def next_balanced(+f: Nat,+q: U32,+r: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,+t: Nat,+d: Nat,
    +inc: {U32.to_nat(U32.add(q,1)) == 1n+U32.to_nat(q) : Nat},
    room: N.lt(Nat.add(U32.to_nat(q),1n+f),cap),lt: N.lt(t,Nat.mul(2n+f,d)),
    +d_value: {d == Big.value(base,s) : Nat},+sub: {Nat.add(Big.value(base,r),d) == t : Nat},
    sc1: Canon.canonical(s,base),sc2: Canon.canonical(s,base),
    rc: Canon.canonical(r,base) & Canon.canonical(r,base) & Big.limbs(r,base),
    go: Next(f,U32.add(q,1),s,base,cap)) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),d),t),d,F.Big.digit(f,Cmp.is_ge(F.Big.cmp(r,s)),U32.add(q,1),r,s)):
  (r1,r2,unused) = rc
  +w = U32.to_nat(q)
  +v = U32.to_nat(U32.add(q,1))
  +x = Big.value(base,r)
  +stay = Nat.add(Nat.mul(w,d),t)
  +next = Nat.add(Nat.mul(v,d),x)
  +budget : N.lt(Nat.add(v,f),cap) = (%Equal.sym(Nat,v,1n+w,inc) : N.lt(Nat.add(_,f),cap); %N.add_succ(w,f) : N.lt(_,cap); room)
  +balance : {next == stay : Nat} = (%Equal.sym(Nat,v,1n+w,inc) : {Nat.add(Nat.mul(_,d),x) == stay : Nat}; target_step(w,x,t,d,sub))
  shift_target(base,next,stay,d,F.Big.digit(f,Cmp.is_ge(F.Big.cmp(r,s)),U32.add(q,1),r,s),balance,
    (%Equal.sym(Nat,d,Big.value(base,s),d_value) :
      Digit(base,Nat.add(Nat.mul(v,_),x),_,F.Big.digit(f,Cmp.is_ge(F.Big.cmp(r,s)),U32.add(q,1),r,s));
     go(r,comparison(r,s,base,r1,sc1),r2,sc2,budget,
       (%d_value : N.lt(x,Nat.mul(1n+f,_)); remainder_bound(f,x,t,d,sub,lt)))))

def next_digit(+f: Nat,+q: U32,+t: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},
    +room: N.lt(Nat.add(U32.to_nat(q),1n+f),cap),lt: N.lt(Big.value(base,t),Nat.mul(2n+f,Big.value(base,s))),
    sc1: Canon.canonical(s,base),sc2: Canon.canonical(s,base),
    sub: {Nat.add(Big.value(base,F.Big.norm(F.Big.sub(t,s,0))),Big.value(base,s)) == Big.value(base,t) : Nat} & Canon.canonical(F.Big.norm(F.Big.sub(t,s,0)),base),
    go: Next(f,U32.add(q,1),s,base,cap)) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),Big.value(base,s)),Big.value(base,t)),Big.value(base,s),F.Big.digit(1n+f,True{},q,t,s)):
  (eq,rc) = sub
  +r = F.Big.norm(F.Big.sub(t,s,0))
  next_balanced(f,q,r,s,base,cap,Big.value(base,t),Big.value(base,s),increment(q,f,cap,width,room),room,lt,{==},eq,sc1,sc2,split(r,base,rc),go)

def ordered_limbs(+f: Nat,+q: U32,+t: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,
    +width: {L.pow2(32n) == cap : Nat},+radix: Sub.Radix<base,cap>,
    room: N.lt(Nat.add(U32.to_nat(q),1n+f),cap),lt: N.lt(Big.value(base,t),Nat.mul(2n+f,Big.value(base,s))),
    order: N.le(Big.value(base,s),Big.value(base,t)),
    tc: Canon.canonical(t,base) & Canon.canonical(t,base) & Big.limbs(t,base),
    s1: Canon.canonical(s,base),s2: Canon.canonical(s,base),sl: Big.limbs(s,base),
    go: Next(f,U32.add(q,1),s,base,cap)) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),Big.value(base,s)),Big.value(base,t)),Big.value(base,s),F.Big.digit(1n+f,True{},q,t,s)):
  (skip1,skip2,tl) = tc
  next_digit(f,q,t,s,base,cap,width,room,lt,s1,s2,Sub.normalized(t,s,base,cap,radix,order,tl,sl),go)

def ordered_digit(+f: Nat,+q: U32,+t: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,
    +width: {L.pow2(32n) == cap : Nat},+radix: Sub.Radix<base,cap>,
    room: N.lt(Nat.add(U32.to_nat(q),1n+f),cap),lt: N.lt(Big.value(base,t),Nat.mul(2n+f,Big.value(base,s))),
    order: N.le(Big.value(base,s),Big.value(base,t)),tc: Canon.canonical(t,base),
    sc: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base),
    go: Next(f,U32.add(q,1),s,base,cap)) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),Big.value(base,s)),Big.value(base,t)),Big.value(base,s),F.Big.digit(1n+f,True{},q,t,s)):
  (s1,s2,sl) = sc
  ordered_limbs(f,q,t,s,base,cap,width,radix,room,lt,order,split(t,base,tc),s1,s2,sl,go)

# The budget bounds only the number of subtractions still needed.
def digit(f: Nat,ge: Bool,+q: U32,+t: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,
    +width: {L.pow2(32n) == cap : Nat},+radix: Sub.Radix<base,cap>,
    test: {Cmp.is_ge(Nat.cmp(Big.value(base,t),Big.value(base,s))) == ge : Bool},
    room: N.lt(Nat.add(U32.to_nat(q),f),cap),
    bound: N.lt(Big.value(base,t),Nat.mul(1n+f,Big.value(base,s))),
    tc: Canon.canonical(t,base),sc: Canon.canonical(s,base)) ->
    Digit(base,Nat.add(Nat.mul(U32.to_nat(q),Big.value(base,s)),Big.value(base,t)),Big.value(base,s),F.Big.digit(f,ge,q,t,s)):
  match f ge:
    case 0n _:
      +sval = Big.value(base,s)
      ({==},(%Equal.sym(Nat,sval,Nat.mul(1n,sval),Equal.sym(Nat,Nat.mul(1n,sval),sval,N.one_mul(sval))) : N.lt(Big.value(base,t),_); bound),tc)
    case 1n+ +p False{}:
      ({==},lt_case(Nat.cmp(Big.value(base,t),Big.value(base,s)),test),tc)
    case 1n+ +p True{}:
      ordered_digit(p,q,t,s,base,cap,width,radix,room,bound,
        N.le_of_not_lt(Big.value(base,t),Big.value(base,s),ge_case(Nat.cmp(Big.value(base,t),Big.value(base,s)),test)),
        tc,split(s,base,sc),
        +r => flag => rc => sv => fits => enough =>
          digit(p,Cmp.is_ge(F.Big.cmp(r,s)),U32.add(q,1),r,s,base,cap,width,radix,
            Equal.sym(Bool,Cmp.is_ge(F.Big.cmp(r,s)),Cmp.is_ge(Nat.cmp(Big.value(base,r),Big.value(base,s))),flag),fits,enough,rc,sv))

def DecimalDigit(+base: Nat,+t: Nat,+s: Nat,out: U32 & List<&2,U32>) -> Type:
  (+q,+r) = out
  {U32.to_nat(q) == Nat.div(t,s) : Nat} & N.lt(U32.to_nat(q),10n) &
    {Big.value(base,r) == Nat.mod(t,s) : Nat} & Canon.canonical(r,base)

def decimal_finish(+base: Nat,+t: Nat,+s: Nat,out: U32 & List<&2,U32>,pos: N.lt(0n,s),fit: N.lt(t,Nat.mul(10n,s)),
    digit: Digit(base,t,s,out)) -> DecimalDigit(base,t,s,out):
  (+q,+r) = out
  (+balance,+bound,canonical) = digit
  +m = U32.to_nat(q)
  +n = Big.value(base,r)
  +p = Nat.mul(m,s)
  +lower : N.le(p,t) = (%balance : N.le(p,_); N.le_add_right(p,n))
  (L.div_unique(s,m,n,t,pos,bound,balance),
    N.lt_of_mul_lt_mul_right(m,10n,s,N.lt_of_le_of_lt(p,t,Nat.mul(10n,s),lower,fit)),
    L.mod_unique(m,n,t,s,bound,balance),canonical)

def emitted(+base: Nat,+cap: Nat,+t: List<&2,U32>,+s: List<&2,U32>,width: {L.pow2(32n) == cap : Nat},radix: Sub.Radix<base,cap>,
    room: N.lt(10n,cap),+fit: N.lt(Big.value(base,t),Nat.mul(10n,Big.value(base,s))),pos: N.lt(0n,Big.value(base,s)),
    t_data: Canon.canonical(t,base) & Canon.canonical(t,base) & Big.limbs(t,base),
    s_data: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base)) ->
    DecimalDigit(base,Big.value(base,t),Big.value(base,s),F.Big.digit(10n,Cmp.is_ge(F.Big.cmp(t,s)),0,t,s)):
  (t_cmp,t_run,extra_t) = t_data
  (s_cmp,s_run,extra_s) = s_data
  +n = Big.value(base,t)
  +d = Big.value(base,s)
  +ge = Cmp.is_ge(F.Big.cmp(t,s))
  +model = Cmp.is_ge(Nat.cmp(n,d))
  +max = Nat.mul(11n,d)
  +wide = N.lt_of_lt_of_le(n,Nat.mul(10n,d),max,fit,N.mul_le_mul_right(10n,11n,d,{==}))
  -out = F.Big.digit(10n,ge,0,t,s)
  +budget = Nat.add(Nat.mul(0n,d),n)
  +eq = Equal.cong(Nat,Nat,x => Nat.add(x,n),Nat.mul(0n,d),0n,N.zero_mul(d))
  decimal_finish(base,n,d,F.Big.digit(10n,ge,0,t,s),pos,fit,
    shift_target(base,budget,n,d,out,eq,
      digit(10n,ge,0,t,s,base,cap,width,radix,Equal.sym(Bool,ge,model,comparison(t,s,base,t_cmp,s_cmp)),room,wide,t_run,s_run)))
