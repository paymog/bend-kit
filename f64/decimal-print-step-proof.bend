import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-order-proof.bend as Canon
import ./decimal-div-proof.bend as Digit
import ./decimal-limb-proof.bend as Big
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-print-interval-proof.bend as End
import ./decimal-scale-proof.bend as Scale
import ./round-remainder-proof.bend as Rem
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Output(+even: Bool,+base: Nat,+n: Nat,+s: List<&2,U32>,+mm: List<&2,U32>,+mp: List<&2,U32>,qr: U32 & List<&2,U32>) -> Type:
  (+d,+r) = qr
  Pick.Choose(base,even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,r),F.Sh.digit.fin(even,(d,r),s,mp,mm))

def digit_out(+even: Bool,+base: Nat,+cap: Nat,+n: Nat,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},cap_fit: N.lt(10n,cap),n_fit: N.lt(n,Nat.mul(10n,Big.value(base,s))),
    radix: Add.Radix<base,cap>,base_pos: N.lt(0n,base),margin: N.lt(0n,Big.value(base,mp)),
    s_valid: Canon.canonical(s,base),mp_valid: Canon.canonical(mp,base),mm_valid: Canon.canonical(mm,base),
    out: U32 & List<&2,U32>,proof: Digit.Digit(base,n,Big.value(base,s),out)) -> Output(even,base,n,s,mm,mp,out):
  (+d,+r) = out
  (+balance,fit,canonical) = proof
  +q = U32.to_nat(d)
  +den = Big.value(base,s)
  +p = Nat.mul(q,den)
  +le : N.le(p,n) = (%balance : N.le(p,_); N.le_add_right(p,Big.value(base,r)))
  +digit_fit = N.lt_of_mul_lt_mul_right(q,10n,den,N.lt_of_le_of_lt(p,n,Nat.mul(10n,den),le,n_fit))
  Pick.pick_fin(even,n,base,cap,d,r,s,mm,mp,word,cap_fit,digit_fit,radix,base_pos,balance,fit,margin,
    Digit.split(r,base,canonical),s_valid,mm_valid,mp_valid)

def digit_balance(+base: Nat,+cap: Nat,+t: List<&2,U32>,+s: List<&2,U32>,+word: {L.pow2(32n) == cap : Nat},radix: Sub.Radix<base,cap>,
    room: N.lt(10n,cap),fit: N.lt(Big.value(base,t),Nat.mul(10n,Big.value(base,s))),tc: Canon.canonical(t,base) & Canon.canonical(t,base) & Big.limbs(t,base),
    sc: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base)) ->
    Digit.Digit(base,Big.value(base,t),Big.value(base,s),F.Big.digit(10n,Cmp.is_ge(F.Big.cmp(t,s)),0,t,s)):
  (t1,t2,unused_t) = tc
  (s1,s2,unused_s) = sc
  +u = Big.value(base,t)
  +v = Big.value(base,s)
  +gate = Cmp.is_ge(F.Big.cmp(t,s))
  +model = Cmp.is_ge(Nat.cmp(u,v))
  +same = Equal.cong(Cmp,Bool,Cmp.is_ge,F.Big.cmp(t,s),Nat.cmp(u,v),Canon.cmp(t,s,base,t1,s1))
  +a = Nat.mul(10n,v)
  +b = Nat.mul(11n,v)
  +bound = N.lt_of_lt_of_le(u,a,b,fit,N.mul_le_mul_right(10n,11n,v,{==}))
  Digit.digit(10n,gate,0,t,s,base,cap,word,radix,Equal.sym(Bool,gate,model,same),room,bound,t2,s2)

def checked(+even: Bool,+base: Nat,+cap: Nat,+t: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    +word: {L.pow2(32n) == cap : Nat},+room: N.lt(10n,cap),+fit: N.lt(Big.value(base,t),Nat.mul(10n,Big.value(base,s))),
    add: Add.Radix<base,cap>,sub: Sub.Radix<base,cap>,base_pos: N.lt(0n,base),margin: N.lt(0n,Big.value(base,mp)),tc: Canon.canonical(t,base),
    s_pair: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base),mp_valid: Canon.canonical(mp,base),mm_valid: Canon.canonical(mm,base)) ->
    Output(even,base,Big.value(base,t),s,mm,mp,F.Big.digit(10n,Cmp.is_ge(F.Big.cmp(t,s)),0,t,s)):
  (s1,s2,sl) = s_pair
  +n = Big.value(base,t)
  digit_out(even,base,cap,n,s,mp,mm,word,room,fit,add,base_pos,margin,s1,mp_valid,mm_valid,
    F.Big.digit(10n,Cmp.is_ge(F.Big.cmp(t,s)),0,t,s),digit_balance(base,cap,t,s,word,sub,room,fit,Digit.split(t,base,tc),Digit.split(s,base,s2)))

def Ten(+base: Nat,+xs: List<&2,U32>) -> Type:
  {Big.value(base,F.Big.mul1(xs,10,0)) == Nat.mul(Big.value(base,xs),10n) : Nat} & Canon.canonical(F.Big.mul1(xs,10,0),base)

def ten_out(+base: Nat,+xs: List<&2,U32>,out: Scale.Scaled(base,xs,10,0)) -> Ten(base,xs):
  (e,canon) = out
  ((%N.add_zero(Nat.mul(Big.value(base,xs),10n)) : {Big.value(base,F.Big.mul1(xs,10,0)) == _ : Nat}; e),canon)

def ten(+base: Nat,+cap: Nat,+xs: List<&2,U32>,radix: Add.Radix<base,cap>,room: N.le(10n,base),pos: N.lt(0n,base),valid: Canon.canonical(xs,base)) ->
    Ten(base,xs):
  Add.Radix{width,word,square,three} = radix
  ten_out(base,xs,Scale.mul1(xs,10,0,base,cap,width,word,square,{==},room,pos,valid))

def scaled_fit(+x: Nat,+y: Nat,lt: N.lt(x,y)) -> N.lt(Nat.mul(x,10n),Nat.mul(10n,y)):
  %Equal.sym(Nat,Nat.mul(10n,y),Nat.mul(y,10n),N.mul_comm(10n,y)) : N.lt(Nat.mul(x,10n),_)
  %N.add_zero(Nat.mul(x,10n)) : N.lt(_,Nat.mul(y,10n))
  Rem.rem_lt(10n,x,0n,y,lt,{==})

type Emission<-even: Bool,-base: Nat,-r: List<&2,U32>,-s: List<&2,U32>,-mp: List<&2,U32>,-mm: List<&2,U32>> is Type:
  Emission{remainder: List<&2,U32>,
    decision: Pick.Choose(base,even,Nat.mul(Big.value(base,r),10n),Big.value(base,s),Nat.mul(Big.value(base,mm),10n),Nat.mul(Big.value(base,mp),10n),
      Big.value(base,remainder),F.Sh.digit(even,F.St{r,s,mp,mm}))}

def close_step(+even: Bool,+base: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    +n_eq: {Big.value(base,F.Big.mul1(r,10,0)) == Nat.mul(Big.value(base,r),10n) : Nat},
    m_eq: {Big.value(base,F.Big.mul1(mm,10,0)) == Nat.mul(Big.value(base,mm),10n) : Nat},
    p_eq: {Big.value(base,F.Big.mul1(mp,10,0)) == Nat.mul(Big.value(base,mp),10n) : Nat},
    qr: U32 & List<&2,U32>,
    actual: {F.Sh.digit(even,F.St{r,s,mp,mm}) == F.Sh.digit.fin(even,qr,s,F.Big.mul1(mp,10,0),F.Big.mul1(mm,10,0)) : F.Dig},
    proof: Output(even,base,Big.value(base,F.Big.mul1(r,10,0)),s,F.Big.mul1(mm,10,0),F.Big.mul1(mp,10,0),qr)) ->
    Emission<even,base,r,s,mp,mm>:
  (+d,+rem) = qr
  +a = F.Sh.digit(even,F.St{r,s,mp,mm})
  +b = F.Sh.digit.fin(even,(d,rem),s,F.Big.mul1(mp,10,0),F.Big.mul1(mm,10,0))
  +x = Big.value(base,F.Big.mul1(r,10,0))
  +y = Big.value(base,F.Big.mul1(mm,10,0))
  +z = Big.value(base,F.Big.mul1(mp,10,0))
  +den = Big.value(base,s)
  +tail = Big.value(base,rem)
  Emission{rem,
    (%Equal.sym(F.Dig,a,b,actual) : Pick.Choose(base,even,Nat.mul(Big.value(base,r),10n),den,Nat.mul(Big.value(base,mm),10n),Nat.mul(Big.value(base,mp),10n),tail,_)
     %n_eq : Pick.Choose(base,even,_,den,Nat.mul(Big.value(base,mm),10n),Nat.mul(Big.value(base,mp),10n),tail,b)
     %m_eq : Pick.Choose(base,even,x,den,_,Nat.mul(Big.value(base,mp),10n),tail,b)
     %p_eq : Pick.Choose(base,even,x,den,y,_,tail,b)
     proof)}

def from_tens(+even: Bool,+base: Nat,+cap: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(10n,cap),add: Add.Radix<base,cap>,sub: Sub.Radix<base,cap>,base_pos: N.lt(0n,base),
    fit: N.lt(Big.value(base,r),Big.value(base,s)),margin: N.lt(0n,Big.value(base,mp)),s_valid: Canon.canonical(s,base),
    r_ten: Ten(base,r),mp_ten: Ten(base,mp),mm_ten: Ten(base,mm)) -> Emission<even,base,r,s,mp,mm>:
  (+r_eq,rc) = r_ten
  (+mp_eq,mc) = mp_ten
  (mm_eq,nc) = mm_ten
  +t = F.Big.mul1(r,10,0)
  +p = F.Big.mul1(mp,10,0)
  +m = F.Big.mul1(mm,10,0)
  +x = Big.value(base,r)
  +y = Big.value(base,s)
  +v = Big.value(base,mp)
  q = F.Big.digit(10n,Cmp.is_ge(F.Big.cmp(t,s)),0,t,s)
  +ok : N.lt(Big.value(base,t),Nat.mul(10n,y)) =
    (%Equal.sym(Nat,Big.value(base,t),Nat.mul(x,10n),r_eq) : N.lt(_,Nat.mul(10n,y)); scaled_fit(x,y,fit))
  +pm : N.lt(0n,Big.value(base,p)) =
    (%Equal.sym(Nat,Big.value(base,p),Nat.mul(v,10n),mp_eq) : N.lt(0n,_)
     %N.add_zero(Nat.mul(v,10n)) : N.lt(0n,_)
     Scale.small_product(v,10n,0n,margin,{==}))
  close_step(even,base,r,s,mp,mm,r_eq,mm_eq,mp_eq,q,{==},
    checked(even,base,cap,t,s,p,m,word,room,ok,add,sub,base_pos,pm,rc,Digit.split(s,base,s_valid),mc,nc))

def step(+even: Bool,+base: Nat,+cap: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(10n,cap),+add: Add.Radix<base,cap>,sub: Sub.Radix<base,cap>,
    +base_pos: N.lt(0n,base),+ten_fit: N.le(10n,base),fit: N.lt(Big.value(base,r),Big.value(base,s)),margin: N.lt(0n,Big.value(base,mp)),
    rc: Canon.canonical(r,base),sc: Canon.canonical(s,base),pc: Canon.canonical(mp,base),mc: Canon.canonical(mm,base)) -> Emission<even,base,r,s,mp,mm>:
  from_tens(even,base,cap,r,s,mp,mm,word,room,add,sub,base_pos,fit,margin,sc,
    ten(base,cap,r,add,ten_fit,base_pos,rc),ten(base,cap,mp,add,ten_fit,base_pos,pc),ten(base,cap,mm,add,ten_fit,base_pos,mc))

def LastDigit(+out: F.Dig) -> Type:
  Sigma<&2,&1,U32,d => {out == F.Last{d} : F.Dig}>

def wide_result(+base: Nat,+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+r: Nat,out: F.Dig,
    wide: N.lt(s,Nat.add(mm,mp)),decision: Pick.Choose(base,even,n,s,mm,mp,r,out)) -> LastDigit(out):
  match out:
    case F.Last{+d}: (d,{==})
    case F.More{d,st}:
      Pick.Continue{lo,hi,shape,balance,fit,digit,valid} = decision
      Empty.absurd(LastDigit(F.More{d,st}),
        N.lt_irrefl(s)(N.lt_of_lt_of_le(s,Nat.add(mm,mp),s,wide,End.no_candidate(even,r,mm,mp,s,lo,hi))))

def stop_wide(+even: Bool,+base: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    wide: N.lt(Big.value(base,s),Nat.add(Nat.mul(Big.value(base,mm),10n),Nat.mul(Big.value(base,mp),10n))),
    tick: Emission<even,base,r,s,mp,mm>) -> LastDigit(F.Sh.digit(even,F.St{r,s,mp,mm})):
  Emission{remainder,decision} = tick
  wide_result(base,even,Nat.mul(Big.value(base,r),10n),Big.value(base,s),Nat.mul(Big.value(base,mm),10n),Nat.mul(Big.value(base,mp),10n),
    Big.value(base,remainder),F.Sh.digit(even,F.St{r,s,mp,mm}),wide,decision)
