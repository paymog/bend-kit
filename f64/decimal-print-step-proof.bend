import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-order-proof.bend as Canon
import ./decimal-div-proof.bend as Digit
import ./decimal-limb-proof.bend as Big
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Output(+even: Bool,+base: Nat,+n: Nat,+s: List<&2,U32>,+mm: List<&2,U32>,+mp: List<&2,U32>,qr: U32 & List<&2,U32>) -> Type:
  (+d,+r) = qr
  Pick.Choose(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,r),F.Sh.digit.fin(even,(d,r),s,mp,mm))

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
