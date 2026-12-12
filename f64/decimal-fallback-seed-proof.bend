import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-div-proof.bend as Digit
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Scale
import ./decimal-print-scale-proof.bend as S
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-fix-proof.bend as Fix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def one() -> List<&2,U32>:
  Con{1,Nil{}}

def raw(+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32) -> F.St:
  F.St{F.Big.shl(f,r),F.Big.shl(one(),s),F.Big.shl(one(),mp),F.Big.shl(one(),mm)}

def power(+k: U32) -> Nat:
  L.pow2(U32.to_nat(k))

def at(+base: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32) -> S.Ratio:
  S.Ratio{Nat.mul(Big.value(base,f),power(r)),power(s),power(mp),power(mm)}

def one_rank(+base: Nat) -> {Big.value(base,one()) == 1n : Nat}:
  %Equal.sym(Nat,Nat.mul(0n,base),0n,N.zero_mul(base)) : {Nat.add(_,1n) == 1n : Nat}
  {==}

def one_canonical(+base: Nat,fit: N.le(10n,base)) -> Canon.canonical(one(),base):
  (N.lt_of_lt_of_le(1n,10n,base,{==},fit),(%one_rank(base) : N.lt(0n,_); {==}),Unit{})

def Shift(+base: Nat,+f: List<&2,U32>,+k: U32) -> Type:
  {Big.value(base,F.Big.shl(f,k)) == Nat.mul(Big.value(base,f),power(k)) : Nat} & Canon.canonical(F.Big.shl(f,k),base)

def shift_rank(+base: Nat,+f: List<&2,U32>,+k: U32,
    proof: {Big.value(base,F.Big.shl(f,k)) == Nat.mul(Big.value(base,f),power(k)) : Nat} & Big.limbs(F.Big.shl(f,k),base)) ->
    {Big.value(base,F.Big.shl(f,k)) == Nat.mul(Big.value(base,f),power(k)) : Nat}:
  (eq,unused) = proof
  eq

def shift_out(+base: Nat,+cap: Nat,+f: List<&2,U32>,+k: U32,radix: Fix.Radix<base,cap>,
    proof: Canon.canonical(f,base) & Canon.canonical(f,base) & Big.limbs(f,base)) -> Shift(base,f,k):
  Fix.Radix{+half,+word,+square,ten,+pos} = radix
  (once,canonical,limbs) = proof
  (shift_rank(base,f,k,Big.shl(f,k,base,cap,half,word,square,pos,limbs)),Scale.shl(f,k,base,cap,half,word,square,pos,canonical))

def shift(+base: Nat,+cap: Nat,+f: List<&2,U32>,+k: U32,radix: Fix.Radix<base,cap>,valid: Canon.canonical(f,base)) -> Shift(base,f,k):
  shift_out(base,cap,f,k,radix,Digit.split(f,base,valid))

def one_shift(+base: Nat,+k: U32,proof: Shift(base,one(),k)) ->
    {Big.value(base,F.Big.shl(one(),k)) == power(k) : Nat} & Canon.canonical(F.Big.shl(one(),k),base):
  (eq,valid) = proof
  +p = power(k)
  +a = Big.value(base,one())
  (Equal.trans(Nat,Big.value(base,F.Big.shl(one(),k)),Nat.mul(a,p),p,eq,
    Equal.trans(Nat,Nat.mul(a,p),Nat.mul(1n,p),p,Equal.cong(Nat,Nat,x => Nat.mul(x,p),a,1n,one_rank(base)),N.one_mul(p))),valid)

def unit(+base: Nat,+cap: Nat,+k: U32,+radix: Fix.Radix<base,cap>) ->
    {Big.value(base,F.Big.shl(one(),k)) == power(k) : Nat} & Canon.canonical(F.Big.shl(one(),k),base):
  Fix.Radix{half,word,square,+ten,pos} = radix
  one_shift(base,k,shift(base,cap,one(),k,Fix.Radix{half,word,square,ten,pos},one_canonical(base,ten)))

def Raw(+base: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32) -> Type:
  {S.value(base,raw(f,r,s,mp,mm)) == at(base,f,r,s,mp,mm) : S.Ratio} & Pick.Canonical(base,raw(f,r,s,mp,mm))

def combine(+base: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32,rs: Shift(base,f,r),
    ds: {Big.value(base,F.Big.shl(one(),s)) == power(s) : Nat} & Canon.canonical(F.Big.shl(one(),s),base),
    us: {Big.value(base,F.Big.shl(one(),mp)) == power(mp) : Nat} & Canon.canonical(F.Big.shl(one(),mp),base),
    ls: {Big.value(base,F.Big.shl(one(),mm)) == power(mm) : Nat} & Canon.canonical(F.Big.shl(one(),mm),base)) -> Raw(base,f,r,s,mp,mm):
  (re,rv) = rs
  (se,sv) = ds
  (pe,pv) = us
  (me,mv) = ls
  +a = Big.value(base,F.Big.shl(f,r))
  +b = Big.value(base,F.Big.shl(one(),s))
  +c = Big.value(base,F.Big.shl(one(),mp))
  +d = Big.value(base,F.Big.shl(one(),mm))
  +nr = Nat.mul(Big.value(base,f),power(r))
  +ns = power(s)
  +np = power(mp)
  ((%re : {S.Ratio{a,b,c,d} == S.Ratio{_,ns,np,power(mm)} : S.Ratio}
    %se : {S.Ratio{a,b,c,d} == S.Ratio{a,_,np,power(mm)} : S.Ratio}
    %pe : {S.Ratio{a,b,c,d} == S.Ratio{a,b,_,power(mm)} : S.Ratio}
    Equal.cong(Nat,S.Ratio,x => S.Ratio{a,b,c,x},d,power(mm),me)),(rv,sv,pv,mv))

def seed(+base: Nat,+cap: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32,+radix: Fix.Radix<base,cap>,valid: Canon.canonical(f,base)) ->
    Raw(base,f,r,s,mp,mm):
  combine(base,f,r,s,mp,mm,shift(base,cap,f,r,radix,valid),unit(base,cap,s,radix),unit(base,cap,mp,radix),unit(base,cap,mm,radix))
