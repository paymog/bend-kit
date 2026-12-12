import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-div-proof.bend as Digit
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Scale
import ./decimal-print-scale-proof.bend as S
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-fix-proof.bend as Fix
import ./decimal-fix-normal-proof.bend as End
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

def limb_fit(+a: List<&2,U32>,+base: Nat,proof: Canon.canonical(a,base) & Canon.canonical(a,base) & Big.limbs(a,base)) -> Big.limbs(a,base):
  (unused1,unused2,limbs) = proof
  limbs

def limbs(+base: Nat,st: F.St,valid: Pick.Canonical(base,st)) -> S.valid(base,st):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      (rv,sv,pv,mv) = valid
      (limb_fit(r,base,Digit.split(r,base,rv)),limb_fit(s,base,Digit.split(s,base,sv)),
        limb_fit(mp,base,Digit.split(mp,base,pv)),limb_fit(mm,base,Digit.split(mm,base,mv)))

def canonical_times(+base: Nat,+cap: Nat,+n: Nat,+a: List<&2,U32>,radix: Fix.Radix<base,cap>,valid: Canon.canonical(a,base)) ->
    Canon.canonical(F.Big.times(n,10,a),base):
  Fix.Radix{half,word,square,ten,pos} = radix
  Scale.times(n,10,a,base,cap,half,word,square,{==},ten,pos,valid)

def canonical_scale(dir: Bool,+base: Nat,+cap: Nat,+n: Nat,st: F.St,+radix: Fix.Radix<base,cap>,valid: Pick.Canonical(base,st)) ->
    Pick.Canonical(base,F.Sh.scale(dir,n,st)):
  match dir st:
    case True{} F.St{r,+s,mp,mm}:
      (rv,sv,pv,mv) = valid
      (rv,canonical_times(base,cap,n,s,radix,sv),pv,mv)
    case False{} F.St{+r,s,+mp,+mm}:
      (rv,sv,pv,mv) = valid
      (canonical_times(base,cap,n,r,radix,rv),sv,canonical_times(base,cap,n,mp,radix,pv),canonical_times(base,cap,n,mm,radix,mv))

def Scaled(+dir: Bool,+n: Nat,+base: Nat,+st: F.St,+v: S.Ratio) -> Type:
  {S.value(base,F.Sh.scale(dir,n,st)) == S.ratio_scaled(dir,Fix.power(n),v) : S.Ratio} & Pick.Canonical(base,F.Sh.scale(dir,n,st))

def scaled_rank(+dir: Bool,+n: Nat,+base: Nat,+st: F.St,+v: S.Ratio,
    seed_rank: {S.value(base,st) == v : S.Ratio},step: S.Scaled(dir,n,base,st),
    canonical: Pick.Canonical(base,F.Sh.scale(dir,n,st))) -> Scaled(dir,n,base,st,v):
  (exact,unused) = step
  +f = Fix.power(n)
  +src = S.value(base,st)
  +mid = S.ratio_scaled(dir,f,src)
  (Equal.trans(S.Ratio,S.value(base,F.Sh.scale(dir,n,st)),mid,S.ratio_scaled(dir,f,v),exact,
    Equal.cong(S.Ratio,S.Ratio,x => S.ratio_scaled(dir,f,x),src,v,seed_rank)),canonical)

def scaled_with(+dir: Bool,+n: Nat,+base: Nat,+cap: Nat,+st: F.St,+v: S.Ratio,radix: Fix.Radix<base,cap>,
    rank: {S.value(base,st) == v : S.Ratio},proof: Pick.Canonical(base,st) & Pick.Canonical(base,st)) -> Scaled(dir,n,base,st,v):
  Fix.Radix{+half,+word,+square,+ten,+pos} = radix
  (for_rank,for_canonical) = proof
  scaled_rank(dir,n,base,st,v,rank,S.scale(dir,n,base,cap,st,half,word,square,ten,pos,limbs(base,st,for_rank)),
    canonical_scale(dir,base,cap,n,st,Fix.Radix{half,word,square,ten,pos},for_canonical))

def scaled(+dir: Bool,+n: Nat,+base: Nat,+cap: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32,
    radix: Fix.Radix<base,cap>,seed_proof: Raw(base,f,r,s,mp,mm)) ->
    Scaled(dir,n,base,raw(f,r,s,mp,mm),at(base,f,r,s,mp,mm)):
  (rank,canonical) = seed_proof
  +st = raw(f,r,s,mp,mm)
  scaled_with(dir,n,base,cap,st,at(base,f,r,s,mp,mm),radix,rank,End.copy_state(base,st,canonical))
