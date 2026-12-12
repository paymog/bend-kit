import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Ratio is Data:
  Ratio{numerator: Nat,denominator: Nat,upper: Nat,lower: Nat}

def value(+base: Nat,st: F.St) -> Ratio:
  match st:
    case F.St{r,s,mp,mm}: Ratio{Big.value(base,r),Big.value(base,s),Big.value(base,mp),Big.value(base,mm)}

def valid(+base: Nat,st: F.St) -> Type:
  match st:
    case F.St{r,s,mp,mm}: Big.limbs(r,base) & Big.limbs(s,base) & Big.limbs(mp,base) & Big.limbs(mm,base)

def ratio_scaled(pos: Bool,+factor: Nat,v: Ratio) -> Ratio:
  match pos v:
    case True{} Ratio{r,s,mp,mm}: Ratio{r,Nat.mul(s,factor),mp,mm}
    case False{} Ratio{r,s,mp,mm}: Ratio{Nat.mul(r,factor),s,Nat.mul(mp,factor),Nat.mul(mm,factor)}

def Scaled(+pos: Bool,+n: Nat,+base: Nat,+st: F.St) -> Type:
  {value(base,F.Sh.scale(pos,n,st)) == ratio_scaled(pos,Nat.pow(U32.to_nat(10),n),value(base,st)) : Ratio} & valid(base,F.Sh.scale(pos,n,st))

def scale_den(+base: Nat,+n: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    rv: Big.limbs(r,base),pv: Big.limbs(mp,base),mv: Big.limbs(mm,base),times: Big.Times(n,10,s,base)) -> Scaled(True{},n,base,F.St{r,s,mp,mm}):
  (eq,sv) = times
  (Equal.cong(Nat,Ratio,x => Ratio{Big.value(base,r),x,Big.value(base,mp),Big.value(base,mm)},
    Big.value(base,F.Big.times(n,10,s)),Nat.mul(Big.value(base,s),Nat.pow(U32.to_nat(10),n)),eq),(rv,sv,pv,mv))

def scale_num(+base: Nat,+n: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,sv: Big.limbs(s,base),
    r_times: Big.Times(n,10,r,base),p_times: Big.Times(n,10,mp,base),m_times: Big.Times(n,10,mm,base)) -> Scaled(False{},n,base,F.St{r,s,mp,mm}):
  (re,rv) = r_times
  (pe,pv) = p_times
  (me,mv) = m_times
  +p = Nat.pow(U32.to_nat(10),n)
  +nr = Nat.mul(Big.value(base,r),p)
  +np = Nat.mul(Big.value(base,mp),p)
  +nm = Nat.mul(Big.value(base,mm),p)
  +sr = Big.value(base,F.Big.times(n,10,r))
  +sp = Big.value(base,F.Big.times(n,10,mp))
  +sm = Big.value(base,F.Big.times(n,10,mm))
  +d = Big.value(base,s)
  ((%Equal.sym(Nat,sr,nr,re) : {Ratio{_,d,sp,sm} == Ratio{nr,d,np,nm} : Ratio}
    %Equal.sym(Nat,sp,np,pe) : {Ratio{nr,d,_,sm} == Ratio{nr,d,np,nm} : Ratio}
    Equal.cong(Nat,Ratio,x => Ratio{nr,d,np,x},sm,nm,me)),(rv,sv,pv,mv))

def scale(pos: Bool,+n: Nat,+base: Nat,+cap: Nat,st: F.St,+radix: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},
    +square: {cap == Nat.mul(base,base) : Nat},+ten: N.le(10n,base),+positive: N.lt(0n,base),limbs: valid(base,st)) -> Scaled(pos,n,base,st):
  match pos st:
    case True{} F.St{r,+s,mp,mm}:
      (rv,sv,pv,mv) = limbs
      scale_den(base,n,r,s,mp,mm,rv,pv,mv,Big.times(n,10,s,base,cap,radix,word,square,ten,positive,sv))
    case False{} F.St{+r,s,+mp,+mm}:
      (rv,sv,pv,mv) = limbs
      scale_num(base,n,r,s,mp,mm,sv,Big.times(n,10,r,base,cap,radix,word,square,ten,positive,rv),
        Big.times(n,10,mp,base,cap,radix,word,square,ten,positive,pv),Big.times(n,10,mm,base,cap,radix,word,square,ten,positive,mv))
