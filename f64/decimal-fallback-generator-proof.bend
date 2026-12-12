import Base
import ./f64.bend as F
import ./decimal-fix-proof.bend as Fix
import ./decimal-fix-normal-proof.bend as End
import ./decimal-width-proof.bend as Width
import ./decimal-generator-proof.bend as Gen
import ./decimal-print-scale-proof.bend as S
import ./decimal-large-shift-proof.bend as Large
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-print-pick-proof.bend as Pick
import bend-mathlib@0.8.0.0/nat.bend as N

type Margin<-mm: Nat,-mp: Nat,-m: Nat,-q: Nat> is Data:
  Ordinary{same: {mm == mp : Nat},fit: N.lt(m,q)}
  Asymmetric{positive: N.lt(0n,mm),fit: N.lt(Nat.double(m),q)}

type Shape<-m: Nat,-q: Nat,-ratio: S.Ratio> is Data:
  Shape{r: Nat,s: Nat,mp: Nat,mm: Nat,rank: {ratio == S.Ratio{r,s,mp,mm} : S.Ratio},
    center: {r == Nat.mul(Nat.double(m),mp) : Nat},upper: N.lt(0n,mp),margin: Margin<mm,mp,m,q>}

def scale_margin(+mm: Nat,+mp: Nat,+m: Nat,+q: Nat,+factor: Nat,pos: N.lt(0n,factor),margin: Margin<mm,mp,m,q>) ->
    Margin<Nat.mul(mm,factor),Nat.mul(mp,factor),m,q>:
  match margin:
    case Ordinary{same,fit}:
      Ordinary{Equal.cong(Nat,Nat,x => Nat.mul(x,factor),mm,mp,same),fit}
    case Asymmetric{positive,fit}:
      Asymmetric{Large.product_positive(mm,factor,positive,pos),fit}

def scaled_center(+r: Nat,+mp: Nat,+m: Nat,+factor: Nat,rank: {r == Nat.mul(Nat.double(m),mp) : Nat}) ->
    {Nat.mul(r,factor) == Nat.mul(Nat.double(m),Nat.mul(mp,factor)) : Nat}:
  %Equal.sym(Nat,r,Nat.mul(Nat.double(m),mp),rank) : {Nat.mul(_,factor) == Nat.mul(Nat.double(m),Nat.mul(mp,factor)) : Nat}
  N.mul_assoc(Nat.double(m),mp,factor)

def scale(dir: Bool,+m: Nat,+q: Nat,+v: S.Ratio,+factor: Nat,+pos: N.lt(0n,factor),shape: Shape<m,q,v>) ->
    Shape<m,q,S.ratio_scaled(dir,factor,v)>:
  match dir:
    case True{}:
      Shape{+r,+s,+mp,+mm,rank,eq,upper,margin} = shape
      +target : S.Ratio = S.Ratio{r,s,mp,mm}
      Shape{r,Nat.mul(s,factor),mp,mm,Equal.cong(S.Ratio,S.Ratio,x => S.ratio_scaled(True{},factor,x),v,target,rank),eq,upper,margin}
    case False{}:
      Shape{+r,+s,+mp,+mm,rank,eq,upper,margin} = shape
      +target : S.Ratio = S.Ratio{r,s,mp,mm}
      Shape{Nat.mul(r,factor),s,Nat.mul(mp,factor),Nat.mul(mm,factor),Equal.cong(S.Ratio,S.Ratio,x => S.ratio_scaled(False{},factor,x),v,target,rank),
        scaled_center(r,mp,m,factor,eq),Large.product_positive(mp,factor,upper,pos),scale_margin(mm,mp,m,q,factor,pos,margin)}

def transport(+m: Nat,+q: Nat,+v: S.Ratio,+w: S.Ratio,eq: {v == w : S.Ratio},shape: Shape<m,q,w>) -> Shape<m,q,v>:
  %Equal.sym(S.Ratio,v,w,eq) : Shape<m,q,_>
  shape

def slack(+r: Nat,+mm: Nat,+mp: Nat,+m: Nat,+q: Nat,pos: N.lt(0n,q),upper: N.lt(0n,mp),rank: {r == Nat.mul(Nat.double(m),mp) : Nat},
    margin: Margin<mm,mp,m,q>) -> N.lt(Nat.add(r,mp),Nat.mul(Nat.add(mm,mp),q)):
  match margin:
    case Ordinary{same,fit}: Width.ordinary(r,mm,mp,m,q,upper,fit,rank,same)
    case Asymmetric{positive,fit}: Width.asymmetric(r,mm,mp,m,q,positive,pos,fit,rank)

def normal_digits(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+r: Nat,+s: Nat,+mp: Nat,+mm: Nat,+q: Nat,+st: F.St,
    +gen: Gen.Radix<base,cap>,+rank: {S.value(base,st) == S.Ratio{r,s,mp,mm} : S.Ratio},pow: {Nat.pow(10n,f) == q : Nat},
    +lo: {End.limit(even,S.Ratio{r,s,mp,mm}) == False{} : Bool},hi: {End.enough(even,S.Ratio{r,s,mp,mm}) == True{} : Bool},
    +upper: N.lt(0n,mp),room: N.lt(Nat.add(r,mp),Nat.mul(Nat.add(mm,mp),q)),valid: Pick.Canonical(base,st)) -> Gen.ProofAt(f,base,even,st):
  +a = Nat.add(r,mp)
  +ratio : S.Ratio = S.Ratio{r,s,mp,mm}
  +center = End.center_lt(r,s,mp,upper,End.limit_le(even,a,s,lo))
  +ceiling = End.enough_le(even,Nat.mul(a,10n),s,hi)
  Gen.generated(f,base,cap,even,st,gen,Gen.ready_for(base,even,st,ratio,rank,Gen.Bounds{center,upper,lo},valid),
    Gen.width_for(f,base,st,ratio,rank,Width.fuel(f,r,s,mm,mp,q,pow,ceiling,room)))

def generated(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+m: Nat,+q: Nat,p: F.St & U32,+gen: Gen.Radix<base,cap>,
    pow: {Nat.pow(10n,f) == q : Nat},positive: N.lt(0n,q),normal: End.Normal(base,even,p),shape: Shape<m,q,Fix.at(base,p)>) ->
    Gen.ProofAt(f,base,even,Fix.state(p)):
  match p:
    case Tuple{+st,k}:
      (lo,hi,canonical) = normal
      Shape{+r,+s,+mp,+mm,+rank,center,+upper,margin} = shape
      normal_digits(f,base,cap,even,r,s,mp,mm,q,st,gen,rank,pow,
        (%rank : {End.limit(even,_) == False{} : Bool}; lo),(%rank : {End.enough(even,_) == True{} : Bool}; hi),
        upper,slack(r,mm,mp,m,q,positive,upper,center,margin),canonical)

def fixed_shape(+base: Nat,+st: F.St,+k: U32,+m: Nat,+q: Nat,out: F.St & U32,
    trace: Fix.Fixed<base,st,k,out>,shape: Shape<m,q,S.value(base,st)>) -> Shape<m,q,Fix.at(base,out)>:
  Fix.Fixed{+up,+down,up_room,down_room,index,rank,limbs} = trace
  +a = Fix.power(up)
  +b = Fix.power(down)
  +initial = S.value(base,st)
  +mid = S.ratio_scaled(True{},a,initial)
  +done = S.ratio_scaled(False{},b,mid)
  transport(m,q,Fix.at(base,out),done,rank,
    scale(False{},m,q,mid,b,Pow.power_pos(down,10n,{==}),scale(True{},m,q,initial,a,Pow.power_pos(up,10n,{==}),shape)))
