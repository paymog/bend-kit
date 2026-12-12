import Base
import ./f64.bend as F
import ./decimal-print-interval-proof.bend as End
import ./decimal-neighbors-proof.bend as Interval
import ./decimal-limb-proof.bend as Big
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-print-step-proof.bend as Step
import ./decimal-add-proof.bend as Add
import ./decimal-sub-proof.bend as Sub
import ./decimal-order-proof.bend as Canon
import ./decimal-large-shift-proof.bend as Large
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-print-digit-width-proof.bend as DigitWidth
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def grid(ds: List<&2,U32>) -> Nat:
  match ds:
    case Nil{}: 1n
    case Con{d,t}: Nat.mul(10n,grid(t))

def digits(ds: List<&2,U32>) -> Nat:
  match ds:
    case Nil{}: 0n
    case Con{d,+t}: Nat.add(Nat.mul(U32.to_nat(d),grid(t)),digits(t))

def Contains(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+ds: List<&2,U32>) -> Type:
  Interval.Contains(even,Nat.mul(r,grid(ds)),s,Nat.mul(mm,grid(ds)),Nat.mul(mp,grid(ds)),digits(ds))

def distribute(+prefix: Nat,+scaled: Nat,+margin: Nat) ->
    {Nat.add(prefix,Nat.add(scaled,margin)) == Nat.add(Nat.add(prefix,scaled),margin) : Nat}:
  Equal.sym(Nat,Nat.add(Nat.add(prefix,scaled),margin),Nat.add(prefix,Nat.add(scaled,margin)),N.add_assoc(prefix,scaled,margin))

def translation(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: Nat,+term: Nat,proof: Interval.Contains(even,n,s,mm,mp,d)) ->
    {End.below(even,Nat.add(term,n),Nat.add(Nat.add(term,Nat.mul(d,s)),mm)) == True{} : Bool} &
    {End.below(even,Nat.add(term,Nat.mul(d,s)),Nat.add(Nat.add(term,n),mp)) == True{} : Bool}:
  (lo,hi) = proof
  ((%distribute(term,Nat.mul(d,s),mm) : {End.below(even,Nat.add(term,n),_) == True{} : Bool};
    Interval.add(even,n,Nat.add(Nat.mul(d,s),mm),term,lo)),
   (%distribute(term,n,mp) : {End.below(even,Nat.add(term,Nat.mul(d,s)),_) == True{} : Bool};
    Interval.add(even,Nat.mul(d,s),Nat.add(n,mp),term,hi)))

def prefix_balance(+d: Nat,+s: Nat,+r: Nat,+n: Nat,+p: Nat,eq: {Nat.add(Nat.mul(d,s),r) == n : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(d,p),s),Nat.mul(r,p)) == Nat.mul(n,p) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.mul(d,p),s),Nat.mul(Nat.mul(d,s),p),Big.product_order(d,p,s)) :
    {Nat.add(_,Nat.mul(r,p)) == Nat.mul(n,p) : Nat}
  %N.add_mul(Nat.mul(d,s),r,p) : {_ == Nat.mul(n,p) : Nat}
  Equal.cong(Nat,Nat,u => Nat.mul(u,p),Nat.add(Nat.mul(d,s),r),n,eq)

def prefix(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+r: Nat,+d: Nat,+p: Nat,+tail: Nat,
    eq: {Nat.add(Nat.mul(d,s),r) == n : Nat},proof: Interval.Contains(even,Nat.mul(r,p),s,Nat.mul(mm,p),Nat.mul(mp,p),tail)) ->
    Interval.Contains(even,Nat.mul(n,p),s,Nat.mul(mm,p),Nat.mul(mp,p),Nat.add(Nat.mul(d,p),tail)):
  +a = Nat.mul(r,p)
  +b = Nat.mul(mm,p)
  +c = Nat.mul(mp,p)
  +x = Nat.mul(Nat.mul(d,p),s)
  +y = Nat.mul(Nat.add(Nat.mul(d,p),tail),s)
  +as_num = Nat.add(x,a)
  +form = N.add_mul(Nat.mul(d,p),tail,s)
  %prefix_balance(d,s,r,n,p,eq) : Interval.Contains(even,_,s,b,c,Nat.add(Nat.mul(d,p),tail))
  %Equal.sym(Nat,y,Nat.add(x,Nat.mul(tail,s)),form) :
    {End.below(even,as_num,Nat.add(_,b)) == True{} : Bool} &
    {End.below(even,_,Nat.add(as_num,c)) == True{} : Bool}
  translation(even,a,s,b,c,tail,x,proof)

def ten_fold(+x: Nat,+p: Nat) -> {Nat.mul(Nat.mul(x,10n),p) == Nat.mul(x,Nat.mul(10n,p)) : Nat}:
  N.mul_assoc(x,10n,p)

def prepend(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rem: Nat,+d: U32,+tail: List<&2,U32>,
    balance: {Nat.add(Nat.mul(U32.to_nat(d),s),rem) == Nat.mul(r,10n) : Nat},
    child: Contains(even,rem,s,Nat.mul(mm,10n),Nat.mul(mp,10n),tail)) ->
    Contains(even,r,s,mm,mp,Con{d,tail}):
  +p = grid(tail)
  +n = digits(Con{d,tail})
  %ten_fold(r,p) : Interval.Contains(even,_,s,Nat.mul(mm,Nat.mul(10n,p)),Nat.mul(mp,Nat.mul(10n,p)),n)
  %ten_fold(mm,p) : Interval.Contains(even,Nat.mul(Nat.mul(r,10n),p),s,_,Nat.mul(mp,Nat.mul(10n,p)),n)
  %ten_fold(mp,p) : Interval.Contains(even,Nat.mul(Nat.mul(r,10n),p),s,Nat.mul(Nat.mul(mm,10n),p),_,n)
  prefix(even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),rem,U32.to_nat(d),p,digits(tail),balance,child)

def single(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: U32,
    proof: Interval.Contains(even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),U32.to_nat(d))) ->
    Contains(even,r,s,mm,mp,Con{d,Nil{}}):
  +v = U32.to_nat(d)
  %N.add_zero_sym(Nat.mul(v,1n)) : Interval.Contains(even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),_)
  %Equal.sym(Nat,Nat.mul(v,1n),v,N.mul_one(v)) : Interval.Contains(even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),_)
  proof

def Checked(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+ds: List<&2,U32>) -> Type:
  Contains(even,r,s,mm,mp,ds) & Replay.digits(ds)

def checked_single(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: U32,
    gate: {End.above(even,Nat.add(r,mp),s) == False{} : Bool},proof: Interval.Contains(even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),U32.to_nat(d))) ->
    Checked(even,r,s,mm,mp,Con{d,Nil{}}):
  (lo,+hi) = proof
  (single(even,r,s,mm,mp,d,(lo,hi)),(DigitWidth.limit(even,r,mp,s,U32.to_nat(d),gate,hi),Unit{}))

def GridProof(+even: Bool,ratio: Sc.Ratio,+ds: List<&2,U32>) -> Type:
  match ratio:
    case Sc.Ratio{r,s,mp,mm}: Checked(even,r,s,mm,mp,ds)

def Gate(+even: Bool,ratio: Sc.Ratio) -> Type:
  match ratio:
    case Sc.Ratio{r,s,mp,_}: {End.above(even,Nat.add(r,mp),s) == False{} : Bool}

type Bounds<-even: Bool,-r: Nat,-s: Nat,-mp: Nat> is Data:
  Bounds{center: N.lt(r,s),margin: N.lt(0n,mp),gate: {End.above(even,Nat.add(r,mp),s) == False{} : Bool}}

def Good(+even: Bool,ratio: Sc.Ratio) -> Data:
  match ratio:
    case Sc.Ratio{r,s,mp,_}: Bounds<even,r,s,mp>

def Ready(+base: Nat,+even: Bool,+st: F.St) -> Type:
  Good(even,Sc.value(base,st)) & Pick.Canonical(base,st)

def Wide(+f: Nat,ratio: Sc.Ratio) -> Type:
  match ratio:
    case Sc.Ratio{r,s,mp,mm}: N.lt(s,Nat.mul(Nat.add(mm,mp),Nat.pow(10n,1n+f)))

def ten_wide(+mm: Nat,+mp: Nat,+s: Nat,wide: N.lt(s,Nat.mul(Nat.add(mm,mp),Nat.pow(10n,1n)))) ->
    N.lt(s,Nat.add(Nat.mul(mm,10n),Nat.mul(mp,10n))):
  %N.add_mul(mm,mp,10n) : N.lt(s,_)
  wide

def follow_wide(+f: Nat,+mm: Nat,+mp: Nat,+s: Nat,wide: Wide(1n+f,Sc.Ratio{0n,s,mp,mm})) ->
    Wide(f,Sc.Ratio{0n,s,Nat.mul(mp,10n),Nat.mul(mm,10n)}):
  +p = Nat.pow(10n,1n+f)
  +a = Nat.add(mm,mp)
  %N.add_mul(mm,mp,10n) : N.lt(s,Nat.mul(_,p))
  %Equal.sym(Nat,Nat.mul(Nat.mul(a,10n),p),Nat.mul(a,Nat.mul(10n,p)),N.mul_assoc(a,10n,p)) : N.lt(s,_)
  wide

def ready_for(+base: Nat,+even: Bool,+st: F.St,+ratio: Sc.Ratio,shape: {Sc.value(base,st) == ratio : Sc.Ratio},
    good: Good(even,ratio),canonical: Pick.Canonical(base,st)) -> Ready(base,even,st):
  ((%Equal.sym(Sc.Ratio,Sc.value(base,st),ratio,shape) : Good(even,_); good),canonical)

def width_for(+f: Nat,+base: Nat,+st: F.St,+ratio: Sc.Ratio,shape: {Sc.value(base,st) == ratio : Sc.Ratio},
    width: Wide(f,ratio)) -> Wide(f,Sc.value(base,st)):
  %Equal.sym(Sc.Ratio,Sc.value(base,st),ratio,shape) : Wide(f,_)
  width

def ProofAt(+f: Nat,+base: Nat,+even: Bool,+st: F.St) -> Type:
  GridProof(even,Sc.value(base,st),F.Sh.gen(1n+f,even,F.Sh.digit(even,st)))

def Recur(+f: Nat,+base: Nat,+even: Bool) -> Type:
  @+st: F.St -> Ready(base,even,st) -> Wide(f,Sc.value(base,st)) -> ProofAt(f,base,even,st)

def at_last_tick(+base: Nat,+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rem: Nat,out: F.Dig,wide: Wide(0n,Sc.Ratio{r,s,mp,mm}),
    gate: Gate(even,Sc.Ratio{r,s,mp,mm}),cert: Pick.Choose(base,even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),rem,out)) ->
    Checked(even,r,s,mm,mp,F.Sh.gen(1n,even,out)):
  match out:
    case F.Last{d}: checked_single(even,r,s,mm,mp,d,gate,cert)
    case F.More{+d,+st}:
      Pick.Continue{lo,hi,shape,balance,fit,digit,valid} = cert
      +m = Nat.mul(mm,10n)
      +p = Nat.mul(mp,10n)
      Empty.absurd(Checked(even,r,s,mm,mp,F.Sh.gen(1n,even,F.More{d,st})),
        N.lt_irrefl(s)(N.lt_of_lt_of_le(s,Nat.add(m,p),s,ten_wide(mm,mp,s,wide),End.no_candidate(even,rem,m,p,s,lo,hi))))

def checked_prepend(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rem: Nat,+d: U32,+tail: List<&2,U32>,
    digit: N.lt(U32.to_nat(d),10n),
    balance: {Nat.add(Nat.mul(U32.to_nat(d),s),rem) == Nat.mul(r,10n) : Nat},child: Checked(even,rem,s,Nat.mul(mm,10n),Nat.mul(mp,10n),tail)) ->
    Checked(even,r,s,mm,mp,Con{d,tail}):
  (interval,valid) = child
  (prepend(even,r,s,mm,mp,rem,d,tail,balance,interval),(digit,valid))

def grow(+f: Nat,+base: Nat,+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rem: Nat,+d: U32,+st: F.St,
    wide: Wide(1n+f,Sc.Ratio{r,s,mp,mm}),positive: N.lt(0n,mp),next: Recur(f,base,even),
    cert: Pick.Continue<base,even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),rem,d,st>) ->
    Checked(even,r,s,mm,mp,F.Sh.gen(2n+f,even,F.More{d,st})):
  Pick.Continue{lo,hi,+shape,balance,fit,digit,valid} = cert
  +pu = Nat.mul(mp,10n)
  +ml = Nat.mul(mm,10n)
  +ratio : Sc.Ratio = Sc.Ratio{rem,s,pu,ml}
  +pos = Large.product_positive(mp,10n,positive,{==})
  +tail = F.Sh.gen(1n+f,even,F.Sh.digit(even,st))
  child : Checked(even,rem,s,ml,pu,tail) =
    (%shape : GridProof(even,_,tail);
     next(st,ready_for(base,even,st,ratio,shape,Bounds{fit,pos,hi},valid),width_for(f,base,st,ratio,shape,follow_wide(f,mm,mp,s,wide))))
  checked_prepend(even,r,s,mm,mp,rem,d,tail,digit,balance,child)

def at_tick(+f: Nat,+base: Nat,+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rem: Nat,out: F.Dig,
    wide: Wide(1n+f,Sc.Ratio{r,s,mp,mm}),positive: N.lt(0n,mp),gate: Gate(even,Sc.Ratio{r,s,mp,mm}),next: Recur(f,base,even),
    cert: Pick.Choose(base,even,Nat.mul(r,10n),s,Nat.mul(mm,10n),Nat.mul(mp,10n),rem,out)) ->
    Checked(even,r,s,mm,mp,F.Sh.gen(2n+f,even,out)):
  match out:
    case F.Last{d}: checked_single(even,r,s,mm,mp,d,gate,cert)
    case F.More{d,st}: grow(f,base,even,r,s,mm,mp,rem,d,st,wide,positive,next,cert)

def Emitted(+base: Nat,+even: Bool,st: F.St) -> Type:
  match st:
    case F.St{r,s,mp,mm}: Step.Emission<even,base,r,s,mp,mm>

type Radix<-base: Nat,-cap: Nat> is Data:
  Radix{word: {L.pow2(32n) == cap : Nat},room: N.lt(10n,cap),add: Add.Radix<base,cap>,sub: Sub.Radix<base,cap>,
    positive: N.lt(0n,base),ten: N.le(10n,base)}

def tick(+base: Nat,+cap: Nat,+even: Bool,st: F.St,radix: Radix<base,cap>,ready: Ready(base,even,st)) -> Emitted(base,even,st):
  match st:
    case F.St{r,s,mp,mm}:
      Radix{word,room,add,sub,positive,ten} = radix
      (Bounds{fit,margin,_},(rc,sc,pc,mc)) = ready
      Step.step(even,base,cap,r,s,mp,mm,word,room,add,sub,positive,ten,fit,margin,rc,sc,pc,mc)

def seed(+base: Nat,+even: Bool,st: F.St,wide: Wide(0n,Sc.value(base,st)),good: Good(even,Sc.value(base,st)),emitted: Emitted(base,even,st)) -> ProofAt(0n,base,even,st):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      Bounds{_,_,gate} = good
      Step.Emission{q,cert} = emitted
      at_last_tick(base,even,Big.value(base,r),Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,q),
        F.Sh.digit(even,F.St{r,s,mp,mm}),wide,gate,cert)

def follow(+f: Nat,+base: Nat,+even: Bool,st: F.St,wide: Wide(1n+f,Sc.value(base,st)),positive: Good(even,Sc.value(base,st)),
    emitted: Emitted(base,even,st),next: Recur(f,base,even)) -> ProofAt(1n+f,base,even,st):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      Bounds{_,pos,gate} = positive
      Step.Emission{q,cert} = emitted
      at_tick(f,base,even,Big.value(base,r),Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,q),
        F.Sh.digit(even,F.St{r,s,mp,mm}),wide,pos,gate,next,cert)

def continue_at(+f: Nat,+base: Nat,+even: Bool,+st: F.St,ready: Ready(base,even,st),wide: Wide(f,Sc.value(base,st)),
    recur: @+branch: F.St -> Good(even,Sc.value(base,branch)) -> Pick.Canonical(base,branch) -> Wide(f,Sc.value(base,branch)) -> ProofAt(f,base,even,branch)) ->
    ProofAt(f,base,even,st):
  (good,canonical) = ready
  recur(st,good,canonical,wide)

def generate_with(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+st: F.St,+radix: Radix<base,cap>,+good: Good(even,Sc.value(base,st)),
    canonical: Pick.Canonical(base,st),wide: Wide(f,Sc.value(base,st))) -> ProofAt(f,base,even,st):
  match f:
    case 0n: seed(base,even,st,wide,good,tick(base,cap,even,st,radix,(good,canonical)))
    case 1n+ +p:
      follow(p,base,even,st,wide,good,tick(base,cap,even,st,radix,(good,canonical)),
        +child => req => child_wide => continue_at(p,base,even,child,req,child_wide,
          +branch => checked => limbs => prove => generate_with(p,base,cap,even,branch,radix,checked,limbs,prove)))

def generated(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+st: F.St,+radix: Radix<base,cap>,ready: Ready(base,even,st),
    wide: Wide(f,Sc.value(base,st))) -> ProofAt(f,base,even,st):
  (good,canonical) = ready
  generate_with(f,base,cap,even,st,radix,good,canonical,wide)
