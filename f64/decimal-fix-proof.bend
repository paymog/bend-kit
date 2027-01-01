import Base
import ./f64.bend as F
import ./decimal-print-scale-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def index(up: Bool,+k: U32) -> U32:
  match up:
    case True{}: U32.add(k,1)
    case False{}: U32.sub(k,1)

def moved_index(n: Nat,+up: Bool,+k: U32) -> U32:
  match n:
    case 0n: k
    case 1n+p: moved_index(p,up,index(up,k))

def power(+n: Nat) -> Nat:
  Nat.pow(U32.to_nat(10),n)

def unit(+dir: Bool,v: S.Ratio) -> {S.ratio_scaled(dir,1n,v) == v : S.Ratio}:
  match dir v:
    case True{} S.Ratio{+r,+s,+mp,+mm}:
      Equal.cong(Nat,S.Ratio,x => S.Ratio{r,x,mp,mm},Nat.mul(s,1n),s,N.mul_one(s))
    case False{} S.Ratio{+r,+s,+mp,+mm}:
      %Equal.sym(Nat,Nat.mul(r,1n),r,N.mul_one(r)) : {S.Ratio{_,s,Nat.mul(mp,1n),Nat.mul(mm,1n)} == S.Ratio{r,s,mp,mm} : S.Ratio}
      %Equal.sym(Nat,Nat.mul(mp,1n),mp,N.mul_one(mp)) : {S.Ratio{r,s,_,Nat.mul(mm,1n)} == S.Ratio{r,s,mp,mm} : S.Ratio}
      Equal.cong(Nat,S.Ratio,x => S.Ratio{r,s,mp,x},Nat.mul(mm,1n),mm,N.mul_one(mm))

def compose(dir: Bool,+a: Nat,+b: Nat,v: S.Ratio) ->
    {S.ratio_scaled(dir,b,S.ratio_scaled(dir,a,v)) == S.ratio_scaled(dir,Nat.mul(a,b),v) : S.Ratio}:
  match dir v:
    case True{} S.Ratio{+r,+s,+mp,+mm}:
      Equal.cong(Nat,S.Ratio,x => S.Ratio{r,x,mp,mm},Nat.mul(Nat.mul(s,a),b),Nat.mul(s,Nat.mul(a,b)),N.mul_assoc(s,a,b))
    case False{} S.Ratio{+r,+s,+mp,+mm}:
      +p = Nat.mul(a,b)
      %Equal.sym(Nat,Nat.mul(Nat.mul(r,a),b),Nat.mul(r,p),N.mul_assoc(r,a,b)) :
        {S.Ratio{_,s,Nat.mul(Nat.mul(mp,a),b),Nat.mul(Nat.mul(mm,a),b)} == S.Ratio{Nat.mul(r,p),s,Nat.mul(mp,p),Nat.mul(mm,p)} : S.Ratio}
      %Equal.sym(Nat,Nat.mul(Nat.mul(mp,a),b),Nat.mul(mp,p),N.mul_assoc(mp,a,b)) :
        {S.Ratio{Nat.mul(r,p),s,_,Nat.mul(Nat.mul(mm,a),b)} == S.Ratio{Nat.mul(r,p),s,Nat.mul(mp,p),Nat.mul(mm,p)} : S.Ratio}
      Equal.cong(Nat,S.Ratio,x => S.Ratio{Nat.mul(r,p),s,Nat.mul(mp,p),x},Nat.mul(Nat.mul(mm,a),b),Nat.mul(mm,p),N.mul_assoc(mm,a,b))

def state(p: F.St & U32) -> F.St:
  (st,k) = p
  st

def at(+base: Nat,p: F.St & U32) -> S.Ratio:
  S.value(base,state(p))

def cursor(p: F.St & U32) -> U32:
  (st,k) = p
  k

def Valid(+base: Nat,p: F.St & U32) -> Type:
  S.valid(base,state(p))

type Moves<-f: Nat,-base: Nat,-dir: Bool,-k: U32,-st: F.St,-out: F.St & U32> is Type:
  Moves{count: Nat,room: N.le(count,f),position: {cursor(out) == moved_index(count,dir,k) : U32},
    value: {at(base,out) == S.ratio_scaled(dir,power(count),S.value(base,st)) : S.Ratio},valid: Valid(base,out)}

def stay(+f: Nat,+base: Nat,+dir: Bool,+k: U32,+st: F.St,valid: S.valid(base,st)) -> Moves<f,base,dir,k,st,(st,k)>:
  Moves{0n,N.zero_le(f),{==},Equal.sym(S.Ratio,S.ratio_scaled(dir,1n,S.value(base,st)),S.value(base,st),unit(dir,S.value(base,st))),valid}

def grow(+f: Nat,+base: Nat,+dir: Bool,+k: U32,+st: F.St,+next: F.St,-out: F.St & U32,
    eq: {S.value(base,next) == S.ratio_scaled(dir,U32.to_nat(10),S.value(base,st)) : S.Ratio},m: Moves<f,base,dir,index(dir,k),next,out>) ->
    Moves<1n+f,base,dir,k,st,out>:
  Moves{+n,room,pos,rank,valid} = m
  +q = power(n)
  +v = S.value(base,st)
  +u = S.ratio_scaled(dir,U32.to_nat(10),v)
  +mid = S.ratio_scaled(dir,q,u)
  +c = Equal.cong(S.Ratio,S.Ratio,x => S.ratio_scaled(dir,q,x),S.value(base,next),u,eq)
  Moves{1n+n,room,pos,Equal.trans(S.Ratio,at(base,out),mid,S.ratio_scaled(dir,power(1n+n),v),
    Equal.trans(S.Ratio,at(base,out),S.ratio_scaled(dir,q,S.value(base,next)),mid,rank,c),compose(dir,U32.to_nat(10),q,v)),valid}

type Radix<-base: Nat,-cap: Nat> is Data:
  Radix{half: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},
    ten: N.le(10n,base),positive: N.lt(0n,base)}

def scale_one(+base: Nat,+cap: Nat,+dir: Bool,+st: F.St,radix: Radix<base,cap>,valid: S.valid(base,st)) -> S.Scaled(dir,1n,base,st):
  Radix{half,word,square,ten,positive} = radix
  S.scale(dir,1n,base,cap,st,half,word,square,ten,positive,valid)

def continue(-A: Type,+base: Nat,+dir: Bool,+st: F.St,r: S.Scaled(dir,1n,base,st),
    k: ({S.value(base,F.Sh.scale(dir,1n,st)) == S.ratio_scaled(dir,U32.to_nat(10),S.value(base,st)) : S.Ratio}) -> S.valid(base,F.Sh.scale(dir,1n,st)) -> A) -> A:
  (eq,valid) = r
  k(eq,valid)

def up(f: Nat,big: Bool,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,+radix: Radix<base,cap>,valid: S.valid(base,st)) ->
    Moves<f,base,True{},k,st,F.Sh.up(f,even,big,st,k)>:
  match f big st:
    case 0n _ F.St{r,s,mp,mm}: stay(0n,base,True{},k,F.St{r,s,mp,mm},valid)
    case 1n+ +p False{} F.St{r,s,mp,mm}: stay(1n+p,base,True{},k,F.St{r,s,mp,mm},valid)
    case 1n+ +p True{} F.St{+r,+s,+mp,+mm}:
      +source : F.St = F.St{r,s,mp,mm}
      +next : F.St = F.St{r,F.Big.mul1(s,10,0),mp,mm}
      +j = index(True{},k)
      +high = F.Sh.high(even,r,mp,F.Big.mul1(s,10,0))
      -out = F.Sh.up(p,even,high,next,j)
      continue(Moves<1n+p,base,True{},k,source,out>,base,True{},source,scale_one(base,cap,True{},source,radix,valid),
        eq => limbs => grow(p,base,True{},k,source,next,out,eq,up(p,high,base,cap,even,next,j,radix,limbs)))

def down(f: Nat,small: Bool,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,+radix: Radix<base,cap>,valid: S.valid(base,st)) ->
    Moves<f,base,False{},k,st,F.Sh.down(f,even,small,st,k)>:
  match f small st:
    case 0n _ F.St{r,s,mp,mm}: stay(0n,base,False{},k,F.St{r,s,mp,mm},valid)
    case 1n+ +p False{} F.St{r,s,mp,mm}: stay(1n+p,base,False{},k,F.St{r,s,mp,mm},valid)
    case 1n+ +p True{} F.St{+r,+s,+mp,+mm}:
      +source : F.St = F.St{r,s,mp,mm}
      +r10 = F.Big.mul1(r,10,0)
      +mp10 = F.Big.mul1(mp,10,0)
      +next : F.St = F.St{r10,s,mp10,F.Big.mul1(mm,10,0)}
      +j = index(False{},k)
      +small = Bool.not(F.Sh.high(even,F.Big.mul1(r10,10,0),F.Big.mul1(mp10,10,0),s))
      -out = F.Sh.down(p,even,small,next,j)
      continue(Moves<1n+p,base,False{},k,source,out>,base,False{},source,scale_one(base,cap,False{},source,radix,valid),
        eq => limbs => grow(p,base,False{},k,source,next,out,eq,down(p,small,base,cap,even,next,j,radix,limbs)))

def up_run(+even: Bool,st: F.St,+k: U32) -> F.St & U32:
  match st:
    case F.St{+r,+s,+mp,mm}: F.Sh.up(4n,even,F.Sh.high(even,r,mp,s),F.St{r,s,mp,mm},k)

def before(+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,radix: Radix<base,cap>,valid: S.valid(base,st)) ->
    Moves<4n,base,True{},k,st,up_run(even,st,k)>:
  match st:
    case F.St{+r,+s,+mp,mm}: up(4n,F.Sh.high(even,r,mp,s),base,cap,even,F.St{r,s,mp,mm},k,radix,valid)

def after(+base: Nat,+cap: Nat,+even: Bool,p: F.St & U32,radix: Radix<base,cap>,valid: Valid(base,p)) ->
    Moves<4n,base,False{},cursor(p),state(p),F.Sh.fix.down(even,p)>:
  match p:
    case Tuple{F.St{+r,+s,+mp,+mm},+k}:
      down(4n,Bool.not(F.Sh.high(even,F.Big.mul1(r,10,0),F.Big.mul1(mp,10,0),s)),base,cap,even,F.St{r,s,mp,mm},k,radix,valid)

type Fixed<-base: Nat,-st: F.St,-k: U32,-out: F.St & U32> is Type:
  Fixed{ups: Nat,downs: Nat,up_room: N.le(ups,4n),down_room: N.le(downs,4n),
    position: {cursor(out) == moved_index(downs,False{},moved_index(ups,True{},k)) : U32},
    value: {at(base,out) == S.ratio_scaled(False{},power(downs),S.ratio_scaled(True{},power(ups),S.value(base,st))) : S.Ratio},
    valid: Valid(base,out)}

def after_move(+base: Nat,+st: F.St,+k: U32,+u: Nat,-mid: F.St & U32,-out: F.St & U32,
    fit: N.le(u,4n),index_eq: {cursor(mid) == moved_index(u,True{},k) : U32},
    value_eq: {at(base,mid) == S.ratio_scaled(True{},power(u),S.value(base,st)) : S.Ratio},
    proof: Moves<4n,base,False{},cursor(mid),state(mid),out>) -> Fixed<base,st,k,out>:
  Moves{+d,room,pos,rank,valid} = proof
  +q = power(d)
  +i = moved_index(u,True{},k)
  +v = S.ratio_scaled(True{},power(u),S.value(base,st))
  Fixed{u,d,fit,room,
    Equal.trans(U32,cursor(out),moved_index(d,False{},cursor(mid)),moved_index(d,False{},i),pos,
      Equal.cong(U32,U32,j => moved_index(d,False{},j),cursor(mid),i,index_eq)),
    Equal.trans(S.Ratio,at(base,out),S.ratio_scaled(False{},q,at(base,mid)),S.ratio_scaled(False{},q,v),rank,
      Equal.cong(S.Ratio,S.Ratio,x => S.ratio_scaled(False{},q,x),at(base,mid),v,value_eq)),valid}

def attach(+base: Nat,+cap: Nat,+even: Bool,+st: F.St,+k: U32,mid: F.St & U32,
    radix: Radix<base,cap>,proof: Moves<4n,base,True{},k,st,mid>) -> Fixed<base,st,k,F.Sh.fix.down(even,mid)>:
  Moves{u,room,pos,rank,valid} = proof
  after_move(base,st,k,u,mid,F.Sh.fix.down(even,mid),room,pos,rank,after(base,cap,even,mid,radix,valid))

def fix(+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,+radix: Radix<base,cap>,valid: S.valid(base,st)) ->
    Fixed<base,st,k,F.Sh.fix(even,st,k)>:
  match st:
    case F.St{+r,+s,+mp,+mm}:
      +source : F.St = F.St{r,s,mp,mm}
      attach(base,cap,even,source,k,up_run(even,source,k),radix,before(base,cap,even,source,k,radix,valid))
