import Base
import ./f64.bend as F
import ./decimal-fix-proof.bend as Fix
import ./decimal-print-scale-proof.bend as S
import ./decimal-print-interval-proof.bend as End
import ./decimal-scale-proof.bend as Scale
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-order-proof.bend as Canon
import ./decimal-limb-proof.bend as Big
import ./decimal-add-proof.bend as Add
import ./decimal-div-proof.bend as Digit
import ./decimal-retained-proof.bend as Rank
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def upper(v: S.Ratio) -> Nat:
  match v:
    case S.Ratio{r,s,mp,mm}: Nat.add(r,mp)

def denom(v: S.Ratio) -> Nat:
  match v:
    case S.Ratio{r,s,mp,mm}: s

def limit(+even: Bool,+v: S.Ratio) -> Bool:
  End.above(even,upper(v),denom(v))

def enough(+even: Bool,+v: S.Ratio) -> Bool:
  End.above(even,Nat.mul(upper(v),10n),denom(v))

def below(even: Bool,+a: Nat,+b: Nat,h: N.lt(a,b)) -> {End.above(even,a,b) == False{} : Bool}:
  match even:
    case True{}:
      %Equal.sym(Cmp,Nat.cmp(a,b),LT{},Rem.lt_tag(Nat.cmp(a,b),h)) : {Cmp.is_ge(_) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Cmp,Nat.cmp(a,b),LT{},Rem.lt_tag(Nat.cmp(a,b),h)) : {Cmp.is_gt(_) == False{} : Bool}
      {==}

def above(even: Bool,+a: Nat,+b: Nat,h: N.lt(b,a)) -> {End.above(even,a,b) == True{} : Bool}:
  match even:
    case True{}:
      %Equal.sym(Cmp,Nat.cmp(a,b),GT{},Rem.gt_rev(b,a,h)) : {Cmp.is_ge(_) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Cmp,Nat.cmp(a,b),GT{},Rem.gt_rev(b,a,h)) : {Cmp.is_gt(_) == True{} : Bool}
      {==}

def high(+even: Bool,+base: Nat,+cap: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,
    radix: Add.Radix<base,cap>,pos: N.lt(0n,base),cr: Canon.canonical(r,base),cs: Canon.canonical(s,base),cm: Canon.canonical(mp,base)) ->
    {F.Sh.high(even,r,mp,s) == End.above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) : Bool}:
  End.high(even,r,mp,s,base,cap,radix,cr,cm,cs,pos)

def unzero(+a: List<&2,U32>,+base: Nat,result: Scale.Scaled(base,a,10,0)) ->
    {Big.value(base,F.Big.mul1(a,10,0)) == Nat.mul(Big.value(base,a),10n) : Nat} & Canon.canonical(F.Big.mul1(a,10,0),base):
  (eq,valid) = result
  +n = Nat.mul(Big.value(base,a),10n)
  (Equal.trans(Nat,Big.value(base,F.Big.mul1(a,10,0)),Nat.add(n,0n),n,eq,N.add_zero(n)),valid)

def ten(+a: List<&2,U32>,+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>,valid: Canon.canonical(a,base)) ->
    {Big.value(base,F.Big.mul1(a,10,0)) == Nat.mul(Big.value(base,a),10n) : Nat} & Canon.canonical(F.Big.mul1(a,10,0),base):
  Fix.Radix{half,word,square,room,pos} = radix
  unzero(a,base,Scale.mul1(a,10,0,base,cap,half,word,square,{==},room,pos,valid))

def both(+a: List<&2,U32>,+base: Nat,x: Canon.canonical(a,base) & Canon.canonical(a,base) & Big.limbs(a,base)) ->
    Canon.canonical(a,base) & Canon.canonical(a,base):
  (l,r,unused) = x
  (l,r)

def copy(+a: List<&2,U32>,+base: Nat,x: Canon.canonical(a,base)) -> Canon.canonical(a,base) & Canon.canonical(a,base):
  both(a,base,Digit.split(a,base,x))

def bumped(+even: Bool,+base: Nat,+cap: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,radix: Add.Radix<base,cap>,pos: N.lt(0n,base),
    rt: {Big.value(base,F.Big.mul1(r,10,0)) == Nat.mul(Big.value(base,r),10n) : Nat} & Canon.canonical(F.Big.mul1(r,10,0),base),
    mt: {Big.value(base,F.Big.mul1(mp,10,0)) == Nat.mul(Big.value(base,mp),10n) : Nat} & Canon.canonical(F.Big.mul1(mp,10,0),base),
    sc: Canon.canonical(s,base)) ->
    {F.Sh.high(even,F.Big.mul1(r,10,0),F.Big.mul1(mp,10,0),s) == End.above(even,Nat.mul(Nat.add(Big.value(base,r),Big.value(base,mp)),10n),Big.value(base,s)) : Bool}:
  (re,cr) = rt
  (me,cm) = mt
  +a = Big.value(base,r)
  +b = Big.value(base,mp)
  +d = Big.value(base,s)
  +x = Big.value(base,F.Big.mul1(r,10,0))
  +y = Big.value(base,F.Big.mul1(mp,10,0))
  +got = F.Sh.high(even,F.Big.mul1(r,10,0),F.Big.mul1(mp,10,0),s)
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),10n),Nat.add(Nat.mul(a,10n),Nat.mul(b,10n)),N.add_mul(a,b,10n)) : {got == End.above(even,_,d) : Bool}
  %re : {got == End.above(even,Nat.add(_,Nat.mul(b,10n)),d) : Bool}
  %me : {got == End.above(even,Nat.add(x,_),d) : Bool}
  high(even,base,cap,F.Big.mul1(r,10,0),s,F.Big.mul1(mp,10,0),radix,pos,cr,sc,cm)

def below_cmp(even: Bool,c: Cmp,h: {Bool.pick(Bool,even,Cmp.is_ge(c),Cmp.is_gt(c)) == False{} : Bool}) ->
    {Cmp.is_le(c) == True{} : Bool}:
  match even c:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: Equal.sym(Bool,True{},False{},h)
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: Equal.sym(Bool,True{},False{},h)

def above_cmp(even: Bool,c: Cmp,h: {Bool.pick(Bool,even,Cmp.is_ge(c),Cmp.is_gt(c)) == True{} : Bool}) ->
    {Cmp.is_lt(c) == False{} : Bool}:
  match even c:
    case True{} LT{}: Equal.sym(Bool,False{},True{},h)
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: Equal.sym(Bool,False{},True{},h)
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def cmp_gate(even: Bool,+a: Nat,+b: Nat) ->
    {End.above(even,a,b) == Bool.pick(Bool,even,Cmp.is_ge(Nat.cmp(a,b)),Cmp.is_gt(Nat.cmp(a,b))) : Bool}:
  match even:
    case True{}: {==}
    case False{}: {==}

def limit_le(+even: Bool,+a: Nat,+s: Nat,h: {End.above(even,a,s) == False{} : Bool}) -> N.le(a,s):
  +c = Nat.cmp(a,s)
  +pick = Bool.pick(Bool,even,Cmp.is_ge(c),Cmp.is_gt(c))
  below_cmp(even,c,Equal.trans(Bool,pick,End.above(even,a,s),False{},Equal.sym(Bool,End.above(even,a,s),pick,cmp_gate(even,a,s)),h))

def enough_le(+even: Bool,+a: Nat,+s: Nat,h: {End.above(even,a,s) == True{} : Bool}) -> N.le(s,a):
  +c = Nat.cmp(a,s)
  +pick = Bool.pick(Bool,even,Cmp.is_ge(c),Cmp.is_gt(c))
  N.le_of_not_lt(a,s,above_cmp(even,c,
    Equal.trans(Bool,pick,End.above(even,a,s),True{},Equal.sym(Bool,End.above(even,a,s),pick,cmp_gate(even,a,s)),h)))

def UpRoom(+f: Nat,+v: S.Ratio) -> Data:
  N.lt(upper(v),Nat.mul(denom(v),Fix.power(f)))

def LowerRoom(+f: Nat,+v: S.Ratio) -> Data:
  N.lt(denom(v),Nat.mul(upper(v),Fix.power(1n+f)))

def Upper(+base: Nat,+even: Bool,+g: Nat,-out: F.St & U32) -> Type:
  {limit(even,Fix.at(base,out)) == False{} : Bool} & LowerRoom(g,Fix.at(base,out)) & Pick.Canonical(base,Fix.state(out))

def up_floor(+even: Bool,+a: Nat,+s: Nat,+next: Nat,+q: Nat,
    moved: {End.above(even,a,s) == True{} : Bool},eq: {next == Nat.mul(s,10n) : Nat},
    a_pos: N.lt(0n,a),wide: N.lt(10n,q)) -> N.lt(next,Nat.mul(a,q)):
  +x = Nat.mul(s,10n)
  +y = Nat.mul(a,10n)
  +z = Nat.mul(a,q)
  +lo = N.mul_le_mul_right(s,a,10n,enough_le(even,a,s,moved))
  +hi : N.lt(y,z) = (%N.mul_comm(10n,a) : N.lt(_,z); %N.mul_comm(q,a) : N.lt(Nat.mul(10n,a),_);
    Rank.scale_strict(10n,q,a,a_pos,wide))
  %Equal.sym(Nat,next,x,eq) : N.lt(_,z)
  N.lt_of_le_of_lt(x,y,z,lo,hi)

def up_zero(+a: Nat,+s: Nat,h: N.lt(a,Nat.mul(s,Fix.power(0n)))) -> N.lt(a,s):
  %N.mul_one(s) : N.lt(a,_)
  h

def up_room(+f: Nat,+a: Nat,+s: Nat,+next: Nat,eq: {next == Nat.mul(s,10n) : Nat},
    h: N.lt(a,Nat.mul(s,Fix.power(1n+f)))) -> N.lt(a,Nat.mul(next,Fix.power(f))):
  +p = Fix.power(f)
  %Equal.sym(Nat,next,Nat.mul(s,10n),eq) : N.lt(a,Nat.mul(_,p))
  %Equal.sym(Nat,Nat.mul(Nat.mul(s,10n),p),Nat.mul(s,Nat.mul(10n,p)),N.mul_assoc(s,10n,p)) : N.lt(a,_)
  h

def with_copy(-A: Type,-a: List<&2,U32>,-base: Nat,x: Canon.canonical(a,base) & Canon.canonical(a,base),
    use: Canon.canonical(a,base) -> Canon.canonical(a,base) -> A) -> A:
  (l,r) = x
  use(l,r)

def up_step(+f: Nat,+g: Nat,+base: Nat,+cap: Nat,+even: Bool,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,+k: U32,
    +radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+positive: N.lt(0n,base),
    moved: {limit(even,S.value(base,F.St{r,s,mp,mm})) == True{} : Bool},
    a_pos: N.lt(0n,upper(S.value(base,F.St{r,s,mp,mm}))),wide: N.lt(10n,Fix.power(1n+g)),
    fit: UpRoom(1n+f,S.value(base,F.St{r,s,mp,mm})),
    rx: Canon.canonical(r,base) & Canon.canonical(r,base),
    mx: Canon.canonical(mp,base) & Canon.canonical(mp,base),
    ss: {Big.value(base,F.Big.mul1(s,10,0)) == Nat.mul(Big.value(base,s),10n) : Nat} & Canon.canonical(F.Big.mul1(s,10,0),base),
    lm: Canon.canonical(mm,base),
    next: (Pick.Canonical(base,F.St{r,F.Big.mul1(s,10,0),mp,mm})) ->
      {F.Sh.high(even,r,mp,F.Big.mul1(s,10,0)) == limit(even,S.value(base,F.St{r,F.Big.mul1(s,10,0),mp,mm})) : Bool} ->
      UpRoom(f,S.value(base,F.St{r,F.Big.mul1(s,10,0),mp,mm})) ->
      LowerRoom(g,S.value(base,F.St{r,F.Big.mul1(s,10,0),mp,mm})) ->
      Upper(base,even,g,F.Sh.up(f,even,F.Sh.high(even,r,mp,F.Big.mul1(s,10,0)),F.St{r,F.Big.mul1(s,10,0),mp,mm},U32.add(k,1)))) ->
    Upper(base,even,g,F.Sh.up(1n+f,even,True{},F.St{r,s,mp,mm},k)):
  (compare_r,keep_r) = rx
  (compare_m,keep_m) = mx
  (+eq,scaled) = ss
  +sx = F.Big.mul1(s,10,0)
  +a = Nat.add(Big.value(base,r),Big.value(base,mp))
  +s0 = Big.value(base,s)
  +s1 = Big.value(base,sx)
  with_copy(Upper(base,even,g,F.Sh.up(1n+f,even,True{},F.St{r,s,mp,mm},k)),sx,base,copy(sx,base,scaled),
    compare_s => keep_s => next((keep_r,keep_s,keep_m,lm),high(even,base,cap,r,sx,mp,add,positive,compare_r,compare_s,compare_m),
      up_room(f,a,s0,s1,eq,fit),up_floor(even,a,s0,s1,Fix.power(1n+g),moved,eq,a_pos,wide)))

def up(f: Nat,big: Bool,+g: Nat,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,
    +radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+positive: N.lt(0n,base),
    +a_pos: N.lt(0n,upper(S.value(base,st))),+wide: N.lt(10n,Fix.power(1n+g)),
    gate: {big == limit(even,S.value(base,st)) : Bool},fit: UpRoom(f,S.value(base,st)),floor: LowerRoom(g,S.value(base,st)),valid: Pick.Canonical(base,st)) ->
    Upper(base,even,g,F.Sh.up(f,even,big,st,k)):
  match f big st:
    case 0n _ F.St{+r,+s,+mp,+mm}:
      +a = Nat.add(Big.value(base,r),Big.value(base,mp))
      +b = Big.value(base,s)
      (below(even,a,b,up_zero(a,b,fit)),floor,valid)
    case 1n+ +p False{} F.St{r,s,mp,mm}:
      (Equal.sym(Bool,False{},limit(even,S.value(base,F.St{r,s,mp,mm})),gate),floor,valid)
    case 1n+ +p True{} F.St{+r,+s,+mp,+mm}:
      (rc,sc,mc,mml) = valid
      +sx = F.Big.mul1(s,10,0)
      +next : F.St = F.St{r,sx,mp,mm}
      +test = F.Sh.high(even,r,mp,sx)
      +moved = Equal.sym(Bool,True{},limit(even,S.value(base,F.St{r,s,mp,mm})),gate)
      up_step(p,g,base,cap,even,r,s,mp,mm,k,radix,add,positive,moved,a_pos,wide,fit,
        copy(r,base,rc),copy(mp,base,mc),ten(s,base,cap,radix,sc),mml,
        next_valid => next_gate => next_fit => next_floor =>
          up(p,test,g,base,cap,even,next,U32.add(k,1),radix,add,positive,a_pos,wide,next_gate,next_fit,next_floor,next_valid))

def Normal(+base: Nat,+even: Bool,-out: F.St & U32) -> Type:
  {limit(even,Fix.at(base,out)) == False{} : Bool} &
  {enough(even,Fix.at(base,out)) == True{} : Bool} & Pick.Canonical(base,Fix.state(out))

def not_flip(b: Bool,+q: Bool,e: {q == Bool.not(b) : Bool}) -> {b == Bool.not(q) : Bool}:
  match b:
    case False{}:
      %Equal.sym(Bool,q,True{},e) : {False{} == Bool.not(_) : Bool}
      {==}
    case True{}:
      %Equal.sym(Bool,q,False{},e) : {True{} == Bool.not(_) : Bool}
      {==}

def down_room(+f: Nat,+s: Nat,+a: Nat,+b: Nat,eq: {b == Nat.mul(a,10n) : Nat},
    h: N.lt(s,Nat.mul(a,Fix.power(2n+f)))) -> N.lt(s,Nat.mul(b,Fix.power(1n+f))):
  +p = Fix.power(1n+f)
  %Equal.sym(Nat,b,Nat.mul(a,10n),eq) : N.lt(s,Nat.mul(_,p))
  %Equal.sym(Nat,Nat.mul(Nat.mul(a,10n),p),Nat.mul(a,Nat.mul(10n,p)),N.mul_assoc(a,10n,p)) : N.lt(s,_)
  h

def scaled_upper(+x: Nat,+y: Nat,+r: Nat,+m: Nat,ex: {x == Nat.mul(r,10n) : Nat},ey: {y == Nat.mul(m,10n) : Nat}) ->
    {Nat.add(x,y) == Nat.mul(Nat.add(r,m),10n) : Nat}:
  %Equal.sym(Nat,x,Nat.mul(r,10n),ex) : {Nat.add(_,y) == Nat.mul(Nat.add(r,m),10n) : Nat}
  %Equal.sym(Nat,y,Nat.mul(m,10n),ey) : {Nat.add(Nat.mul(r,10n),_) == Nat.mul(Nat.add(r,m),10n) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(r,m),10n),Nat.add(Nat.mul(r,10n),Nat.mul(m,10n)),N.add_mul(r,m,10n))

def scaled_high(+even: Bool,st: F.St) -> Bool:
  match st:
    case F.St{r,s,mp,mm}: F.Sh.high(even,F.Big.mul1(r,10,0),F.Big.mul1(mp,10,0),s)

def fast_gate(+even: Bool,+base: Nat,+cap: Nat,st: F.St,+radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,
    positive: N.lt(0n,base),valid: Pick.Canonical(base,st)) ->
    {scaled_high(even,st) == enough(even,S.value(base,st)) : Bool}:
  match st:
    case F.St{+r,+s,+mp,mm}:
      (cr,cs,cp,cm) = valid
      bumped(even,base,cap,r,s,mp,add,positive,ten(r,base,cap,radix,cr),ten(mp,base,cap,radix,cp),cs)

def pair_states(+base: Nat,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,
    r_pair: Canon.canonical(r,base) & Canon.canonical(r,base),s_pair: Canon.canonical(s,base) & Canon.canonical(s,base),
    mp_pair: Canon.canonical(mp,base) & Canon.canonical(mp,base),mm_pair: Canon.canonical(mm,base) & Canon.canonical(mm,base)) ->
    Pick.Canonical(base,F.St{r,s,mp,mm}) & Pick.Canonical(base,F.St{r,s,mp,mm}):
  (r1,r2) = r_pair
  (s1,s2) = s_pair
  (p1,p2) = mp_pair
  (m1,m2) = mm_pair
  ((r1,s1,p1,m1),(r2,s2,p2,m2))

def copy_state(+base: Nat,st: F.St,valid: Pick.Canonical(base,st)) -> Pick.Canonical(base,st) & Pick.Canonical(base,st):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      (vr,vs,vp,vm) = valid
      pair_states(base,r,s,mp,mm,copy(r,base,vr),copy(s,base,vs),copy(mp,base,vp),copy(mm,base,vm))

def with_state(-A: Type,-base: Nat,-st: F.St,x: Pick.Canonical(base,st) & Pick.Canonical(base,st),
    use: Pick.Canonical(base,st) -> Pick.Canonical(base,st) -> A) -> A:
  (l,r) = x
  use(l,r)

def down_state(+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>) -> F.St:
  F.St{F.Big.mul1(r,10,0),s,F.Big.mul1(mp,10,0),F.Big.mul1(mm,10,0)}

def down_move(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+r: List<&2,U32>,+s: List<&2,U32>,+mp: List<&2,U32>,+mm: List<&2,U32>,+k: U32,
    +radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,positive: N.lt(0n,base),
    stopped: {enough(even,S.value(base,F.St{r,s,mp,mm})) == False{} : Bool},fit: LowerRoom(1n+f,S.value(base,F.St{r,s,mp,mm})),
    rt: {Big.value(base,F.Big.mul1(r,10,0)) == Nat.mul(Big.value(base,r),10n) : Nat} & Canon.canonical(F.Big.mul1(r,10,0),base),
    mt: {Big.value(base,F.Big.mul1(mp,10,0)) == Nat.mul(Big.value(base,mp),10n) : Nat} & Canon.canonical(F.Big.mul1(mp,10,0),base),
    lt: {Big.value(base,F.Big.mul1(mm,10,0)) == Nat.mul(Big.value(base,mm),10n) : Nat} & Canon.canonical(F.Big.mul1(mm,10,0),base),
    sv: Canon.canonical(s,base),
    next: Pick.Canonical(base,down_state(r,s,mp,mm)) ->
      {Bool.not(scaled_high(even,down_state(r,s,mp,mm))) == Bool.not(enough(even,S.value(base,down_state(r,s,mp,mm)))) : Bool} ->
      {limit(even,S.value(base,down_state(r,s,mp,mm))) == False{} : Bool} ->
      LowerRoom(f,S.value(base,down_state(r,s,mp,mm))) ->
      Normal(base,even,F.Sh.down(f,even,Bool.not(scaled_high(even,down_state(r,s,mp,mm))),down_state(r,s,mp,mm),U32.sub(k,1)))) ->
    Normal(base,even,F.Sh.down(1n+f,even,True{},F.St{r,s,mp,mm},k)):
  (re,rv) = rt
  (me,mv) = mt
  (unused,lv) = lt
  +st = down_state(r,s,mp,mm)
  +src : F.St = F.St{r,s,mp,mm}
  +a = upper(S.value(base,src))
  +b = upper(S.value(base,st))
  +d = Big.value(base,s)
  +eq = scaled_upper(Big.value(base,F.Big.mul1(r,10,0)),Big.value(base,F.Big.mul1(mp,10,0)),Big.value(base,r),Big.value(base,mp),re,me)
  +safe : {limit(even,S.value(base,st)) == False{} : Bool} =
    (%Equal.sym(Nat,b,Nat.mul(a,10n),eq) : {End.above(even,_,d) == False{} : Bool}; stopped)
  +new_fit = down_room(f,d,a,b,eq,fit)
  with_state(Normal(base,even,F.Sh.down(1n+f,even,True{},src,k)),base,st,copy_state(base,st,(rv,sv,mv,lv)),
    test => keep => next(keep,Equal.cong(Bool,Bool,Bool.not,scaled_high(even,st),enough(even,S.value(base,st)),
      fast_gate(even,base,cap,st,radix,add,positive,test)),safe,new_fit))

def down(f: Nat,small: Bool,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,
    +radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+positive: N.lt(0n,base),
    gate: {small == Bool.not(enough(even,S.value(base,st))) : Bool},safe: {limit(even,S.value(base,st)) == False{} : Bool},
    fit: LowerRoom(f,S.value(base,st)),valid: Pick.Canonical(base,st)) ->
    Normal(base,even,F.Sh.down(f,even,small,st,k)):
  match f small st:
    case 0n _ F.St{+r,+s,+mp,mm}:
      (safe,above(even,Nat.mul(Nat.add(Big.value(base,r),Big.value(base,mp)),10n),Big.value(base,s),fit),valid)
    case 1n+ +p False{} F.St{+r,+s,+mp,+mm}:
      (safe,not_flip(enough(even,S.value(base,F.St{r,s,mp,mm})),False{},gate),valid)
    case 1n+ +p True{} F.St{+r,+s,+mp,+mm}:
      (vr,vs,vp,vm) = valid
      +st = down_state(r,s,mp,mm)
      +test = Bool.not(scaled_high(even,st))
      +stop = not_flip(enough(even,S.value(base,F.St{r,s,mp,mm})),True{},gate)
      down_move(p,base,cap,even,r,s,mp,mm,k,radix,add,positive,stop,fit,ten(r,base,cap,radix,vr),ten(mp,base,cap,radix,vp),
        ten(mm,base,cap,radix,vm),vs,keep => next_gate => next_safe => next_fit =>
          down(p,test,base,cap,even,st,U32.sub(k,1),radix,add,positive,next_gate,next_safe,next_fit,keep))

def initial_high(+even: Bool,st: F.St) -> Bool:
  match st:
    case F.St{r,s,mp,mm}: F.Sh.high(even,r,mp,s)

def high_state(+even: Bool,+base: Nat,+cap: Nat,st: F.St,+add: Add.Radix<base,cap>,+positive: N.lt(0n,base),valid: Pick.Canonical(base,st)) ->
    {initial_high(even,st) == limit(even,S.value(base,st)) : Bool}:
  match st:
    case F.St{+r,+s,+mp,mm}:
      (rv,sv,pv,mv) = valid
      high(even,base,cap,r,s,mp,add,positive,rv,sv,pv)

def up_root(+g: Nat,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,+radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,
    +positive: N.lt(0n,base),a_pos: N.lt(0n,upper(S.value(base,st))),wide: N.lt(10n,Fix.power(1n+g)),
    fit: UpRoom(4n,S.value(base,st)),floor: LowerRoom(g,S.value(base,st)),valid: Pick.Canonical(base,st)) ->
    Upper(base,even,g,Fix.up_run(even,st,k)):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      +src : F.St = F.St{r,s,mp,mm}
      with_state(Upper(base,even,g,Fix.up_run(even,src,k)),base,src,copy_state(base,src,valid),
        test => keep => up(4n,initial_high(even,src),g,base,cap,even,src,k,radix,add,positive,a_pos,wide,
          high_state(even,base,cap,src,add,positive,test),fit,floor,keep))

def down_run(+f: Nat,+even: Bool,out: F.St & U32) -> F.St & U32:
  match out:
    case Tuple{F.St{+r,+s,+mp,+mm},+k}:
      +st : F.St = F.St{r,s,mp,mm}
      F.Sh.down(f,even,Bool.not(scaled_high(even,st)),st,k)

def down_root(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,out: F.St & U32,+radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,
    +positive: N.lt(0n,base),upper_ok: Upper(base,even,f,out)) ->
    Normal(base,even,down_run(f,even,out)):
  match out:
    case Tuple{F.St{+r,+s,+mp,+mm},+k}:
      (safe,fit,valid) = upper_ok
      +st : F.St = F.St{r,s,mp,mm}
      with_state(Normal(base,even,down_run(f,even,(st,k))),base,st,copy_state(base,st,valid),
        test => keep => down(f,Bool.not(scaled_high(even,st)),base,cap,even,st,k,radix,add,positive,
          Equal.cong(Bool,Bool,Bool.not,scaled_high(even,st),enough(even,S.value(base,st)),fast_gate(even,base,cap,st,radix,add,positive,test)),safe,fit,keep))

def actual_down(+even: Bool,out: F.St & U32) -> {down_run(4n,even,out) == F.Sh.fix.down(even,out) : F.St & U32}:
  match out:
    case Tuple{F.St{r,s,mp,mm},k}: {==}

def finish(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,out: F.St & U32,+radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,
    +positive: N.lt(0n,base),fuel: {f == 4n : Nat},upper_ok: Upper(base,even,f,out)) ->
    Normal(base,even,F.Sh.fix.down(even,out)):
  match out:
    case Tuple{+st,+k}:
      %actual_down(even,(st,k)) : Normal(base,even,_)
      %fuel : Normal(base,even,down_run(_,even,(st,k)))
      down_root(f,base,cap,even,(st,k),radix,add,positive,upper_ok)

def fix(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,st: F.St,+k: U32,+radix: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+positive: N.lt(0n,base),
    fuel: {f == 4n : Nat},a_pos: N.lt(0n,upper(S.value(base,st))),wide: N.lt(10n,Fix.power(1n+f)),
    hi: UpRoom(4n,S.value(base,st)),lo: LowerRoom(f,S.value(base,st)),valid: Pick.Canonical(base,st)) ->
    Normal(base,even,F.Sh.fix(even,st,k)):
  match st:
    case F.St{+r,+s,+mp,+mm}:
      +src : F.St = F.St{r,s,mp,mm}
      finish(f,base,cap,even,Fix.up_run(even,src,k),radix,add,positive,fuel,up_root(f,base,cap,even,src,k,radix,add,positive,a_pos,wide,hi,lo,valid))

def center_lt(+r: Nat,+s: Nat,+mp: Nat,positive: N.lt(0n,mp),fit: N.le(Nat.add(r,mp),s)) -> N.lt(r,s):
  +a = Nat.add(r,mp)
  +lo : N.lt(r,a) = (%N.add_zero(r) : N.lt(_,a); N.add_lt_add_left(0n,mp,r,positive))
  N.lt_of_lt_of_le(r,a,s,lo,fit)
