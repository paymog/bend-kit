import Base
import ./f64.bend as F
import ./decimal-print-interval-proof.bend as End
import ./decimal-add-proof.bend as Add
import ./decimal-order-proof.bend as Canon
import ./decimal-neighbors-proof.bend as Neighbor
import ./decimal-div-proof.bend as Digit
import ./decimal-reader-align-proof.bend as Word
import ./decimal-limb-proof.bend as Big
import ./decimal-print-scale-proof.bend as Sc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Canonical(+base: Nat,st: F.St) -> Type:
  match st:
    case F.St{r,s,mp,mm}: Canon.canonical(r,base) & Canon.canonical(s,base) & Canon.canonical(mp,base) & Canon.canonical(mm,base)

type Continue<-base: Nat,-even: Bool,-n: Nat,-s: Nat,-mm: Nat,-mp: Nat,-r: Nat,-d: U32,-st: F.St> is Type:
  Continue{low: {End.below(even,r,mm) == False{} : Bool},high: {End.above(even,Nat.add(r,mp),s) == False{} : Bool},
    state: {Sc.value(base,st) == Sc.Ratio{r,s,mp,mm} : Sc.Ratio},balance: {Nat.add(Nat.mul(U32.to_nat(d),s),r) == n : Nat},
    fit: N.lt(r,s),digit: N.lt(U32.to_nat(d),10n),valid: Canonical(base,st)}

def Choose(+base: Nat,+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+r: Nat,out: F.Dig) -> Type:
  match out:
    case F.More{d,st}: Continue<base,even,n,s,mm,mp,r,d,st>
    case F.Last{d}: Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(d))

def one_use(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: U32,+plus: {U32.to_nat(U32.add(d,1)) == 1n+U32.to_nat(d) : Nat},
    proof: Neighbor.Contains(even,n,s,mm,mp,1n+U32.to_nat(d))) -> Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(U32.add(d,1))):
  %Equal.sym(Nat,U32.to_nat(U32.add(d,1)),1n+U32.to_nat(d),plus) : Neighbor.Contains(even,n,s,mm,mp,_)
  proof

def zero_add(+d: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.lt(U32.to_nat(d),cap)) -> {U32.add(d,0) == d : U32}:
  +n = U32.to_nat(d)
  +p = Nat.add(n,0n)
  +eq = Word.add_width(d,0,n,0n,cap,word,{==},{==},(%Equal.sym(Nat,p,n,N.add_zero(n)) : N.lt(_,cap); fit))
  L.u32_to_nat_inj(U32.add(d,0),d,Equal.trans(Nat,U32.to_nat(U32.add(d,0)),p,n,eq,N.add_zero(n)))

def tie(p: Nat,+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: U32,
    eq: {U32.to_nat(U32.and(d,1)) == p : Nat},fit: N.lt(p,2n),
    zero: {U32.add(d,0) == d : U32},one: {U32.to_nat(U32.add(d,1)) == 1n+U32.to_nat(d) : Nat},
    low: Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(d)),high: Neighbor.Contains(even,n,s,mm,mp,1n+U32.to_nat(d))) ->
    Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(F.Sh.near(EQ{},d))):
  match p:
    case 0n:
      %Equal.sym(U32,U32.and(d,1),0,L.u32_to_nat_inj(U32.and(d,1),0,eq)) : Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(U32.add(d,_)))
      %Equal.sym(U32,U32.add(d,0),d,zero) : Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(_))
      low
    case 1n:
      %Equal.sym(U32,U32.and(d,1),1,L.u32_to_nat_inj(U32.and(d,1),1,eq)) : Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(U32.add(d,_)))
      one_use(even,n,s,mm,mp,d,one,high)
    case 2n+k: Empty.absurd(Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(F.Sh.near(EQ{},d))),N.lt_zero(k)(fit))

def near(cmp: Cmp,+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: U32,
    zero: {U32.add(d,0) == d : U32},one: {U32.to_nat(U32.add(d,1)) == 1n+U32.to_nat(d) : Nat},
    low: Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(d)),high: Neighbor.Contains(even,n,s,mm,mp,1n+U32.to_nat(d))) ->
    Neighbor.Contains(even,n,s,mm,mp,U32.to_nat(F.Sh.near(cmp,d))):
  match cmp:
    case LT{}: low
    case GT{}: one_use(even,n,s,mm,mp,d,one,high)
    case EQ{}: tie(U32.to_nat(U32.and(d,1)),even,n,s,mm,mp,d,{==},Big.low_bound(d,1,1n,1,{==},{==}),zero,one,low,high)

def choose(lo: Bool,hi: Bool,+even: Bool,+n: Nat,+base: Nat,+d: U32,+r: List<&2,U32>,+s: List<&2,U32>,+mm: List<&2,U32>,+mp: List<&2,U32>,
    +lo_result: {End.below(even,Big.value(base,r),Big.value(base,mm)) == lo : Bool},
    +hi_result: {End.above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) == hi : Bool},
    +balance: {Nat.add(Nat.mul(U32.to_nat(d),Big.value(base,s)),Big.value(base,r)) == n : Nat},
    fit: N.lt(Big.value(base,r),Big.value(base,s)),margin: N.lt(0n,Big.value(base,mp)),
    zero: {U32.add(d,0) == d : U32},one: {U32.to_nat(U32.add(d,1)) == 1n+U32.to_nat(d) : Nat},
    digit: N.lt(U32.to_nat(d),10n),state: Canonical(base,F.St{r,s,mp,mm})) ->
    Choose(base,even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,r),F.Sh.pick(lo,hi,d,r,s,mp,mm)):
  match lo hi:
    case False{} False{}: Continue{lo_result,hi_result,{==},balance,fit,digit,state}
    case True{} False{}:
      Neighbor.down(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),U32.to_nat(d),Big.value(base,r),balance,lo_result,margin)
    case False{} True{}:
      one_use(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),d,one,
        Neighbor.up(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),U32.to_nat(d),Big.value(base,r),balance,hi_result,fit))
    case True{} True{}:
      near(F.Big.cmp(F.Big.mul1(r,2,0),s),even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),d,zero,one,
        Neighbor.down(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),U32.to_nat(d),Big.value(base,r),balance,lo_result,margin),
        Neighbor.up(even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),U32.to_nat(d),Big.value(base,r),balance,hi_result,fit))

def ready(+even: Bool,+n: Nat,+base: Nat,+cap: Nat,+d: U32,+r: List<&2,U32>,+s: List<&2,U32>,+mm: List<&2,U32>,+mp: List<&2,U32>,
    +word: {L.pow2(32n) == cap : Nat},+cap_fit: N.lt(10n,cap),+digit_fit: N.lt(U32.to_nat(d),10n),radix: Add.Radix<base,cap>,base_pos: N.lt(0n,base),
    balance: {Nat.add(Nat.mul(U32.to_nat(d),Big.value(base,s)),Big.value(base,r)) == n : Nat},fit: N.lt(Big.value(base,r),Big.value(base,s)),
    margin: N.lt(0n,Big.value(base,mp)),r_low: Canon.canonical(r,base),
    rs: Canon.canonical(r,base) & Canon.canonical(r,base) & Big.limbs(r,base),
    ss: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base),
    ms: Canon.canonical(mm,base) & Canon.canonical(mm,base) & Big.limbs(mm,base),
    ps: Canon.canonical(mp,base) & Canon.canonical(mp,base) & Big.limbs(mp,base)) ->
    Choose(base,even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,r),F.Sh.digit.fin(even,(d,r),s,mp,mm)):
  (r_high,rc,rl) = rs
  (s_high,sc,sl) = ss
  (m_low,mc,ml) = ms
  (p_high,pc,pl) = ps
  +lo = F.Sh.low(even,r,mm)
  +hi = F.Sh.high(even,r,mp,s)
  +up = Digit.inc_with_room(d,cap,word,N.lt_of_le_of_lt(1n+U32.to_nat(d),10n,cap,N.succ_le_of_lt(U32.to_nat(d),10n,digit_fit),cap_fit))
  choose(lo,hi,even,n,base,d,r,s,mm,mp,
    Equal.sym(Bool,lo,End.below(even,Big.value(base,r),Big.value(base,mm)),End.low(even,r,mm,base,r_low,m_low)),
    Equal.sym(Bool,hi,End.above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)),End.high(even,r,mp,s,base,cap,radix,r_high,p_high,s_high,base_pos)),
    balance,fit,margin,zero_add(d,cap,word,N.lt_trans(U32.to_nat(d),10n,cap,digit_fit,cap_fit)),up,digit_fit,(rc,sc,pc,mc))

def pick_fin(+even: Bool,+n: Nat,+base: Nat,+cap: Nat,+d: U32,+r: List<&2,U32>,+s: List<&2,U32>,+mm: List<&2,U32>,+mp: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},cap_fit: N.lt(10n,cap),digit_fit: N.lt(U32.to_nat(d),10n),radix: Add.Radix<base,cap>,base_pos: N.lt(0n,base),
    balance: {Nat.add(Nat.mul(U32.to_nat(d),Big.value(base,s)),Big.value(base,r)) == n : Nat},fit: N.lt(Big.value(base,r),Big.value(base,s)),
    margin: N.lt(0n,Big.value(base,mp)),r_valid: Canon.canonical(r,base) & Canon.canonical(r,base) & Big.limbs(r,base),
    s_valid: Canon.canonical(s,base),mm_valid: Canon.canonical(mm,base),mp_valid: Canon.canonical(mp,base)) ->
    Choose(base,even,n,Big.value(base,s),Big.value(base,mm),Big.value(base,mp),Big.value(base,r),F.Sh.digit.fin(even,(d,r),s,mp,mm)):
  (r1,r2,unused) = r_valid
  ready(even,n,base,cap,d,r,s,mm,mp,word,cap_fit,digit_fit,radix,base_pos,balance,fit,margin,r1,
    Digit.split(r,base,r2),Digit.split(s,base,s_valid),Digit.split(mm,base,mm_valid),Digit.split(mp,base,mp_valid))
