import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-limb-proof.bend as Big
import ./decimal-div-proof.bend as Digit
import ./decimal-order-proof.bend as Canon
import bend-mathlib@0.8.0.0/nat.bend as N

def below(even: Bool,+a: Nat,+b: Nat) -> Bool:
  match even:
    case True{}: Nat.is_le(a,b)
    case False{}: Nat.is_lt(a,b)

def above(even: Bool,+a: Nat,+b: Nat) -> Bool:
  match even:
    case True{}: Cmp.is_ge(Nat.cmp(a,b))
    case False{}: Cmp.is_gt(Nat.cmp(a,b))

def low_cmp(even: Bool,+r: List<&2,U32>,+mm: List<&2,U32>,+base: Nat,
    cmp: {F.Big.cmp(r,mm) == Nat.cmp(Big.value(base,r),Big.value(base,mm)) : Cmp}) ->
    {F.Sh.low(even,r,mm) == below(even,Big.value(base,r),Big.value(base,mm)) : Bool}:
  match even:
    case True{}: Equal.cong(Cmp,Bool,Cmp.is_le,F.Big.cmp(r,mm),Nat.cmp(Big.value(base,r),Big.value(base,mm)),cmp)
    case False{}: Equal.cong(Cmp,Bool,Cmp.is_lt,F.Big.cmp(r,mm),Nat.cmp(Big.value(base,r),Big.value(base,mm)),cmp)

def low(+even: Bool,+r: List<&2,U32>,+mm: List<&2,U32>,+base: Nat,cr: Canon.canonical(r,base),cm: Canon.canonical(mm,base)) ->
    {F.Sh.low(even,r,mm) == below(even,Big.value(base,r),Big.value(base,mm)) : Bool}:
  low_cmp(even,r,mm,base,Canon.cmp(r,mm,base,cr,cm))

def high_cmp(even: Bool,+r: List<&2,U32>,+mp: List<&2,U32>,+s: List<&2,U32>,+base: Nat,
    cmp: {F.Big.cmp(F.Big.add(r,mp,0),s) == Nat.cmp(Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) : Cmp}) ->
    {F.Sh.high(even,r,mp,s) == above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) : Bool}:
  match even:
    case True{}:
      Equal.cong(Cmp,Bool,Cmp.is_ge,F.Big.cmp(F.Big.add(r,mp,0),s),Nat.cmp(Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)),cmp)
    case False{}:
      Equal.cong(Cmp,Bool,Cmp.is_gt,F.Big.cmp(F.Big.add(r,mp,0),s),Nat.cmp(Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)),cmp)

def high_sum(+even: Bool,+r: List<&2,U32>,+mp: List<&2,U32>,+s: List<&2,U32>,+base: Nat,cs: Canon.canonical(s,base),sum: Add.Sum(base,r,mp,0)) ->
    {F.Sh.high(even,r,mp,s) == above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) : Bool}:
  (value,valid) = sum
  +ab = F.Big.add(r,mp,0)
  +q = Nat.add(Big.value(base,r),Big.value(base,mp))
  +v = Big.value(base,s)
  +w = Big.value(base,ab)
  +exact = Equal.trans(Nat,w,Nat.add(q,0n),q,value,N.add_zero(q))
  high_cmp(even,r,mp,s,base,Equal.trans(Cmp,F.Big.cmp(ab,s),Nat.cmp(w,v),Nat.cmp(q,v),Canon.cmp(ab,s,base,valid,cs),
    Equal.cong(Nat,Cmp,x => Nat.cmp(x,v),w,q,exact)))

def high(+even: Bool,+r: List<&2,U32>,+mp: List<&2,U32>,+s: List<&2,U32>,+base: Nat,+cap: Nat,radix: Add.Radix<base,cap>,
    cr: Canon.canonical(r,base),cm: Canon.canonical(mp,base),cs: Canon.canonical(s,base),base_pos: N.lt(0n,base)) ->
    {F.Sh.high(even,r,mp,s) == above(even,Nat.add(Big.value(base,r),Big.value(base,mp)),Big.value(base,s)) : Bool}:
  high_sum(even,r,mp,s,base,cs,Add.add(r,mp,0,base,cap,radix,base_pos,cr,cm))

def not_greater(c: Cmp,skip: {Cmp.is_gt(c) == False{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Equal.sym(Bool,True{},False{},skip)

def no_candidate(even: Bool,+r: Nat,+mm: Nat,+mp: Nat,+s: Nat,
    down: {below(even,r,mm) == False{} : Bool},up: {above(even,Nat.add(r,mp),s) == False{} : Bool}) ->
    N.le(Nat.add(mm,mp),s):
  match even:
    case True{}:
      +rp = Nat.add(r,mp)
      +less = N.lt_of_not_le(r,mm,down)
      +left = N.add_lt_add_right(mm,r,mp,less)
      +right = Digit.lt_case(Nat.cmp(rp,s),up)
      N.le_of_lt(Nat.add(mm,mp),s,N.lt_trans(Nat.add(mm,mp),rp,s,left,right))
    case False{}:
      +rp = Nat.add(r,mp)
      N.le_trans(Nat.add(mm,mp),rp,s,N.add_le_add_right(mm,r,mp,N.le_of_not_lt(r,mm,down)),not_greater(Nat.cmp(rp,s),up))
