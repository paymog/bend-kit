import Base
import ./f64.bend as F
import ./round-even-proof.bend as R
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as W
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+base: Nat, c: Nat, d: Nat) -> Nat:
  Nat.add(Nat.mul(c,base),d)

def rem_lt(+base: Nat, +c: Nat, +d: Nat, +half: Nat, hc: N.lt(c,half), hd: N.lt(d,base)) ->
    N.lt(value(base,c,d),Nat.mul(half,base)):
  +step : N.lt(value(base,c,d),Nat.mul(1n+c,base)) =
    (%Equal.sym(Nat,Nat.mul(1n+c,base),Nat.add(Nat.mul(c,base),base),N.succ_mul(c,base)) : N.lt(value(base,c,d),_);
      N.add_lt_add_left(d,base,Nat.mul(c,base),hd))
  N.lt_of_lt_of_le(value(base,c,d),Nat.mul(1n+c,base),Nat.mul(half,base),step,
    N.mul_le_mul_right(1n+c,half,base,N.succ_le_of_lt(c,half,hc)))

def lt_tag(cmp: Cmp, e: {Cmp.is_lt(cmp) == True{} : Bool}) -> {cmp == LT{} : Cmp}:
  match cmp:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({EQ{} == LT{} : Cmp},T.false_true(e))
    case GT{}:
      Empty.absurd({GT{} == LT{} : Cmp},T.false_true(e))

def gt_rev(a: Nat, b: Nat, h: N.lt(a,b)) -> {Nat.cmp(b,a) == GT{} : Cmp}:
  match a b:
    case 0n 0n:
      Empty.absurd({EQ{} == GT{} : Cmp},T.false_true(h))
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({LT{} == GT{} : Cmp},T.false_true(h))
    case 1n+p 1n+q:
      gt_rev(p,q,h)

def reflex(n: Nat) -> {Nat.cmp(n,n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      reflex(p)

def eq_cmp(+a: Nat, +b: Nat, e: {Nat.cmp(a,b) == EQ{} : Cmp}) -> {a == b : Nat}:
  N.eq_of_is_eq(a,b,Equal.cong(Cmp,Bool,Cmp.is_eq,Nat.cmp(a,b),EQ{},e))

def rem_gt(+base: Nat, +c: Nat, +d: Nat, +half: Nat, pos: N.lt(0n,base), hc: N.lt(half,c)) -> N.lt(Nat.mul(half,base),value(base,c,d)):
  +lo = Nat.mul(half,base)
  +hi = Nat.mul(c,base)
  +step : N.lt(lo,hi) = (%N.add_zero(lo) : N.lt(_,hi); rem_lt(base,half,0n,c,hc,pos))
  N.lt_of_lt_of_le(lo,hi,value(base,c,d),step,N.le_add_right(hi,d))

def tie_zero(+base: Nat, +c: Nat, +d: Nat, +odd: Bool, +sticky: Bool, zd: {Nat.is_eq(d,0n) == True{} : Bool}) ->
    {R.nearest(Nat.cmp(value(base,c,d),Nat.mul(c,base)),False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}:
  %Equal.sym(Nat,d,0n,N.eq_of_is_eq(d,0n,zd)) :
    {R.nearest(Nat.cmp(value(base,c,_),Nat.mul(c,base)),False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(_,0n)),odd,sticky) : Bool}
  +p = Nat.mul(c,base)
  %Equal.sym(Nat,Nat.add(p,0n),p,N.add_zero(p)) : {R.nearest(Nat.cmp(_,p),False{},odd,sticky) == R.nearest(EQ{},False{},odd,sticky) : Bool}
  %Equal.sym(Cmp,Nat.cmp(p,p),EQ{},reflex(p)) : {R.nearest(_,False{},odd,sticky) == R.nearest(EQ{},False{},odd,sticky) : Bool}
  {==}

def or_true(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def tie_pos(+base: Nat, +c: Nat, +d: Nat, +odd: Bool, +sticky: Bool, h: N.lt(0n,d), nonzero: {Nat.is_eq(d,0n) == False{} : Bool}) ->
    {R.nearest(Nat.cmp(value(base,c,d),Nat.mul(c,base)),False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}:
  +p = Nat.mul(c,base)
  +lt : N.lt(p,value(base,c,d)) = (%N.add_zero(p) : N.lt(_,value(base,c,d)); N.add_lt_add_left(0n,d,p,h))
  %Equal.sym(Cmp,Nat.cmp(value(base,c,d),p),GT{},gt_rev(p,value(base,c,d),lt)) :
    {R.nearest(_,False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}
  %Equal.sym(Bool,Nat.is_eq(d,0n),False{},nonzero) : {True{} == R.nearest(EQ{},Bool.not(_),odd,sticky) : Bool}
  Equal.sym(Bool,Bool.or(sticky,True{}),True{},or_true(sticky))

def tie(+base: Nat, +c: Nat, d: Nat, +odd: Bool, +sticky: Bool) ->
    {R.nearest(Nat.cmp(value(base,c,d),Nat.mul(c,base)),False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}:
  match d:
    case 0n:
      tie_zero(base,c,0n,odd,sticky,{==})
    case 1n+ +p:
      tie_pos(base,c,1n+p,odd,sticky,{==},{==})

def reverse_lt(a: Nat, b: Nat, e: {Nat.cmp(a,b) == GT{} : Cmp}) -> N.lt(b,a):
  match a b:
    case 0n 0n:
      Empty.absurd(N.lt(0n,0n),T.false_true(Equal.cong(Cmp,Bool,Cmp.is_gt,EQ{},GT{},e)))
    case 0n 1n+ +q:
      Empty.absurd(N.lt(1n+q,0n),T.false_true(Equal.cong(Cmp,Bool,Cmp.is_gt,LT{},GT{},e)))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      reverse_lt(p,q,e)

def compare_high(high: Cmp, +base: Nat, +c: Nat, +d: Nat, +half: Nat, +odd: Bool, +sticky: Bool,
    p: N.lt(0n,base), bd: N.lt(d,base), eq: {Nat.cmp(c,half) == high : Cmp}) ->
    {R.nearest(Nat.cmp(value(base,c,d),Nat.mul(half,base)),False{},odd,sticky) == R.nearest(high,Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}:
  match high:
    case LT{}:
      +lt = rem_lt(base,c,d,half,Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(c,half),LT{},eq),bd)
      %Equal.sym(Cmp,Nat.cmp(value(base,c,d),Nat.mul(half,base)),LT{},lt_tag(Nat.cmp(value(base,c,d),Nat.mul(half,base)),lt)) :
        {R.nearest(_,False{},odd,sticky) == False{} : Bool}
      {==}
    case GT{}:
      +ch = reverse_lt(c,half,eq)
      +lt = rem_gt(base,c,d,half,p,ch)
      %Equal.sym(Cmp,Nat.cmp(value(base,c,d),Nat.mul(half,base)),GT{},gt_rev(Nat.mul(half,base),value(base,c,d),lt)) :
        {R.nearest(_,False{},odd,sticky) == True{} : Bool}
      {==}
    case EQ{}:
      %eq_cmp(c,half,eq) :
        {R.nearest(Nat.cmp(value(base,c,d),Nat.mul(_,base)),False{},odd,sticky) == R.nearest(EQ{},Bool.not(Nat.is_eq(d,0n)),odd,sticky) : Bool}
      tie(base,c,d,odd,sticky)

def masked_odd(w: U32) -> {U32.is_eq(U32.and(w,1),1) == Nat.is_eq(Nat.mod(U32.to_nat(w),2n),1n) : Bool}:
  match w:
    case U32{+bits}:
      +a = U32.and(U32{bits},1)
      %Equal.sym(Bool,U32.is_eq(a,1),Nat.is_eq(U32.to_nat(a),1n),L.u32_is_eq_nat(a,1)) :
        {_ == Nat.is_eq(Nat.mod(U32.to_nat(U32{bits}),2n),1n) : Bool}
      %Equal.sym(U32,a,U32{W.low(32n,1n,bits)},W.and_mask_word(U32{bits},1)) :
        {Nat.is_eq(U32.to_nat(_),1n) == Nat.is_eq(Nat.mod(U32.to_nat(U32{bits}),2n),1n) : Bool}
      Equal.cong(Nat,Bool,n => Nat.is_eq(n,1n),Word.to_nat(32n,W.low(32n,1n,bits)),Nat.mod(Word.to_nat(32n,bits),2n),W.low_mod(32n,1n,bits))

def exact_halfway(+c: U32, +d: U32, +lo: U32, +sticky: Bool) ->
    {F.round.should(c,d,lo,sticky) ==
      R.nearest(Nat.cmp(value(L.pow2(32n),U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),L.pow2(32n))),
        False{},Nat.is_eq(Nat.mod(U32.to_nat(lo),2n),1n),sticky) : Bool}:
  +base = L.pow2(32n)
  +h = U32.to_nat(2147483648)
  +hi = U32.to_nat(c)
  +low = U32.to_nat(d)
  +cmp = U32.cmp(c,2147483648)
  +odd = U32.is_eq(U32.and(lo,1),1)
  +whole = Nat.cmp(value(base,hi,low),Nat.mul(h,base))
  %Equal.sym(Bool,F.round.should(c,d,lo,sticky),R.nearest(cmp,Bool.not(U32.is_zero(d)),odd,sticky),R.decision(c,d,lo,sticky)) :
    {_ == R.nearest(whole,False{},Nat.is_eq(Nat.mod(U32.to_nat(lo),2n),1n),sticky) : Bool}
  %masked_odd(lo) : {R.nearest(cmp,Bool.not(U32.is_zero(d)),odd,sticky) == R.nearest(whole,False{},_,sticky) : Bool}
  %Equal.sym(Bool,U32.is_zero(d),Nat.is_eq(low,0n),L.u32_is_eq_nat(d,0)) :
    {R.nearest(cmp,Bool.not(_),odd,sticky) == R.nearest(whole,False{},odd,sticky) : Bool}
  Equal.sym(Bool,R.nearest(whole,False{},odd,sticky),R.nearest(cmp,Bool.not(Nat.is_eq(low,0n)),odd,sticky),
    compare_high(cmp,base,hi,low,h,odd,sticky,W.pow2_pos(32n),L.u32_to_nat_lt(d),Equal.sym(Cmp,cmp,Nat.cmp(hi,h),L.u32_cmp_nat(c,2147483648))))
