import Base
import ./f64.bend as F
import ./trunc-order-bits.bend as B
import ../bits/field-proof.bend as W

def low_nonzero(n: Nat, w: Word(1n+n)) -> Bool:
  match n w:
    case 0n WCon{b,WNil{}}:
      False{}
    case 1n+p WCon{b,t}:
      Bool.or(b,low_nonzero(p,t))

def gt_eq(nonzero: Bool) -> Cmp:
  match nonzero:
    case False{}:
      EQ{}
    case True{}:
      GT{}

def half_cmp(upper: Bool, rest: Bool) -> Cmp:
  match upper:
    case False{}:
      LT{}
    case True{}:
      gt_eq(rest)

def cmp_step(bit: Bool, top: Bool, other: Bool) ->
    {Word.cmp.fin(bit,False{},half_cmp(top,other)) == half_cmp(top,Bool.or(bit,other)) : Cmp}:
  match bit top other:
    case _ False{} _:
      {==}
    case False{} True{} False{}:
      {==}
    case True{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} True{} True{}:
      {==}

def word_half(n: Nat, w: Word(1n+n)) -> {Word.cmp(1n+n,w,B.sign_mask(n)) == half_cmp(B.top(n,w),low_nonzero(n,w)) : Cmp}:
  match n w:
    case 0n WCon{False{},WNil{}}:
      {==}
    case 0n WCon{True{},WNil{}}:
      {==}
    case 1n+ +p WCon{+b,+t}:
      %Equal.sym(Cmp,Word.cmp(1n+p,t,B.sign_mask(p)),half_cmp(B.top(p,t),low_nonzero(p,t)),word_half(p,t)) :
        {Word.cmp.fin(b,False{},_) == half_cmp(B.top(p,t),Bool.or(b,low_nonzero(p,t))) : Cmp}
      cmp_step(b,B.top(p,t),low_nonzero(p,t))

def zero_step(bit: Bool, other: Bool) ->
    {Word.cmp.fin(bit,False{},gt_eq(other)) == gt_eq(Bool.or(bit,other)) : Cmp}:
  match bit other:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def low_cmp(n: Nat, w: Word(1n+n)) -> {Word.cmp(1n+n,W.low(1n+n,n,w),Word.zero(1n+n)) == gt_eq(low_nonzero(n,w)) : Cmp}:
  match n w:
    case 0n WCon{b,WNil{}}:
      {==}
    case 1n+ +p WCon{+b,+t}:
      %Equal.sym(Cmp,Word.cmp(1n+p,W.low(1n+p,p,t),Word.zero(1n+p)),gt_eq(low_nonzero(p,t)),low_cmp(p,t)) :
        {Word.cmp.fin(b,False{},_) == gt_eq(Bool.or(b,low_nonzero(p,t))) : Cmp}
      zero_step(b,low_nonzero(p,t))

def nonzero_gt(nz: Bool) -> {Bool.not(Cmp.is_eq(gt_eq(nz))) == nz : Bool}:
  match nz:
    case False{}:
      {==}
    case True{}:
      {==}

def low_test(w: Word(32n)) -> {Bool.not(U32.is_zero(U32.and(U32{w},2147483647))) == low_nonzero(31n,w) : Bool}:
  +v = w
  %Equal.sym(U32,U32.and(U32{v},2147483647),U32{W.low(32n,31n,v)},W.and_mask_word(U32{v},31)) :
    {Bool.not(U32.is_zero(_)) == low_nonzero(31n,v) : Bool}
  %Equal.sym(Cmp,Word.cmp(32n,W.low(32n,31n,v),Word.zero(32n)),gt_eq(low_nonzero(31n,v)),low_cmp(31n,v)) :
    {Bool.not(Cmp.is_eq(_)) == low_nonzero(31n,v) : Bool}
  nonzero_gt(low_nonzero(31n,v))

# Compare the discarded fraction with one half. Extra nonzero tail bits
# move an apparent tie above half; a genuine tie increments only an odd quotient.
def nearest(cmp: Cmp, tail: Bool, odd: Bool, sticky: Bool) -> Bool:
  match cmp:
    case LT{}:
      False{}
    case GT{}:
      True{}
    case EQ{}:
      Bool.or(sticky,Bool.or(tail,odd))

def choose(high: Bool, rest: Bool, +tail: Bool, +odd: Bool, sticky: Bool) ->
    {Bool.and(high,Bool.or(Bool.or(sticky,rest),Bool.or(tail,odd))) == nearest(half_cmp(high,rest),tail,odd,sticky) : Bool}:
  match high rest sticky:
    case False{} _ _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def high_test(+w: Word(32n)) -> {U32.is_ge(U32{w},2147483648) == B.top(31n,w) : Bool}:
  Equal.trans(Bool,U32.is_ge(U32{w},2147483648),U32.is_le(2147483648,U32{w}),B.top(31n,w),B.ge_as_le(U32{w},2147483648),B.sign_ge(31n,w))

def decision(c: U32, +d: U32, +lo: U32, +sticky: Bool) ->
    {F.round.should(c,d,lo,sticky) == nearest(U32.cmp(c,2147483648),Bool.not(U32.is_zero(d)),U32.is_eq(U32.and(lo,1),1),sticky) : Bool}:
  match c:
    case U32{+w}:
      +r = low_nonzero(31n,w)
      +top = B.top(31n,w)
      +tail = Bool.not(U32.is_zero(d))
      +odd = U32.is_eq(U32.and(lo,1),1)
      %Equal.sym(Bool,U32.is_ge(U32{w},2147483648),top,high_test(w)) :
        {Bool.and(_,Bool.or(Bool.or(sticky,Bool.not(U32.is_zero(U32.and(U32{w},2147483647)))),Bool.or(tail,odd))) == nearest(U32.cmp(U32{w},2147483648),tail,odd,sticky) : Bool}
      %Equal.sym(Bool,Bool.not(U32.is_zero(U32.and(U32{w},2147483647))),r,low_test(w)) :
        {Bool.and(top,Bool.or(Bool.or(sticky,_),Bool.or(tail,odd))) == nearest(U32.cmp(U32{w},2147483648),tail,odd,sticky) : Bool}
      %Equal.sym(Cmp,U32.cmp(U32{w},2147483648),half_cmp(top,r),word_half(31n,w)) :
        {Bool.and(top,Bool.or(Bool.or(sticky,r),Bool.or(tail,odd))) == nearest(_,tail,odd,sticky) : Bool}
      choose(top,r,tail,odd,sticky)
