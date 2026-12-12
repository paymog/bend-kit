import Base
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-retained-proof.bend as Scale
import ./decimal-whole-shift-proof.bend as Whole
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-rational-round-proof.bend as Rational
import ./round-even-proof.bend as Even
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def doubled(+d: Nat) -> Nat: Nat.add(d,d)

def recombine(+d: Nat,+q: Nat,+digit: Nat,+r: Nat,+next: Nat,split: {D.push(10n,next,digit) == q : Nat}) ->
    {D.push(d,q,r) == D.push(Nat.mul(10n,d),next,D.push(d,digit,r)) : Nat}:
  +x = Nat.mul(next,10n)
  +y = Nat.mul(x,d)
  +z = Nat.mul(next,Nat.mul(10n,d))
  +w = Nat.mul(digit,d)
  +out = Nat.add(z,Nat.add(w,r))
  +e = Equal.trans(Nat,Nat.mul(q,d),Nat.mul(Nat.add(x,digit),d),Nat.add(y,w),
    Equal.cong(Nat,Nat,j => Nat.mul(j,d),q,Nat.add(x,digit),Equal.sym(Nat,Nat.add(x,digit),q,split)),N.add_mul(x,digit,d))
  Equal.trans(Nat,D.push(d,q,r),Nat.add(Nat.add(y,w),r),out,Equal.cong(Nat,Nat,j => Nat.add(j,r),Nat.mul(q,d),Nat.add(y,w),e),
    Equal.trans(Nat,Nat.add(Nat.add(y,w),r),Nat.add(y,Nat.add(w,r)),out,N.add_assoc(y,w,r),
      Equal.cong(Nat,Nat,j => Nat.add(j,Nat.add(w,r)),y,z,N.mul_assoc(next,10n,d))))

def next_bound(+d: Nat,+digit: Nat,+rem: Nat,fit: N.lt(rem,d),ten: N.lt(digit,10n)) -> N.lt(D.push(d,digit,rem),Nat.mul(10n,d)):
  Rem.rem_lt(d,digit,rem,10n,ten,fit)

def tail_at(tail: Bool,nonzero: Bool,+a: Nat,+r: Nat,ta: {nonzero == Nat.is_lt(0n,a) : Bool},tr: {tail == Nat.is_lt(0n,r) : Bool}) ->
    {Bool.or(tail,nonzero) == Nat.is_lt(0n,Nat.add(a,r)) : Bool}:
  match tail nonzero:
    case False{} False{}:
      +zr = N.le_antisymm(r,0n,N.le_of_not_lt(0n,r,Equal.sym(Bool,False{},Nat.is_lt(0n,r),tr)),N.zero_le(r))
      +za = N.le_antisymm(a,0n,N.le_of_not_lt(0n,a,Equal.sym(Bool,False{},Nat.is_lt(0n,a),ta)),N.zero_le(a))
      %Equal.sym(Nat,r,0n,zr) : {False{} == Nat.is_lt(0n,Nat.add(a,_)) : Bool}
      %Equal.sym(Nat,a,0n,za) : {False{} == Nat.is_lt(0n,Nat.add(_,0n)) : Bool}
      {==}
    case True{} _:
      Equal.sym(Bool,Nat.is_lt(0n,Nat.add(a,r)),True{},N.lt_of_lt_of_le(0n,r,Nat.add(a,r),Equal.sym(Bool,True{},Nat.is_lt(0n,r),tr),N.le_add_left(r,a)))
    case False{} True{}:
      Equal.sym(Bool,Nat.is_lt(0n,Nat.add(a,r)),True{},N.lt_of_lt_of_le(0n,a,Nat.add(a,r),Equal.sym(Bool,True{},Nat.is_lt(0n,a),ta),N.le_add_right(a,r)))

def round_digit(+tail: Bool,+odd: Bool,+digit: Nat,+rem: Nat,+d: Nat,
    pos: N.lt(0n,d),fit: N.lt(rem,d),live: {tail == Nat.is_lt(0n,rem) : Bool}) ->
    {Even.nearest(Nat.cmp(digit,5n),False{},odd,tail) == Even.nearest(Nat.cmp(D.push(d,digit,rem),Nat.mul(5n,d)),False{},odd,False{}) : Bool}:
  Rational.exact(digit,5n,d,rem,odd,tail,pos,fit,live)

def native_round(+digit: U32,+odd: Bool,+tail: Bool) -> Bool:
  Bool.or(U32.is_gt(digit,5),Bool.and(U32.is_eq(digit,5),Bool.or(tail,odd)))

def cmp_round(cmp: Cmp,+odd: Bool,+tail: Bool) ->
    {Bool.or(Cmp.is_gt(cmp),Bool.and(Cmp.is_eq(cmp),Bool.or(tail,odd))) == Even.nearest(cmp,False{},odd,tail) : Bool}:
  match cmp tail:
    case LT{} _: {==}
    case GT{} _: {==}
    case EQ{} False{}: {==}
    case EQ{} True{}: {==}

def machine_round(+digit: U32,+odd: Bool,+tail: Bool) ->
    {native_round(digit,odd,tail) == Even.nearest(Nat.cmp(U32.to_nat(digit),5n),False{},odd,tail) : Bool}:
  %Equal.sym(Cmp,U32.cmp(digit,5),Nat.cmp(U32.to_nat(digit),5n),L.u32_cmp_nat(digit,5)) :
    {Bool.or(Cmp.is_gt(_),Bool.and(Cmp.is_eq(_),Bool.or(tail,odd))) == Even.nearest(Nat.cmp(U32.to_nat(digit),5n),False{},odd,tail) : Bool}
  cmp_round(Nat.cmp(U32.to_nat(digit),5n),odd,tail)

def equal_side(up: Bool,+a: Nat,+b: Nat,eq: {a == b : Nat}) -> Sym.Side(up,a,b):
  match up:
    case True{}: Cell.le_right_at(b,b,a,Equal.sym(Nat,a,b,eq),N.le_refl(b))
    case False{}: Cell.le_right_at(a,a,b,eq,N.le_refl(a))

def weak_side(cmp: Cmp,+a: Nat,+b: Nat,+odd: Bool,test: {Nat.cmp(a,b) == cmp : Cmp}) -> Sym.Side(Even.nearest(cmp,False{},odd,False{}),a,b):
  match cmp:
    case LT{}: N.le_of_lt(a,b,Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(a,b),LT{},test))
    case GT{}: N.le_of_lt(b,a,Rem.reverse_lt(a,b,test))
    case EQ{}: equal_side(odd,a,b,Rem.eq_cmp(a,b,test))

def coarse_round(+digit: U32,+rem: Nat,+d: Nat,+odd: Bool,+tail: Bool,pos: N.lt(0n,d),fit: N.lt(rem,d),live: {tail == Nat.is_lt(0n,rem) : Bool}) ->
    Sym.Side(native_round(digit,odd,tail),D.push(d,U32.to_nat(digit),rem),Nat.mul(5n,d)):
  +a = D.push(d,U32.to_nat(digit),rem)
  +b = Nat.mul(5n,d)
  +c = Nat.cmp(a,b)
  +old = Even.nearest(Nat.cmp(U32.to_nat(digit),5n),False{},odd,tail)
  +new = Even.nearest(c,False{},odd,False{})
  +rank = Equal.trans(Bool,native_round(digit,odd,tail),old,new,machine_round(digit,odd,tail),round_digit(tail,odd,U32.to_nat(digit),rem,d,pos,fit,live))
  %Equal.sym(Bool,native_round(digit,odd,tail),new,rank) : Sym.Side(_,a,b)
  weak_side(c,a,b,odd,{==})

def scaled_nonzero(x: Nat,+d: Nat,pos: N.lt(0n,d)) ->
    {Nat.is_lt(0n,x) == Nat.is_lt(0n,Nat.mul(x,d)) : Bool}:
  match x:
    case 0n: {==}
    case 1n+ +k: Equal.sym(Bool,Nat.is_lt(0n,Nat.mul(1n+k,d)),True{},Scale.scale_strict(0n,1n+k,d,pos,{==}))

def digit_tail(+digit: U32,+rem: Nat,+den: Nat,+tail: Bool,pos: N.lt(0n,den),live: {tail == Nat.is_lt(0n,rem) : Bool}) ->
    {Bool.or(tail,Bool.not(U32.is_zero(digit))) == Nat.is_lt(0n,D.push(den,U32.to_nat(digit),rem)) : Bool}:
  +d = U32.to_nat(digit)
  +n = Bool.not(U32.is_zero(digit))
  +rank = Equal.trans(Bool,n,Bool.not(Nat.is_eq(d,0n)),Nat.is_lt(0n,d),
    Equal.cong(Bool,Bool,Bool.not,U32.is_zero(digit),Nat.is_eq(d,0n),L.u32_is_eq_nat(digit,0)),Whole.nonzero(d))
  tail_at(tail,n,Nat.mul(d,den),rem,Equal.trans(Bool,n,Nat.is_lt(0n,d),Nat.is_lt(0n,Nat.mul(d,den)),rank,scaled_nonzero(d,den,pos)),live)
