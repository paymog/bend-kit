import Base
import ./decimal-reader-left-cell-proof.bend as Scale
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-retained-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def split(+x: Nat,+d: Nat) -> {Nat.add(Nat.mul(Nat.div(x,d),d),Nat.mod(x,d)) == x : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.div(x,d),d),Nat.mul(d,Nat.div(x,d)),N.mul_comm(Nat.div(x,d),d)) :
    {Nat.add(_,Nat.mod(x,d)) == x : Nat}
  N.div_add_mod(x,d)

def mod_fit(d: Nat,+x: Nat,pos: N.lt(0n,d)) -> N.lt(Nat.mod(x,d),d):
  match d:
    case 0n: Empty.absurd(N.lt(Nat.mod(x,0n),0n),N.lt_zero(0n)(pos))
    case 1n+p: N.mod_lt(x,p)

def below(+x: Nat,+d: Nat,pos: N.lt(0n,d),fit: N.lt(x,d)) -> {Nat.div(x,d) == 0n : Nat}:
  Equal.sym(Nat,0n,Nat.div(x,d),L.div_unique(d,0n,x,x,pos,fit,{==}))

def id(+x: Nat) -> {Nat.div(x,1n) == x : Nat}:
  +e : {Nat.add(Nat.mul(x,1n),0n) == x : Nat} =
    (%Equal.sym(Nat,Nat.add(Nat.mul(x,1n),0n),Nat.mul(x,1n),N.add_zero(Nat.mul(x,1n))) : {_ == x : Nat}; N.mul_one(x))
  Equal.sym(Nat,x,Nat.div(x,1n),L.div_unique(1n,x,0n,x,{==},{==},e))

def bound(+x: Nat,+d: Nat,pos: N.lt(0n,d)) -> N.le(Nat.div(x,d),x):
  +q = Nat.div(x,d)
  +m = Nat.mul(q,d)
  +small : N.le(q,m) = (%N.mul_one(q) : N.le(_,m); N.mul_le_mul_left(1n,d,q,N.succ_le_of_lt(0n,d,pos)))
  %split(x,d) : N.le(q,_)
  N.le_trans(q,m,Nat.add(m,Nat.mod(x,d)),small,N.le_add_right(m,Nat.mod(x,d)))

def scaled_tail(+a: Nat,+span: Nat,+rest: Nat,lt: N.lt(rest,span)) ->
    N.lt(Nat.add(Nat.mul(a,span),rest),Nat.mul(Nat.add(a,1n),span)):
  +p = Nat.mul(a,span)
  +s = Nat.mul(1n,span)
  %Equal.sym(Nat,Nat.mul(Nat.add(a,1n),span),Nat.add(p,s),N.add_mul(a,1n,span)) : N.lt(Nat.add(p,rest),_)
  %Equal.sym(Nat,s,span,N.one_mul(span)) : N.lt(Nat.add(p,rest),Nat.add(p,_))
  N.add_lt_add_left(rest,span,p,lt)

def double_span(+span: Nat) -> {Nat.mul(2n,span) == Nat.double(span) : Nat}:
  %Equal.sym(Nat,Nat.mul(2n,span),Nat.add(Nat.mul(1n,span),span),N.succ_mul(1n,span)) : {_ == Nat.double(span) : Nat}
  %Equal.sym(Nat,Nat.double(span),Nat.add(span,span),N.double_eq_add(span)) : {Nat.add(Nat.mul(1n,span),span) == _ : Nat}
  Equal.cong(Nat,Nat,v => Nat.add(v,span),Nat.mul(1n,span),span,N.one_mul(span))

def div_product(+x: Nat,+factor: Nat,+span: Nat,+fp: N.lt(0n,factor),+sp: N.lt(0n,span)) ->
    {Nat.div(x,Nat.mul(factor,span)) == Nat.div(Nat.div(x,span),factor) : Nat}:
  +v = Nat.div(x,span)
  +q = Nat.div(v,factor)
  +digit = Nat.mod(v,factor)
  +r = Nat.mod(x,span)
  +b = Nat.add(Nat.mul(digit,span),r)
  +s = Nat.mul(factor,span)
  +digit_bound : N.le(Nat.add(digit,1n),factor) =
    (%Equal.sym(Nat,Nat.add(digit,1n),1n+digit,N.add_comm(digit,1n)) : N.le(_,factor); N.succ_le_of_lt(digit,factor,mod_fit(factor,v,fp)))
  +hi : N.lt(b,s) =
    N.lt_of_lt_of_le(b,Nat.mul(Nat.add(digit,1n),span),s,scaled_tail(digit,span,r,mod_fit(span,x,sp)),
      N.mul_le_mul_right(Nat.add(digit,1n),factor,span,digit_bound))
  +packet : {Nat.add(Nat.mul(q,s),b) == x : Nat} = (
    %N.add_assoc(Nat.mul(q,s),Nat.mul(digit,span),r) : {_ == x : Nat}
    %Scale.scaled_split(q,factor,digit,span) : {Nat.add(_,r) == x : Nat}
    %Equal.sym(Nat,Nat.add(Nat.mul(q,factor),digit),v,split(v,factor)) : {Nat.add(Nat.mul(_,span),r) == x : Nat}
    split(x,span))
  Equal.sym(Nat,q,Nat.div(x,s),L.div_unique(s,q,b,x,Grid.mul_pos(factor,span,fp,sp),hi,packet))

def div_double(+x: Nat,+span: Nat,pos: N.lt(0n,span)) ->
    {Nat.div(x,Nat.double(span)) == Nat.div(Nat.div(x,span),2n) : Nat}:
  %double_span(span) : {Nat.div(x,_) == Nat.div(Nat.div(x,span),2n) : Nat}
  div_product(x,2n,span,{==},pos)

def div_scaled(+x: Nat,+d: Nat,+f: Nat,+dp: N.lt(0n,d),+fp: N.lt(0n,f)) ->
    {Nat.div(Nat.mul(x,f),Nat.mul(d,f)) == Nat.div(x,d) : Nat}:
  +q = Nat.div(x,d)
  +r = Nat.mod(x,d)
  +x1 = Nat.mul(x,f)
  +d1 = Nat.mul(d,f)
  +r1 = Nat.mul(r,f)
  +eq : {Nat.add(Nat.mul(q,d1),r1) == x1 : Nat} =
    (%Scale.scaled_split(q,d,r,f) : {_ == x1 : Nat}
     %Equal.sym(Nat,Nat.add(Nat.mul(q,d),r),x,split(x,d)) : {Nat.mul(_,f) == x1 : Nat}
     {==})
  Equal.sym(Nat,q,Nat.div(x1,d1),L.div_unique(d1,q,r1,x1,Grid.mul_pos(d,f,dp,fp),
    Order.scale_strict(r,d,f,fp,mod_fit(d,x,dp)),eq))

type LowBit<-n: Nat> is Data:
  LowBit{bit: Bool,rank: {L.scale(bit,1n) == n : Nat}}

def low_bit(n: Nat,room: N.lt(n,2n)) -> LowBit<n>:
  match n:
    case 0n: LowBit{False{},{==}}
    case 1n: LowBit{True{},{==}}
    case 2n+p: Empty.absurd(LowBit<2n+p>,N.lt_zero(p)(room))

def bit(+x: Nat) -> LowBit<Nat.mod(x,2n)>:
  low_bit(Nat.mod(x,2n),N.mod_lt(x,1n))


def scaled_bit(b: Bool,+q: Nat) -> {Nat.add(L.scale(b,1n),Nat.double(q)) == L.bit(b,q) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}
def advance(+x: Nat,+p: Nat,+b: Bool,e: {L.scale(b,1n) == Nat.mod(Nat.div(x,L.pow2(p)),2n) : Nat}) ->
    {L.bit(b,Nat.div(x,L.pow2(1n+p))) == Nat.div(x,L.pow2(p)) : Nat}:
  +span = L.pow2(p)
  +v = Nat.div(x,span)
  +q = Nat.div(v,2n)
  %Equal.sym(Nat,Nat.div(x,L.pow2(1n+p)),q,div_double(x,span,Field.pow2_pos(p))) : {L.bit(b,_) == v : Nat}
  %scaled_bit(b,q) : {_ == v : Nat}
  %Equal.sym(Nat,L.scale(b,1n),Nat.mod(v,2n),e) : {Nat.add(_,Nat.double(q)) == v : Nat}
  %double_span(q) : {Nat.add(Nat.mod(v,2n),_) == v : Nat}
  N.mod_add_div(v,2n)
