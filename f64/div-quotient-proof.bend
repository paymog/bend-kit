import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-retained-proof.bend as Order
import ./div-restoring-step-proof.bend as Step
import ./div-restoring-proof.bend as Run
import ./div-advance-proof.bend as Advance
import ./mul-round-radix-proof.bend as Radix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def guard(+a: Nat,+d: Nat,+base: Nat,+scale: Nat,+w: {L.pow2(32n) == base : Nat},
    +s: {L.pow2(116n) == scale : Nat},fit: N.lt(a,L.pow2(53n)),low: N.le(L.pow2(52n),d)) ->
    N.lt(Nat.mul(a,scale),Nat.mul(Wide.capacity(base),d)):
  +sp : N.lt(0n,scale) = (%s : N.lt(0n,_); Field.pow2_pos(116n))
  +x = Nat.mul(a,scale)
  +m = Nat.mul(L.pow2(53n),scale)
  +bound : N.lt(x,L.pow2(169n)) = (%Equal.sym(Nat,L.pow2(169n),m,Radix.product_power(53n,116n,169n,L.pow2(53n),scale,{==},{==},s)) : N.lt(x,_); Order.scale_strict(a,L.pow2(53n),scale,sp,fit))
  +sq = Nat.mul(base,base)
  +cube = Nat.mul(sq,base)
  +q = Nat.mul(base,cube)
  +two = Radix.product_power(32n,32n,64n,base,base,{==},w,w)
  +three = Radix.product_power(64n,32n,96n,sq,base,{==},two,w)
  +four = Radix.product_power(32n,96n,128n,base,cube,{==},w,three)
  +target = Nat.mul(q,d)
  +threshold : N.le(L.pow2(180n),target) =
    (%Equal.sym(Nat,L.pow2(180n),Nat.mul(q,L.pow2(52n)),Radix.product_power(128n,52n,180n,q,L.pow2(52n),{==},four,{==})) : N.le(_,target);
     N.mul_le_mul_left(L.pow2(52n),d,q,low))
  N.lt_of_lt_of_le(x,L.pow2(180n),target,N.lt_trans(x,L.pow2(169n),L.pow2(180n),bound,Field.pow2_lt(169n,180n,{==})),threshold)

def bits(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p: 11n+bits(p)

def consume(+n: Nat,+x: Nat,+k: Nat,+m: Nat,eq: {Nat.mul(n,L.pow2(Nat.add(k,m))) == x : Nat}) ->
    {Nat.mul(Nat.mul(n,L.pow2(k)),L.pow2(m)) == x : Nat}:
  %N.mul_assoc_sym(n,L.pow2(k),L.pow2(m)) : {_ == x : Nat}
  %Field.pow2_add(k,m) : {Nat.mul(n,_) == x : Nat}
  eq

def prefix(+n: Nat,+x: Nat,+k: Nat,+cap: Nat,fit: N.lt(x,cap),eq: {Nat.mul(n,L.pow2(k)) == x : Nat}) -> N.lt(n,cap):
  +m = L.pow2(k)
  +le : N.le(n,Nat.mul(n,m)) = (%N.mul_one(n) : N.le(_,Nat.mul(n,m)); N.mul_le_mul_left(1n,m,n,N.succ_le_of_lt(0n,m,Field.pow2_pos(k))))
  N.lt_of_le_of_lt(n,x,cap,(%eq : N.le(n,_); le),fit)

def advance(+b: Nat,+radix: Nat,+d: F.W2,+n: Nat,st: F.Step,fmt: Advance.Format<b,radix,W.rank(b,d)>,
    hi: N.lt(W.rank(b,d),L.pow2(53n)),fit: N.lt(Nat.mul(n,L.pow2(11n)),Nat.mul(Wide.capacity(b),W.rank(b,d))),
    valid: Step.State(b,W.rank(b,d),n,st)) -> Step.State(b,W.rank(b,d),Nat.mul(n,L.pow2(11n)),F.div.advance(st,d,11)):
  match st:
    case F.Step{+r,q}:
      (ledger,small) = valid
      Advance.step(b,radix,d,r,q,11,n,fmt,fit,ledger,N.lt_trans(W.rank(b,r),W.rank(b,d),L.pow2(53n),small,hi),{==})

def run(k: Nat,+b: Nat,+radix: Nat,+d: F.W2,+x: Nat,+n: Nat,+st: F.Step,+fmt: Advance.Format<b,radix,W.rank(b,d)>,
    pos: N.lt(0n,b),+hi: N.lt(W.rank(b,d),L.pow2(53n)),+fit: N.lt(x,Nat.mul(Wide.capacity(b),W.rank(b,d))),
    eq: {Nat.mul(n,L.pow2(bits(k))) == x : Nat},valid: Step.State(b,W.rank(b,d),n,st)) ->
    Run.Output(b,W.rank(b,d),x,F.div.go(k,st,d)):
  match k:
    case 0n:
      +e = Equal.trans(Nat,n,Nat.mul(n,1n),x,Equal.sym(Nat,Nat.mul(n,1n),n,N.mul_one(n)),eq)
      Run.complete(b,W.rank(b,d),x,st,pos,(%e : Step.State(b,W.rank(b,d),_,st); valid))
    case 1n+ +p:
      +t = Nat.mul(n,L.pow2(11n))
      +e = consume(n,x,11n,bits(p),eq)
      run(p,b,radix,d,x,t,F.div.advance(st,d,11),fmt,pos,hi,fit,e,
        advance(b,radix,d,n,st,fmt,hi,prefix(t,x,bits(p),Nat.mul(Wide.capacity(b),W.rank(b,d)),fit,e),valid))

def start(+k: Nat,+b: Nat,+radix: Nat,+a: F.W2,+d: F.W2,+x: Nat,+fmt: Advance.Format<b,radix,W.rank(b,d)>,
    pos: N.lt(0n,b),hi: N.lt(W.rank(b,d),L.pow2(53n)),+fit: N.lt(x,Nat.mul(Wide.capacity(b),W.rank(b,d))),
    small: N.lt(W.rank(b,a),L.pow2(53n)),count: {Nat.add(6n,bits(k)) == 116n : Nat},eq: {Nat.mul(W.rank(b,a),L.pow2(116n)) == x : Nat}) ->
    Run.Output(b,W.rank(b,d),x,F.div.go(k,F.div.advance(F.Step{a,F.W4{0,0,0,0}},d,6),d)):
  +n = W.rank(b,a)
  +t = Nat.mul(n,L.pow2(6n))
  +e = consume(n,x,6n,bits(k),(%Equal.sym(Nat,Nat.add(6n,bits(k)),116n,count) : {Nat.mul(n,L.pow2(_)) == x : Nat}; eq))
  +q : F.W4 = F.W4{0,0,0,0}
  run(k,b,radix,d,x,t,F.div.advance(F.Step{a,q},d,6),fmt,pos,hi,fit,e,
    Advance.step(b,radix,d,a,q,6,n,fmt,prefix(t,x,bits(k),Nat.mul(Wide.capacity(b),W.rank(b,d)),fit,e),{==},small,{==}))

def with_layout(+b: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+scale: Nat,+a: F.W2,+d: F.W2,
    layout: Radix.Layout<b,radix,half,limb,cap>,+s: {L.pow2(116n) == scale : Nat},+ac: N.lt(W.rank(b,a),L.pow2(53n)),
    +lo: N.le(L.pow2(52n),W.rank(b,d)),+dc: N.lt(W.rank(b,d),L.pow2(53n))) ->
    Run.Output(b,W.rank(b,d),Nat.mul(W.rank(b,a),scale),F.div.q(a,d)):
  Radix.Layout{+w,_,_,two,three,+pos,_,_,_,limbs,_,_,_,_,_,_} = layout
  +block = Equal.trans(Nat,L.pow2(64n),Nat.mul(b,b),Wide.square(b),two,{==})
  +n = W.rank(b,a)
  start(10n,b,radix,a,d,Nat.mul(n,scale),Advance.Format{w,pos,block,three,limbs,lo,dc},pos,dc,guard(n,W.rank(b,d),b,scale,w,s,ac,lo),ac,{==},
    Equal.cong(Nat,Nat,t => Nat.mul(n,t),L.pow2(116n),scale,s))

def exact(+base: Nat,+half: Nat,+scale: Nat,+a: F.W2,+d: F.W2,+w: {L.pow2(32n) == base : Nat},
    +h: {L.pow2(31n) == half : Nat},+s: {L.pow2(116n) == scale : Nat},+ac: N.lt(W.rank(base,a),L.pow2(53n)),
    +lo: N.le(L.pow2(52n),W.rank(base,d)),dc: N.lt(W.rank(base,d),L.pow2(53n))) ->
    Run.Output(base,W.rank(base,d),Nat.mul(W.rank(base,a),scale),F.div.q(a,d)):
  +layout : Radix.Layout<base,L.pow2(16n),U32.to_nat(2147483648),L.pow2(21n),L.pow2(117n)> =
    (%w : Radix.Layout<_,L.pow2(16n),U32.to_nat(2147483648),L.pow2(21n),L.pow2(117n)>; Radix.native())
  with_layout(base,U32.to_nat(2147483648),L.pow2(16n),L.pow2(21n),L.pow2(117n),scale,a,d,layout,s,ac,lo,dc)
