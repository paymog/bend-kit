import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-order-proof.bend as Order
import ./decimal-sub-proof.bend as Sub
import ./decimal-fast-sub-proof.bend as SmallSub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_below(+w: U32,+base: Nat,eq: {L.pow2(32n) == base : Nat}) -> N.lt(U32.to_nat(w),base):
  %eq : N.lt(U32.to_nat(w),_)
  L.u32_to_nat_lt(w)

def clear_at(top: Bool,+a: U32,+b: U32,+base: Nat,+half: Nat,word: {L.pow2(31n) == half : Nat},
    flag: {Q.top_u32(a) == top : Bool},fit: N.lt(W.rank(base,F.W2{a,b}),Nat.mul(half,base))) -> {Q.top_u32(a) == False{} : Bool}:
  match top:
    case False{}: flag
    case True{}:
      +v = W.rank(base,F.W2{a,b})
      +m = Nat.mul(half,base)
      Empty.absurd({Q.top_u32(a) == False{} : Bool},N.lt_irrefl(v)(N.lt_of_lt_of_le(v,m,v,fit,Q.push_lower(half,U32.to_nat(a),U32.to_nat(b),base,Q.top_at(a,half,word,flag)))))

def shift(w: F.W2,+bit: Bool,+base: Nat,+half: Nat,+width: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},
    fit: N.lt(W.rank(base,w),Nat.mul(half,base))) -> {W.rank(base,F.W2.shl1(w,F.u01(bit))) == L.bit(bit,W.rank(base,w)) : Nat}:
  match w:
    case F.W2{+a,+b}:
      Q.stack_limb(U32.to_nat(a),b,U32.to_nat(U32.or(U32.shln(a,1n),U32.shrn(b,31n))),bit,F.u01(bit),base,width,
        Q.high_limb(a,b,base,width,clear_at(Q.top_u32(a),a,b,base,half,halfword,{==},fit)),{==})

def highs(below: Bool,+base: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat,flag: {Nat.is_lt(a,b) == below : Bool},
    fit: N.lt(x,base),order: N.le(Q.push(base,b,y),Q.push(base,a,x))) -> N.le(b,a):
  match below:
    case False{}: N.le_of_not_lt(a,b,flag)
    case True{}:
      +p = Q.push(base,a,x)
      +q = Q.push(base,b,y)
      Empty.absurd(N.le(b,a),N.lt_irrefl(p)(N.lt_of_lt_of_le(p,q,p,Order.lt_rank(base,a,x,b,y,flag,fit),order)))

def borrowed_highs(below: Bool,+base: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat,flag: {Nat.is_lt(b,a) == below : Bool},
    low: N.lt(x,y),high: N.le(b,a),order: N.le(Q.push(base,b,y),Q.push(base,a,x))) -> N.le(1n+b,a):
  match below:
    case True{}: N.succ_le_of_lt(b,a,flag)
    case False{}:
      +eq = N.le_antisymm(b,a,high,N.le_of_not_lt(b,a,flag))
      +p = Q.push(base,a,x)
      +q = Q.push(base,b,y)
      +lt : N.lt(p,q) = (%Equal.sym(Nat,b,a,eq) : N.lt(p,Q.push(base,_,y)); N.add_lt_add_left(x,y,Nat.mul(a,base),low))
      Empty.absurd(N.le(1n+b,a),N.lt_irrefl(p)(N.lt_of_lt_of_le(p,q,p,lt,order)))

def sum_pairs(+a: Nat,+x: Nat,+b: Nat,+y: Nat) ->
    {Nat.add(Nat.add(a,x),Nat.add(b,y)) == Nat.add(Nat.add(a,b),Nat.add(x,y)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,x),Nat.add(b,y)),Nat.add(a,Nat.add(x,Nat.add(b,y))),N.add_assoc(a,x,Nat.add(b,y))) : {_ == Nat.add(Nat.add(a,b),Nat.add(x,y)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(x,y)),Nat.add(a,Nat.add(b,Nat.add(x,y))),N.add_assoc(a,b,Nat.add(x,y))) : {Nat.add(a,Nat.add(x,Nat.add(b,y))) == _ : Nat}
  Equal.cong(Nat,Nat,z => Nat.add(a,z),Nat.add(x,Nat.add(b,y)),Nat.add(b,Nat.add(x,y)),
    Equal.trans(Nat,Nat.add(x,Nat.add(b,y)),Nat.add(Nat.add(x,b),y),Nat.add(b,Nat.add(x,y)),
      Equal.sym(Nat,Nat.add(Nat.add(x,b),y),Nat.add(x,Nat.add(b,y)),N.add_assoc(x,b,y)),
      Equal.trans(Nat,Nat.add(Nat.add(x,b),y),Nat.add(Nat.add(b,x),y),Nat.add(b,Nat.add(x,y)),
        Equal.cong(Nat,Nat,z => Nat.add(z,y),Nat.add(x,b),Nat.add(b,x),N.add_comm(x,b)),N.add_assoc(b,x,y))))

def sum_rank(+base: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat) ->
    {Nat.add(Q.push(base,a,x),Q.push(base,b,y)) == Q.push(base,Nat.add(a,b),Nat.add(x,y)) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),base),Nat.add(Nat.mul(a,base),Nat.mul(b,base)),N.add_mul(a,b,base)) :
    {Nat.add(Q.push(base,a,x),Q.push(base,b,y)) == Nat.add(_,Nat.add(x,y)) : Nat}
  sum_pairs(Nat.mul(a,base),x,Nat.mul(b,base),y)

def unborrowed(+base: Nat,+a: U32,+x: U32,+b: U32,+y: U32,
    +high: N.le(U32.to_nat(b),U32.to_nat(a)),+low: N.le(U32.to_nat(y),U32.to_nat(x))) ->
    {Nat.add(W.rank(base,F.W2{U32.sub(U32.sub(a,b),0),U32.sub(x,y)}),W.rank(base,F.W2{b,y})) == W.rank(base,F.W2{a,x}) : Nat}:
  +h = U32.to_nat(U32.sub(U32.sub(a,b),0))
  +l = U32.to_nat(U32.sub(x,y))
  +p = U32.to_nat(b)
  +q = U32.to_nat(y)
  +hi = Sub.word_sub(a,b,0,U32.to_nat(a),{==},(%N.add_zero_sym(p) : N.le(_,U32.to_nat(a)); high))
  +lo = L.u32_sub_nat(x,y,low)
  %Equal.sym(Nat,Nat.add(Q.push(base,h,l),Q.push(base,p,q)),Q.push(base,Nat.add(h,p),Nat.add(l,q)),sum_rank(base,h,l,p,q)) : {_ == W.rank(base,F.W2{a,x}) : Nat}
  %Equal.sym(Nat,h,Nat.sub(U32.to_nat(a),Nat.add(p,0n)),hi) : {Q.push(base,Nat.add(_,p),Nat.add(l,q)) == W.rank(base,F.W2{a,x}) : Nat}
  %Equal.sym(Nat,Nat.add(p,0n),p,N.add_zero(p)) : {Q.push(base,Nat.add(Nat.sub(U32.to_nat(a),_),p),Nat.add(l,q)) == W.rank(base,F.W2{a,x}) : Nat}
  %Equal.sym(Nat,l,Nat.sub(U32.to_nat(x),q),lo) : {Q.push(base,Nat.add(Nat.sub(U32.to_nat(a),p),p),Nat.add(_,q)) == W.rank(base,F.W2{a,x}) : Nat}
  Equal.trans(Nat,Q.push(base,Nat.add(Nat.sub(U32.to_nat(a),p),p),Nat.add(Nat.sub(U32.to_nat(x),q),q)),
    Q.push(base,U32.to_nat(a),Nat.add(Nat.sub(U32.to_nat(x),q),q)),W.rank(base,F.W2{a,x}),
    Equal.cong(Nat,Nat,z => Q.push(base,z,Nat.add(Nat.sub(U32.to_nat(x),q),q)),Nat.add(Nat.sub(U32.to_nat(a),p),p),U32.to_nat(a),N.sub_add_cancel(U32.to_nat(a),p,high)),
    Equal.cong(Nat,Nat,z => Q.push(base,U32.to_nat(a),z),Nat.add(Nat.sub(U32.to_nat(x),q),q),U32.to_nat(x),N.sub_add_cancel(U32.to_nat(x),q,low)))

def borrowed(+base: Nat,+a: U32,+x: U32,+b: U32,+y: U32,+word: {L.pow2(32n) == base : Nat},
    high: N.le(1n+U32.to_nat(b),U32.to_nat(a)),low: N.lt(U32.to_nat(x),U32.to_nat(y))) ->
    {Nat.add(W.rank(base,F.W2{U32.sub(U32.sub(a,b),1),U32.sub(x,y)}),W.rank(base,F.W2{b,y})) == W.rank(base,F.W2{a,x}) : Nat}:
  +h = U32.to_nat(U32.sub(U32.sub(a,b),1))
  +l = U32.to_nat(U32.sub(x,y))
  +p = U32.to_nat(b)
  +q = U32.to_nat(y)
  +u = U32.to_nat(a)
  +v = U32.to_nat(x)
  +s = Nat.add(h,p)
  +c : {Nat.add(p,1n) == 1n+p : Nat} = N.add_comm(p,1n)
  +high_fit : N.le(Nat.add(p,1n),u) = (%Equal.sym(Nat,Nat.add(p,1n),1n+p,c) : N.le(_,u); high)
  +hi : {Nat.add(s,1n) == u : Nat} =
    (%N.add_assoc_sym(h,p,1n) : {_ == u : Nat}
     %Equal.sym(Nat,h,Nat.sub(u,Nat.add(p,1n)),Sub.word_sub(a,b,1,u,{==},high_fit)) : {Nat.add(_,Nat.add(p,1n)) == u : Nat}
     N.sub_add_cancel(u,Nat.add(p,1n),high_fit))
  +lo_fit = N.le_trans(q,base,Nat.add(v,base),N.le_of_lt(q,base,word_below(y,base,word)),N.le_add_left(base,v))
  +eq : {l == Nat.sub(Nat.add(v,base),q) : Nat} = Equal.trans(Nat,l,Nat.sub(Nat.add(v,L.pow2(32n)),q),Nat.sub(Nat.add(v,base),q),L.u32_sub_wrap(x,y,low),
    Equal.cong(Nat,Nat,z => Nat.sub(Nat.add(v,z),q),L.pow2(32n),base,word))
  +lo : {Nat.add(l,q) == Nat.add(v,base) : Nat} =
    (%Equal.sym(Nat,l,Nat.sub(Nat.add(v,base),q),eq) : {Nat.add(_,q) == Nat.add(v,base) : Nat}; N.sub_add_cancel(Nat.add(v,base),q,lo_fit))
  +dst = Q.push(base,u,v)
  %Equal.sym(Nat,Nat.add(Q.push(base,h,l),Q.push(base,p,q)),Q.push(base,s,Nat.add(l,q)),sum_rank(base,h,l,p,q)) : {_ == dst : Nat}
  %Equal.sym(Nat,Nat.add(l,q),Nat.add(v,base),lo) : {Q.push(base,s,_) == dst : Nat}
  %N.add_assoc(Nat.mul(s,base),v,base) : {_ == dst : Nat}
  SmallSub.join_at(base,s,u,v,v,base,hi,{==})

def subtract_at(br: Bool,+base: Nat,+a: U32,+x: U32,+b: U32,+y: U32,+word: {L.pow2(32n) == base : Nat},
    +test: {Nat.is_lt(U32.to_nat(x),U32.to_nat(y)) == br : Bool},+order: N.le(W.rank(base,F.W2{b,y}),W.rank(base,F.W2{a,x})),
    high: N.le(U32.to_nat(b),U32.to_nat(a))) ->
    {Nat.add(W.rank(base,F.W2{U32.sub(U32.sub(a,b),F.u01(br)),U32.sub(x,y)}),W.rank(base,F.W2{b,y})) == W.rank(base,F.W2{a,x}) : Nat}:
  match br:
    case True{}:
      +u = U32.to_nat(a)
      +p = U32.to_nat(b)
      borrowed(base,a,x,b,y,word,borrowed_highs(Nat.is_lt(p,u),base,u,U32.to_nat(x),p,U32.to_nat(y),{==},test,high,order),test)
    case False{}: unborrowed(base,a,x,b,y,high,N.le_of_not_lt(U32.to_nat(x),U32.to_nat(y),test))

def subtract(+base: Nat,a: F.W2,b: F.W2,+word: {L.pow2(32n) == base : Nat},+order: N.le(W.rank(base,b),W.rank(base,a))) ->
    {Nat.add(W.rank(base,F.W2.sub(a,b)),W.rank(base,b)) == W.rank(base,a) : Nat}:
  match a b:
    case F.W2{+ah,+al} F.W2{+bh,+bl}:
      +f = U32.is_lt(al,bl)
      +u = U32.to_nat(ah)
      +v = U32.to_nat(al)
      +p = U32.to_nat(bh)
      +q = U32.to_nat(bl)
      subtract_at(f,base,ah,al,bh,bl,word,Equal.sym(Bool,f,Nat.is_lt(v,q),L.u32_is_lt_nat(al,bl)),order,
        highs(Nat.is_lt(u,p),base,u,v,p,q,{==},word_below(al,base,word),order))
