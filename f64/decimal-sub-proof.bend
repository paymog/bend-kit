import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def remain(b: Nat,+a: Nat,+w: Nat,h: N.le(Nat.add(b,w),a)) -> N.le(w,Nat.sub(a,b)):
  match b a:
    case 0n +x:
      %Equal.sym(Nat,Nat.sub(x,0n),x,N.sub_zero(x)) : N.le(w,_)
      h
    case 1n+p 0n: Empty.absurd(N.le(w,0n),T.false_true(h))
    case 1n+p 1n+q: remain(p,q,w,h)

def word_sub(+a: U32,+b: U32,+w: U32,+n: Nat,+e: {U32.to_nat(a) == n : Nat},+bound: N.le(Nat.add(U32.to_nat(b),U32.to_nat(w)),n)) ->
    {U32.to_nat(U32.sub(U32.sub(a,b),w)) == Nat.sub(n,Nat.add(U32.to_nat(b),U32.to_nat(w))) : Nat}:
  +nb = U32.to_nat(b)
  +nw = U32.to_nat(w)
  +k = Nat.add(nb,nw)
  +s = U32.sub(a,b)
  +sn = Nat.sub(n,nb)
  +ble = N.le_trans(nb,k,n,N.le_add_right(nb,nw),bound)
  +first : {U32.to_nat(s) == sn : Nat} =
    (%e : {U32.to_nat(s) == Nat.sub(_,nb) : Nat}
     L.u32_sub_nat(a,b,(%Equal.sym(Nat,U32.to_nat(a),n,e) : N.le(nb,_); ble)))
  +next : N.le(nw,U32.to_nat(s)) = (%Equal.sym(Nat,U32.to_nat(s),sn,first) : N.le(nw,_); remain(nb,n,nw,bound))
  %Equal.sym(Nat,Nat.sub(n,k),Nat.sub(sn,nw),Equal.sym(Nat,Nat.sub(sn,nw),Nat.sub(n,k),N.sub_sub(n,nb,nw))) :
    {U32.to_nat(U32.sub(s,w)) == _ : Nat}
  %first : {U32.to_nat(U32.sub(s,w)) == Nat.sub(_,nw) : Nat}
  L.u32_sub_nat(s,w,next)

def sub_word(+x: U32,+y: U32,+w: U32,+b: U32,+base: Nat,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},+radix: {U32.to_nat(b) == base : Nat},
    room: N.lt(Nat.add(U32.to_nat(x),base),cap),bound: N.le(Nat.add(U32.to_nat(y),U32.to_nat(w)),Nat.add(U32.to_nat(x),base))) ->
    {U32.to_nat(U32.sub(U32.sub(U32.add(x,b),y),w)) == Nat.sub(Nat.add(U32.to_nat(x),base),Nat.add(U32.to_nat(y),U32.to_nat(w))) : Nat}:
  +n = Nat.add(U32.to_nat(x),base)
  +fit : N.lt(Nat.add(U32.to_nat(x),U32.to_nat(b)),cap) = (%Equal.sym(Nat,U32.to_nat(b),base,radix) : N.lt(Nat.add(U32.to_nat(x),_),cap); room)
  +s : {U32.to_nat(U32.add(x,b)) == n : Nat} =
    (%radix : {U32.to_nat(U32.add(x,b)) == Nat.add(U32.to_nat(x),_) : Nat}
     L.u32_add_nat(x,b,Big.below_word(Nat.add(U32.to_nat(x),U32.to_nat(b)),cap,word,fit)))
  word_sub(U32.add(x,b),y,w,n,s,bound)

def sub_balance(+x: Nat,+base: Nat,+y: Nat,+w: Nat,yd: N.lt(y,base),wd: N.le(w,1n)) ->
    N.le(Nat.add(y,w),Nat.add(x,base)):
  +a = Nat.add(y,w)
  +end = Nat.add(x,base)
  +yb : N.le(Nat.add(y,1n),base) =
    (%Equal.sym(Nat,Nat.add(y,1n),1n+y,N.add_comm(y,1n)) : N.le(_,base); N.succ_le_of_lt(y,base,yd))
  N.le_trans(a,Nat.add(y,1n),end,N.add_le_add_left(w,1n,y,wd),
    N.le_trans(Nat.add(y,1n),base,end,yb,N.le_add_left(base,x)))

def carry_at(+q: Nat,+d: Nat,+t: Nat,+base: Nat,split: {Nat.add(Nat.mul(q,base),d) == t : Nat},room: N.lt(t,Nat.mul(2n,base))) ->
    N.lt(q,2n):
  +p = Nat.mul(q,base)
  +lo : N.le(p,t) = (%split : N.le(p,_); N.le_add_right(p,d))
  N.lt_of_mul_lt_mul_right(q,2n,base,N.lt_of_le_of_lt(p,t,Nat.mul(2n,base),lo,room))

def borrow_at(+q: U32,h: N.lt(U32.to_nat(q),2n)) ->
    N.le(U32.to_nat(U32.sub(1,q)),1n) & {Nat.add(U32.to_nat(U32.sub(1,q)),U32.to_nat(q)) == 1n : Nat}:
  +qn = U32.to_nat(q)
  +b = U32.to_nat(U32.sub(1,q))
  +lo = N.le_of_lt_succ(qn,1n,h)
  +eq = L.u32_sub_nat(1,q,lo)
  ((%Equal.sym(Nat,b,Nat.sub(1n,qn),eq) : N.le(_,1n); N.sub_le(1n,qn)),
   (%Equal.sym(Nat,b,Nat.sub(1n,qn),eq) : {Nat.add(_,qn) == 1n : Nat}; N.sub_add_cancel(1n,qn,lo)))

def cancel(c: Nat,+a: Nat,+b: Nat,h: {Nat.add(c,a) == Nat.add(c,b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n: h
    case 1n+p:
      cancel(p,a,b,N.succ_inj(Nat.add(p,a),Nat.add(p,b),h))

def rotate(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(c,a)) : Nat}:
  Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),Nat.add(Nat.add(b,c),a),Nat.add(b,Nat.add(c,a)),
    N.add_comm(a,Nat.add(b,c)),N.add_assoc(b,c,a))

def budget(+q: Nat,+b: Nat,+base: Nat,e: {Nat.add(b,q) == 1n : Nat}) ->
    {Nat.add(Nat.mul(b,base),Nat.mul(q,base)) == base : Nat}:
  %N.add_mul(b,q,base) : {_ == base : Nat}
  %Equal.sym(Nat,Nat.add(b,q),1n,e) : {Nat.mul(_,base) == base : Nat}
  N.one_mul(base)

def digit_balance(+x: Nat,+y: Nat,+w: Nat,+q: Nat,+r: Nat,+b: Nat,+base: Nat,
    total: {Nat.add(Nat.add(Nat.mul(q,base),r),Nat.add(y,w)) == Nat.add(x,base) : Nat},
    borrow: {Nat.add(b,q) == 1n : Nat}) ->
    {Nat.add(x,Nat.mul(b,base)) == Nat.add(Nat.add(y,w),r) : Nat}:
  +p = Nat.mul(q,base)
  +k = Nat.mul(b,base)
  +a = Nat.add(x,k)
  +d = Nat.add(y,w)
  +end = Nat.add(x,base)
  +left = Equal.trans(Nat,Nat.add(p,a),Nat.add(x,Nat.add(k,p)),end,rotate(p,x,k),
    Equal.cong(Nat,Nat,z => Nat.add(x,z),Nat.add(k,p),base,budget(q,b,base,borrow)))
  +rhs : {Nat.add(p,Nat.add(d,r)) == end : Nat} =
    (%Equal.sym(Nat,Nat.add(p,Nat.add(d,r)),Nat.add(d,Nat.add(r,p)),rotate(p,d,r)) : {_ == end : Nat}
     %Equal.sym(Nat,Nat.add(r,p),Nat.add(p,r),N.add_comm(r,p)) : {Nat.add(d,_) == end : Nat}
     %Equal.sym(Nat,Nat.add(d,Nat.add(p,r)),Nat.add(Nat.add(p,r),d),N.add_comm(d,Nat.add(p,r))) : {_ == end : Nat}
     total)
  cancel(p,a,Nat.add(d,r),Equal.trans(Nat,Nat.add(p,a),end,Nat.add(p,Nat.add(d,r)),left,Equal.sym(Nat,Nat.add(p,Nat.add(d,r)),end,rhs)))

def temp(+x: U32,+y: U32,+w: U32) -> U32:
  U32.sub(U32.sub(U32.add(x,65536),y),w)

def low(+t: U32) -> U32:
  U32.and(t,65535)

def next(+t: U32) -> U32:
  U32.sub(1,U32.shrn(t,16n))

type Borrow<-x: U32,-y: U32,-w: U32,-t: U32,-base: Nat> is Type:
  Borrow{digit: N.lt(U32.to_nat(low(t)),base),carry: N.le(U32.to_nat(next(t)),1n),
    balance: {Nat.add(U32.to_nat(x),Nat.mul(U32.to_nat(next(t)),base)) ==
      Nat.add(Nat.add(U32.to_nat(y),U32.to_nat(w)),U32.to_nat(low(t))) : Nat}}

def step_finish(+x: U32,+y: U32,+w: U32,+t: U32,+base: Nat,
    split: {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(low(t))) == U32.to_nat(t) : Nat},
    equation: {U32.to_nat(t) == Nat.sub(Nat.add(U32.to_nat(x),base),Nat.add(U32.to_nat(y),U32.to_nat(w))) : Nat},
    bounds: N.le(Nat.add(U32.to_nat(y),U32.to_nat(w)),Nat.add(U32.to_nat(x),base)),digit: N.lt(U32.to_nat(low(t)),base),
    borrow: N.le(U32.to_nat(next(t)),1n) & {Nat.add(U32.to_nat(next(t)),U32.to_nat(U32.shrn(t,16n))) == 1n : Nat}) ->
    Borrow<x,y,w,t,base>:
  (bd,bq) = borrow
  +n = Nat.add(U32.to_nat(x),base)
  +d = Nat.add(U32.to_nat(y),U32.to_nat(w))
  +q = U32.to_nat(U32.shrn(t,16n))
  +r = U32.to_nat(low(t))
  +b = U32.to_nat(next(t))
  +total : {Nat.add(Nat.add(Nat.mul(q,base),r),d) == n : Nat} =
    (%Equal.sym(Nat,Nat.add(Nat.mul(q,base),r),U32.to_nat(t),split) : {Nat.add(_,d) == n : Nat}
     %Equal.sym(Nat,U32.to_nat(t),Nat.sub(n,d),equation) : {Nat.add(_,d) == n : Nat}
     N.sub_add_cancel(n,d,bounds))
  Borrow{digit,bd,digit_balance(U32.to_nat(x),U32.to_nat(y),U32.to_nat(w),q,r,b,base,total,bq)}

def split_at(+t: U32,+base: Nat,radix: {L.pow2(16n) == base : Nat}) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(U32.and(t,65535))) == U32.to_nat(t) : Nat}:
  %radix : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),_),U32.to_nat(U32.and(t,65535))) == U32.to_nat(t) : Nat}
  Big.split16(t)

def low_at(+t: U32,+base: Nat,radix: {L.pow2(16n) == base : Nat}) -> N.lt(U32.to_nat(U32.and(t,65535)),base):
  %radix : N.lt(U32.to_nat(U32.and(t,65535)),_)
  Big.low_bound(t,16,16n,65535,{==},{==})

def step(+x: U32,+y: U32,+w: U32,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    concrete: {U32.to_nat(65536) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    cap_fit: N.le(Nat.add(base,base),cap),xd: N.lt(U32.to_nat(x),base),yd: N.lt(U32.to_nat(y),base),wd: N.le(U32.to_nat(w),1n)) ->
    Borrow<x,y,w,temp(x,y,w),base>:
  +t = temp(x,y,w)
  +q = U32.to_nat(U32.shrn(t,16n))
  +r = U32.to_nat(low(t))
  +sum = Nat.add(U32.to_nat(x),base)
  +sub = Nat.add(U32.to_nat(y),U32.to_nat(w))
  +p = Nat.add(base,base)
  +bounded = sub_balance(U32.to_nat(x),base,U32.to_nat(y),U32.to_nat(w),yd,wd)
  +sum_fit = N.add_lt_add_right(U32.to_nat(x),base,base,xd)
  +eq = sub_word(x,y,w,65536,base,cap,word,concrete,N.lt_of_lt_of_le(sum,p,cap,sum_fit,cap_fit),bounded)
  +split = split_at(t,base,radix)
  +room : N.lt(U32.to_nat(t),Nat.mul(2n,base)) =
    (%Equal.sym(Nat,U32.to_nat(t),Nat.sub(sum,sub),eq) : N.lt(_,Nat.mul(2n,base))
     %Equal.sym(Nat,Nat.mul(2n,base),Nat.add(Nat.mul(1n,base),base),N.succ_mul(1n,base)) : N.lt(Nat.sub(sum,sub),_)
     %Equal.sym(Nat,Nat.mul(1n,base),base,N.one_mul(base)) : N.lt(Nat.sub(sum,sub),Nat.add(_,base))
     N.lt_of_le_of_lt(Nat.sub(sum,sub),sum,p,N.sub_le(sum,sub),sum_fit))
  digit = low_at(t,base,radix)
  step_finish(x,y,w,t,base,split,eq,bounded,digit,borrow_at(U32.shrn(t,16n),carry_at(q,r,U32.to_nat(t),base,split,room)))

def join_digits(+a: Nat,+x: Nat,+b: Nat,+y: Nat) ->
    {Nat.add(Nat.add(a,x),Nat.add(b,y)) == Nat.add(Nat.add(a,b),Nat.add(x,y)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,x),Nat.add(b,y)),Nat.add(a,Nat.add(x,Nat.add(b,y))),N.add_assoc(a,x,Nat.add(b,y))) :
    {_ == Nat.add(Nat.add(a,b),Nat.add(x,y)) : Nat}
  %Equal.sym(Nat,Nat.add(x,Nat.add(b,y)),Nat.add(b,Nat.add(x,y)),
    Equal.trans(Nat,Nat.add(x,Nat.add(b,y)),Nat.add(Nat.add(x,b),y),Nat.add(b,Nat.add(x,y)),
      Equal.sym(Nat,Nat.add(Nat.add(x,b),y),Nat.add(x,Nat.add(b,y)),N.add_assoc(x,b,y)),
      Equal.trans(Nat,Nat.add(Nat.add(x,b),y),Nat.add(Nat.add(b,x),y),Nat.add(b,Nat.add(x,y)),
        Equal.cong(Nat,Nat,v => Nat.add(v,y),Nat.add(x,b),Nat.add(b,x),N.add_comm(x,b)),N.add_assoc(b,x,y)))) :
    {Nat.add(a,_) == Nat.add(Nat.add(a,b),Nat.add(x,y)) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(x,y)),Nat.add(a,Nat.add(b,Nat.add(x,y))),N.add_assoc(a,b,Nat.add(x,y)))

def low_prefix(+b: Nat,+y: Nat,+w: Nat,+x: Nat,+base: Nat,+z: Nat,+r: Nat,
    balance: {Nat.add(x,Nat.mul(z,base)) == Nat.add(Nat.add(y,w),r) : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(b,z),base),x) == Nat.add(Nat.add(Nat.add(Nat.mul(b,base),y),w),r) : Nat}:
  +hi = Nat.mul(b,base)
  +lo = Nat.mul(z,base)
  +ending = Nat.add(Nat.add(Nat.add(hi,y),w),r)
  %Equal.sym(Nat,Nat.mul(Nat.add(b,z),base),Nat.add(hi,lo),N.add_mul(b,z,base)) : {Nat.add(_,x) == ending : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(hi,lo),x),Nat.add(hi,Nat.add(lo,x)),N.add_assoc(hi,lo,x)) : {_ == ending : Nat}
  %Equal.sym(Nat,Nat.add(lo,x),Nat.add(x,lo),N.add_comm(lo,x)) : {Nat.add(hi,_) == ending : Nat}
  %Equal.sym(Nat,Nat.add(x,lo),Nat.add(Nat.add(y,w),r),balance) : {Nat.add(hi,_) == ending : Nat}
  %N.add_assoc(hi,Nat.add(y,w),r) : {_ == ending : Nat}
  %N.add_assoc(hi,y,w) : {Nat.add(_,r) == ending : Nat}
  {==}

def cancel_right(+a: Nat,+b: Nat,+c: Nat,h: N.lt(Nat.add(a,c),Nat.add(b,c))) -> N.lt(a,b):
  N.lt_of_add_lt_add_right(a,b,c,h)

def borrow_fits(+a: Nat,+b: Nat,+x: Nat,+y: Nat,+w: Nat,+r: Nat,+z: Nat,+base: Nat,
    low: N.lt(r,base),order: N.le(Nat.add(Nat.add(Nat.mul(b,base),y),w),Nat.add(Nat.mul(a,base),x)),
    balance: {Nat.add(x,Nat.mul(z,base)) == Nat.add(Nat.add(y,w),r) : Nat}) ->
    N.le(Nat.add(b,z),a):
  +j = Nat.add(b,z)
  +p = Nat.mul(j,base)
  +hi = Nat.mul(a,base)
  +src = Nat.add(hi,x)
  +spent = Nat.add(Nat.add(Nat.mul(b,base),y),w)
  +next = Nat.add(hi,base)
  +lt : N.lt(Nat.add(p,x),Nat.add(next,x)) =
    (%Equal.sym(Nat,Nat.add(p,x),Nat.add(spent,r),low_prefix(b,y,w,x,base,z,r,balance)) : N.lt(_,Nat.add(next,x))
     %Equal.sym(Nat,Nat.add(next,x),Nat.add(src,base),Equal.trans(Nat,Nat.add(next,x),Nat.add(hi,Nat.add(base,x)),Nat.add(src,base),
       N.add_assoc(hi,base,x),Equal.trans(Nat,Nat.add(hi,Nat.add(base,x)),Nat.add(hi,Nat.add(x,base)),Nat.add(src,base),
         Equal.cong(Nat,Nat,v => Nat.add(hi,v),Nat.add(base,x),Nat.add(x,base),N.add_comm(base,x)),
         Equal.sym(Nat,Nat.add(src,base),Nat.add(hi,Nat.add(x,base)),N.add_assoc(hi,x,base))))) : N.lt(Nat.add(spent,r),_)
     N.lt_of_le_of_lt(Nat.add(spent,r),Nat.add(src,r),Nat.add(src,base),
       N.add_le_add_right(spent,src,r,order),N.add_lt_add_left(r,base,src,low)))
  +fit : N.lt(p,Nat.mul(1n+a,base)) =
    (%Equal.sym(Nat,Nat.mul(1n+a,base),next,N.succ_mul(a,base)) : N.lt(p,_); cancel_right(p,next,x,lt))
  N.le_of_lt_succ(j,a,N.lt_of_mul_lt_mul_right(j,1n+a,base,fit))

def subtract_join(+a: Nat,+b: Nat,+rest: Nat,+x: Nat,+y: Nat,+w: Nat,+r: Nat,+z: Nat,+base: Nat,
    low: {Nat.add(x,Nat.mul(z,base)) == Nat.add(Nat.add(y,w),r) : Nat},high: {Nat.add(rest,Nat.add(b,z)) == a : Nat}) ->
    {Nat.add(Nat.add(Nat.mul(rest,base),r),Nat.add(Nat.add(Nat.mul(b,base),y),w)) == Nat.add(Nat.mul(a,base),x) : Nat}:
  +p = Nat.mul(rest,base)
  +q = Nat.mul(b,base)
  +j = Nat.mul(z,base)
  +yw = Nat.add(y,w)
  +target = Nat.add(Nat.mul(a,base),x)
  %Equal.sym(Nat,Nat.add(Nat.add(q,y),w),Nat.add(q,yw),N.add_assoc(q,y,w)) : {Nat.add(Nat.add(p,r),_) == target : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,r),Nat.add(q,yw)),Nat.add(Nat.add(p,q),Nat.add(r,yw)),join_digits(p,r,q,yw)) : {_ == target : Nat}
  %Equal.sym(Nat,Nat.add(r,yw),Nat.add(yw,r),N.add_comm(r,yw)) : {Nat.add(Nat.add(p,q),_) == target : Nat}
  %low : {Nat.add(Nat.add(p,q),_) == target : Nat}
  %Equal.sym(Nat,Nat.add(x,j),Nat.add(j,x),N.add_comm(x,j)) : {Nat.add(Nat.add(p,q),_) == target : Nat}
  %N.add_assoc(Nat.add(p,q),j,x) : {_ == target : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,q),j),Nat.add(p,Nat.add(q,j)),N.add_assoc(p,q,j)) : {Nat.add(_,x) == target : Nat}
  %N.add_mul(b,z,base) : {Nat.add(Nat.add(p,_),x) == target : Nat}
  %N.add_mul(rest,Nat.add(b,z),base) : {Nat.add(_,x) == target : Nat}
  %Equal.sym(Nat,Nat.add(rest,Nat.add(b,z)),a,high) : {Nat.add(Nat.mul(_,base),x) == target : Nat}
  {==}
