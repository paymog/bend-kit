import Base
import ./decimal-div10-proof.bend as D
import ./decimal-join-proof.bend as J
import ./decimal-limb-proof.bend as H
import ./decimal-step-proof.bend as S
import ../bits/field-proof.bend as F
import ../bignum/mul-word-proof.bend as Mul
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def inc(+x: Nat,+d: Nat) -> Nat:
  Nat.add(Nat.mul(x,10n),d)

def mad(+x: U32,+d: U32) -> U32:
  U32.add(U32.mul(x,10),d)

def exact_mad_at(+x: U32,+d: U32,+p: Nat,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},
    +product: {U32.to_nat(U32.mul(x,10)) == p : Nat},room: N.lt(Nat.add(p,U32.to_nat(d)),cap)) ->
    {U32.to_nat(mad(x,d)) == Nat.add(p,U32.to_nat(d)) : Nat}:
  %product : {U32.to_nat(mad(x,d)) == Nat.add(_,U32.to_nat(d)) : Nat}
  L.u32_add_nat(U32.mul(x,10),d,(%Equal.sym(Nat,L.pow2(32n),cap,width) : N.lt(Nat.add(U32.to_nat(U32.mul(x,10)),U32.to_nat(d)),_);
    %Equal.sym(Nat,U32.to_nat(U32.mul(x,10)),p,product) : N.lt(Nat.add(_,U32.to_nat(d)),cap); room))

def exact_mad(+x: U32,+d: U32,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},+room: N.lt(inc(U32.to_nat(x),U32.to_nat(d)),cap)) ->
    {U32.to_nat(mad(x,d)) == inc(U32.to_nat(x),U32.to_nat(d)) : Nat}:
  +p = Nat.mul(U32.to_nat(x),U32.to_nat(10))
  +q = Nat.add(p,U32.to_nat(d))
  pb : N.lt(p,cap) = N.lt_of_le_of_lt(p,q,cap,N.le_add_right(p,U32.to_nat(d)),room)
  exact_mad_at(x,d,p,cap,width,Mul.product.exact(x,10,cap,Equal.sym(Nat,L.pow2(32n),cap,width),pb),room)

def shift_masked_at(+x: U32,+k: U32,+b: Nat,+cap: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},
    +width: {L.pow2(32n) == cap : Nat},square: {Nat.mul(b,b) == cap : Nat},bits: N.le(U32.to_nat(k),32n),
    +small: N.lt(Nat.mul(H.lower(x,k),b),cap)) ->
    {U32.shln(x,U32.to_nat(k)) == U32.shln(D.lower(x,k),U32.to_nat(k)) : U32}:
  +s = U32.shln(x,U32.to_nat(k))
  +l = U32.shln(D.lower(x,k),U32.to_nat(k))
  +p = Nat.mul(U32.to_nat(x),b)
  +h = H.upper(x,k)
  +r = Nat.mul(H.lower(x,k),b)
  +e : {Nat.add(Nat.mul(h,cap),r) == p : Nat} = (
    %square : {Nat.add(Nat.mul(h,_),r) == p : Nat}
    %N.mul_assoc(h,b,b) : {Nat.add(_,r) == p : Nat}
    %N.add_mul(Nat.mul(h,b),H.lower(x,k),b) : {_ == p : Nat}
    Equal.cong(Nat,Nat,w => Nat.mul(w,b),Nat.add(Nat.mul(h,b),H.lower(x,k)),U32.to_nat(x),H.split(x,k,b,bits,base)))
  +en : {U32.to_nat(s) == Nat.mod(p,cap) : Nat} = (
    %width : {U32.to_nat(s) == Nat.mod(p,_) : Nat}
    %base : {U32.to_nat(s) == Nat.mod(Nat.mul(U32.to_nat(x),_),L.pow2(32n)) : Nat}
    F.shln_mod(U32.to_nat(k),x))
  er : {r == Nat.mod(p,cap) : Nat} = L.mod_unique(h,r,p,cap,small,e)
  el : {U32.to_nat(l) == r : Nat} = J.shift_exact(D.lower(x,k),k,b,cap,base,width,small)
  el_mod : {U32.to_nat(l) == Nat.mod(p,cap) : Nat} = Equal.trans(Nat,U32.to_nat(l),r,Nat.mod(p,cap),el,er)
  L.u32_to_nat_inj(s,l,Equal.trans(Nat,U32.to_nat(s),Nat.mod(p,cap),U32.to_nat(l),en,
    Equal.sym(Nat,U32.to_nat(l),Nat.mod(p,cap),el_mod)))

def shift_masked(+x: U32,+k: U32,+b: Nat,+cap: Nat,env: D.Radix<k,b,cap>) ->
    {U32.shln(x,U32.to_nat(k)) == U32.shln(D.lower(x,k),U32.to_nat(k)) : U32}:
  D.Radix{+base,width,+square,+bits,+pos,large} = env
  +v = H.lower(x,k)
  +lt : N.lt(Nat.mul(v,b),cap) = (%square : N.lt(Nat.mul(v,b),_); D.mul_lt_pos_right(v,b,b,H.lower_lt(x,k,b,bits,base,pos),pos))
  shift_masked_at(x,k,b,cap,base,width,square,bits,lt)

def regroup(+base: Nat,+x: Nat,+y: Nat,+d: Nat,+carry: Nat,+low: Nat,
    e: {inc(y,d) == D.pair(base,carry,low) : Nat}) ->
    {inc(D.pair(base,x,y),d) == D.pair(base,inc(x,carry),low) : Nat}:
  +t = Nat.mul(x,10n)
  +z = Nat.mul(t,base)
  +c = Nat.mul(carry,base)
  %Equal.sym(Nat,Nat.mul(Nat.add(t,carry),base),Nat.add(z,c),N.add_mul(t,carry,base)) : {inc(D.pair(base,x,y),d) == Nat.add(_,low) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(z,c),low),Nat.add(z,Nat.add(c,low)),N.add_assoc(z,c,low)) : {inc(D.pair(base,x,y),d) == _ : Nat}
  %e : {inc(D.pair(base,x,y),d) == Nat.add(z,_) : Nat}
  %N.add_assoc(z,Nat.mul(y,10n),d) : {inc(D.pair(base,x,y),d) == _ : Nat}
  %Equal.sym(Nat,z,Nat.mul(x,Nat.mul(10n,base)),N.mul_assoc(x,10n,base)) :
    {inc(D.pair(base,x,y),d) == Nat.add(Nat.add(_,Nat.mul(y,10n)),d) : Nat}
  %N.mul_comm(base,10n) : {inc(D.pair(base,x,y),d) == Nat.add(Nat.add(Nat.mul(x,_),Nat.mul(y,10n)),d) : Nat}
  %N.mul_assoc(x,base,10n) : {inc(D.pair(base,x,y),d) == Nat.add(Nat.add(_,Nat.mul(y,10n)),d) : Nat}
  %N.add_mul(Nat.mul(x,base),y,10n) : {inc(D.pair(base,x,y),d) == Nat.add(_,d) : Nat}
  {==}

def limb_room(+x: Nat,+d: Nat,+b: Nat,hx: N.lt(x,b),hd: N.lt(d,10n)) -> N.lt(inc(x,d),Nat.mul(b,10n)):
  +t = Nat.mul(x,10n)
  N.lt_of_lt_of_le(inc(x,d),Nat.add(t,10n),Nat.mul(b,10n),N.add_lt_add_left(d,10n,t,hd),
    (%N.succ_mul(x,10n) : N.le(_,Nat.mul(b,10n)); N.mul_le_mul_right(1n+x,b,10n,N.succ_le_of_lt(x,b,hx))))

def cap_room(+x: Nat,+d: Nat,+b: Nat,+cap: Nat,square: {Nat.mul(b,b) == cap : Nat},large: N.le(10n,b),
    room: N.lt(inc(x,d),Nat.mul(b,10n))) -> N.lt(inc(x,d),cap):
  %square : N.lt(inc(x,d),_)
  N.lt_of_lt_of_le(inc(x,d),Nat.mul(b,10n),Nat.mul(b,b),room,N.mul_le_mul_left(10n,b,b,large))

# Multiplying a limb by ten and adding one decimal digit leaves a carry < 10.
type SmallStep<-x: U32,-d: U32,-k: U32,-b: Nat> is Data:
  SmallStep{relation: {inc(U32.to_nat(x),U32.to_nat(d)) == D.pair(b,H.upper(mad(x,d),k),H.lower(mad(x,d),k)) : Nat},
    carry: N.lt(H.upper(mad(x,d),k),10n)}

def small_step(+x: U32,+d: U32,+k: U32,+b: Nat,+cap: Nat,env: D.Radix<k,b,cap>,hx: N.lt(U32.to_nat(x),b),hd: N.lt(U32.to_nat(d),10n)) -> SmallStep<x,d,k,b>:
  D.Radix{+base,width,square,bits,pos,large} = env
  +n = inc(U32.to_nat(x),U32.to_nat(d))
  +w = mad(x,d)
  +u = U32.to_nat(w)
  +upper = H.upper(w,k)
  +lim = limb_room(U32.to_nat(x),U32.to_nat(d),b,hx,hd)
  +en = exact_mad(x,d,cap,width,cap_room(U32.to_nat(x),U32.to_nat(d),b,cap,square,large,lim))
  +same : {n == D.pair(b,upper,H.lower(w,k)) : Nat} = Equal.sym(Nat,D.pair(b,upper,H.lower(w,k)),n,
    Equal.trans(Nat,D.pair(b,upper,H.lower(w,k)),u,n,H.split(w,k,b,bits,base),en))
  +room : N.lt(u,Nat.mul(10n,b)) = (%N.mul_comm(b,10n) : N.lt(u,_); %Equal.sym(Nat,u,n,en) : N.lt(_,Nat.mul(b,10n)); lim)
  +q = Nat.div(u,b)
  SmallStep{same,(%Equal.sym(Nat,upper,q,H.upper_div(w,k,b,base)) : N.lt(_,10n);
    N.lt_of_mul_lt_mul_right(q,10n,b,N.lt_of_le_of_lt(Nat.mul(q,b),u,Nat.mul(10n,b),N.div_mul_le_self(u,b),room)))}

def P0(+lo: U32,+digit: U32,+k: U32) -> U32:
  mad(D.lower(lo,k),digit)

def P1(+lo: U32,+digit: U32,+k: U32) -> U32:
  mad(D.upper(lo,k),D.upper(P0(lo,digit,k),k))

def next_hi(+hi: U32,+lo: U32,+digit: U32,+k: U32) -> U32:
  mad(hi,D.upper(P1(lo,digit,k),k))

def next_lo(+lo: U32,+digit: U32,+k: U32) -> U32:
  J.join(P1(lo,digit,k),D.lower(P0(lo,digit,k),k),k)

def masked_join(+p: U32,+q: U32,+k: U32,+b: Nat,+cap: Nat,+env: D.Radix<k,b,cap>,+width: {L.pow2(32n) == cap : Nat},
    +base: {L.pow2(U32.to_nat(k)) == b : Nat},square: {Nat.mul(b,b) == cap : Nat},+bits: N.le(U32.to_nat(k),32n),+pos: N.lt(0n,b)) ->
    {D.pair(b,H.lower(p,k),H.lower(q,k)) == U32.to_nat(J.join(p,D.lower(q,k),k)) : Nat}:
  +h = D.lower(p,k)
  +l = D.lower(q,k)
  +hn = U32.to_nat(h)
  +sh = U32.shln(h,U32.to_nat(k))
  +raw = U32.shln(p,U32.to_nat(k))
  +hb = H.lower_lt(p,k,b,bits,base,pos)
  +lb = H.lower_lt(q,k,b,bits,base,pos)
  span : N.lt(Nat.mul(hn,b),cap) = (%square : N.lt(Nat.mul(hn,b),_); D.mul_lt_pos_right(hn,b,b,hb,pos))
  %Equal.sym(U32,raw,sh,shift_masked(p,k,b,cap,env)) : {D.pair(b,H.lower(p,k),H.lower(q,k)) == U32.to_nat(U32.or(_,l)) : Nat}
  J.join_nat(h,l,k,b,base,bits,pos,lb,J.shift_exact(h,k,b,cap,base,width,span))

def lo_result(+lo: U32,+digit: U32,+k: U32,+b: Nat,+cap: Nat,+env: D.Radix<k,b,cap>,
    limbs: {D.pair(b,H.upper(lo,k),H.lower(lo,k)) == U32.to_nat(lo) : Nat},
    first: SmallStep<D.lower(lo,k),digit,k,b>,second: SmallStep<D.upper(lo,k),D.upper(P0(lo,digit,k),k),k,b>,
    packed: {D.pair(b,H.lower(P1(lo,digit,k),k),H.lower(P0(lo,digit,k),k)) == U32.to_nat(next_lo(lo,digit,k)) : Nat}) ->
    {inc(U32.to_nat(lo),U32.to_nat(digit)) == D.pair(cap,H.upper(P1(lo,digit,k),k),U32.to_nat(next_lo(lo,digit,k))) : Nat}:
  SmallStep{p,hp} = first
  SmallStep{q,hq} = second
  +x = H.upper(lo,k)
  +y = H.lower(lo,k)
  +d = U32.to_nat(digit)
  +u = H.upper(P0(lo,digit,k),k)
  +v = H.lower(P0(lo,digit,k),k)
  +h = H.upper(P1(lo,digit,k),k)
  +l = H.lower(P1(lo,digit,k),k)
  %limbs : {inc(_,d) == D.pair(cap,h,U32.to_nat(next_lo(lo,digit,k))) : Nat}
  %packed : {inc(D.pair(b,x,y),d) == D.pair(cap,h,_) : Nat}
  %D.group(b,cap,h,l,v,D.split_square(k,b,cap,env)) : {inc(D.pair(b,x,y),d) == _ : Nat}
  %q : {inc(D.pair(b,x,y),d) == D.pair(b,_,v) : Nat}
  regroup(b,x,y,d,u,v,p)

def limb_split(+lo: U32,+k: U32,+b: Nat,+cap: Nat,env: D.Radix<k,b,cap>) -> {D.pair(b,H.upper(lo,k),H.lower(lo,k)) == U32.to_nat(lo) : Nat}:
  D.Radix{base,width,square,bits,pos,large} = env
  H.split(lo,k,b,bits,base)

def packed_lo(+lo: U32,+digit: U32,+k: U32,+b: Nat,+cap: Nat,+env: D.Radix<k,b,cap>) ->
    {D.pair(b,H.lower(P1(lo,digit,k),k),H.lower(P0(lo,digit,k),k)) == U32.to_nat(next_lo(lo,digit,k)) : Nat}:
  D.Radix{base,width,square,bits,pos,large} = env
  masked_join(P1(lo,digit,k),P0(lo,digit,k),k,b,cap,env,width,base,square,bits,pos)

def carry_bound(+x: U32,+d: U32,+k: U32,+b: Nat,h: SmallStep<x,d,k,b>) -> N.lt(H.upper(mad(x,d),k),10n):
  SmallStep{relation,carry} = h
  carry

def lower_half(+lo: U32,+digit: U32,+k: U32,+b: Nat,+cap: Nat,+env: D.Radix<k,b,cap>,valid: N.lt(U32.to_nat(digit),10n)) ->
    {inc(U32.to_nat(lo),U32.to_nat(digit)) == D.pair(cap,H.upper(P1(lo,digit,k),k),U32.to_nat(next_lo(lo,digit,k))) : Nat}:
  +p = D.lower(lo,k)
  +q = D.upper(lo,k)
  +carry = D.upper(P0(lo,digit,k),k)
  +first : SmallStep<p,digit,k,b> = small_step(p,digit,k,b,cap,env,D.next_lower(lo,k,b,cap,env),valid)
  second : SmallStep<q,carry,k,b> = small_step(q,carry,k,b,cap,env,D.next_upper(lo,k,b,cap,env),carry_bound(p,digit,k,b,first))
  lo_result(lo,digit,k,b,cap,env,limb_split(lo,k,b,cap,env),first,second,packed_lo(lo,digit,k,b,cap,env))

def high_room(+x: Nat,+lo: Nat,+cap: Nat,room: N.lt(D.pair(cap,x,lo),Nat.mul(cap,cap))) -> N.lt(x,cap):
  +p = Nat.mul(x,cap)
  N.lt_of_mul_lt_mul_right(x,cap,cap,N.lt_of_le_of_lt(p,D.pair(cap,x,lo),Nat.mul(cap,cap),N.le_add_right(p,lo),room))

def full(+hi: U32,+lo: U32,+digit: U32,+k: U32,+cap: Nat,width: {L.pow2(32n) == cap : Nat},
    room: N.lt(inc(D.number(cap,hi,lo),U32.to_nat(digit)),Nat.mul(cap,cap)),
    lower: {inc(U32.to_nat(lo),U32.to_nat(digit)) == D.pair(cap,H.upper(P1(lo,digit,k),k),U32.to_nat(next_lo(lo,digit,k))) : Nat}) ->
    {inc(D.number(cap,hi,lo),U32.to_nat(digit)) == D.number(cap,next_hi(hi,lo,digit,k),next_lo(lo,digit,k)) : Nat}:
  +carry = D.upper(P1(lo,digit,k),k)
  +nl = U32.to_nat(next_lo(lo,digit,k))
  +hi_nat = inc(U32.to_nat(hi),U32.to_nat(carry))
  +eq = regroup(cap,U32.to_nat(hi),U32.to_nat(lo),U32.to_nat(digit),U32.to_nat(carry),nl,lower)
  +fit : N.lt(hi_nat,cap) = high_room(hi_nat,nl,cap,(%eq : N.lt(_,Nat.mul(cap,cap)); room))
  +nw = U32.to_nat(next_hi(hi,lo,digit,k))
  digit_hi : {nw == hi_nat : Nat} = exact_mad(hi,carry,cap,width,fit)
  Equal.trans(Nat,inc(D.number(cap,hi,lo),U32.to_nat(digit)),D.pair(cap,hi_nat,nl),D.pair(cap,nw,nl),eq,
    Equal.cong(Nat,Nat,x => D.pair(cap,x,nl),hi_nat,nw,Equal.sym(Nat,nw,hi_nat,digit_hi)))

def exact_at(+hi: U32,+lo: U32,+digit: U32,+k: U32,+b: Nat,+cap: Nat,+env: D.Radix<k,b,cap>,
    valid: N.lt(U32.to_nat(digit),10n),room: N.lt(inc(D.number(cap,hi,lo),U32.to_nat(digit)),Nat.mul(cap,cap))) ->
    {inc(D.number(cap,hi,lo),U32.to_nat(digit)) == D.number(cap,next_hi(hi,lo,digit,k),next_lo(lo,digit,k)) : Nat}:
  D.Radix{base,width,square,bits,pos,large} = env
  full(hi,lo,digit,k,cap,width,room,lower_half(lo,digit,k,b,cap,env,valid))
