import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-signed-proof.bend as Estimate
import ./decimal-fix-normal-proof.bend as Normal
import ./decimal-fix-proof.bend as Fix
import ./decimal-log-bound-proof.bend as Log
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-print-scale-proof.bend as Scale
import ./decimal-retained-proof.bend as Order
import ./decimal-signed-power-proof.bend as Cross
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def increase(+n: Nat) -> N.lt(n,Nat.add(n,1n)):
  %N.add_zero(n) : N.lt(_,Nat.add(n,1n))
  N.add_lt_add_left(0n,1n,n,{==})

def gap(+m: Nat,+p: Nat,+h: Nat,+scale: Nat,+pos: N.lt(0n,scale),
    doubled: {Nat.mul(p,2n) == h : Nat},lo: N.le(p,m),hi: N.lt(m,h)) ->
    N.lt(Nat.mul(h,scale),Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale)) &
    N.lt(Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale),Nat.mul(Nat.mul(h,2n),scale)):
  +r = Nat.mul(m,2n)
  +s = Nat.mul(h,2n)
  +z = Nat.add(r,1n)
  +le : N.le(h,r) = (%doubled : N.le(_,r); N.mul_le_mul_right(p,m,2n,lo))
  +top : N.le(Nat.add(1n,m),h) = N.succ_le_of_lt(m,h,hi)
  +mid = Nat.mul(Nat.add(1n,m),2n)
  +step : {mid == Nat.add(z,1n) : Nat} = Equal.trans(Nat,mid,Nat.add(r,2n),Nat.add(z,1n),N.succ_mul(m,2n),
    Equal.sym(Nat,Nat.add(z,1n),Nat.add(r,2n),N.add_assoc(r,1n,1n)))
  +lt = N.lt_of_lt_of_le(z,Nat.add(z,1n),s,increase(z),
    (%step : N.le(_,s); N.mul_le_mul_right(Nat.add(1n,m),h,2n,top)))
  +bottom = N.lt_of_le_of_lt(h,r,z,le,increase(r))
  (Order.scale_strict(h,z,scale,pos,bottom),Order.scale_strict(z,s,scale,pos,lt))

def cross_band(+ep: Nat,+en: Nat,+dp: Nat,+dn: Nat,+t: Nat,+n: Nat,+d: Nat,+f: Nat,
    +rank_n: {Nat.mul(Cross.term(ep,dn),t) == n : Nat},+rank_d: {Nat.mul(Cross.term(en,dp),t) == d : Nat},
    up: N.le(Cross.term(ep,dn),Cross.term(en,Nat.add(dp,f))),down: N.le(Cross.term(en,dp),Cross.term(ep,Nat.add(dn,f)))) ->
    N.le(n,Nat.mul(d,Fix.power(f))) & N.le(d,Nat.mul(n,Fix.power(f))):
  +mag = Fix.power(f)
  +u = Cross.term(ep,dn)
  +v = Cross.term(en,dp)
  +a = Cross.term(en,Nat.add(dp,f))
  +b = Cross.term(ep,Nat.add(dn,f))
  +ae = Equal.trans(Nat,a,Nat.mul(L.pow2(en),Nat.mul(Nat.pow(10n,dp),mag)),Nat.mul(v,mag),
    Equal.cong(Nat,Nat,k => Nat.mul(L.pow2(en),k),Nat.pow(10n,Nat.add(dp,f)),Nat.mul(Nat.pow(10n,dp),mag),Log.add_pow(dp,f,10n)),
    Equal.sym(Nat,Nat.mul(v,mag),Nat.mul(L.pow2(en),Nat.mul(Nat.pow(10n,dp),mag)),N.mul_assoc(L.pow2(en),Nat.pow(10n,dp),mag)))
  +be = Equal.trans(Nat,b,Nat.mul(L.pow2(ep),Nat.mul(Nat.pow(10n,dn),mag)),Nat.mul(u,mag),
    Equal.cong(Nat,Nat,k => Nat.mul(L.pow2(ep),k),Nat.pow(10n,Nat.add(dn,f)),Nat.mul(Nat.pow(10n,dn),mag),Log.add_pow(dn,f,10n)),
    Equal.sym(Nat,Nat.mul(u,mag),Nat.mul(L.pow2(ep),Nat.mul(Nat.pow(10n,dn),mag)),N.mul_assoc(L.pow2(ep),Nat.pow(10n,dn),mag)))
  ((%rank_n : N.le(_,Nat.mul(d,mag)); %rank_d : N.le(Nat.mul(u,t),Nat.mul(_,mag));
    %Big.product_order(v,mag,t) : N.le(Nat.mul(u,t),_);
    %ae : N.le(Nat.mul(u,t),Nat.mul(_,t)); N.mul_le_mul_right(u,a,t,up)),
   (%rank_d : N.le(_,Nat.mul(n,mag)); %rank_n : N.le(Nat.mul(v,t),Nat.mul(_,mag));
    %Big.product_order(u,mag,t) : N.le(Nat.mul(v,t),_);
    %be : N.le(Nat.mul(v,t),Nat.mul(_,t)); N.mul_le_mul_right(v,b,t,down)))

def coarse(+n: Nat,+d: Nat,+r: Nat,+s: Nat,+four: Nat,+five: Nat,
    +twice: {Nat.mul(d,2n) == s : Nat},wide: N.le(Nat.mul(four,2n),five),
    lower: N.lt(n,r),upper: N.lt(r,Nat.mul(n,2n)),bounds: N.le(n,Nat.mul(d,four)) & N.le(d,Nat.mul(n,four)),positive: N.lt(0n,five)) ->
    N.lt(r,Nat.mul(s,four)) & N.lt(s,Nat.mul(r,five)):
  (up,down) = bounds
  +d2 = Nat.mul(d,2n)
  +u = Nat.mul(Nat.mul(d,four),2n)
  +v = Nat.mul(Nat.mul(n,four),2n)
  +hi = N.lt_of_lt_of_le(r,Nat.mul(n,2n),u,upper,N.mul_le_mul_right(n,Nat.mul(d,four),2n,up))
  +lo = N.le_trans(d2,v,Nat.mul(n,five),N.mul_le_mul_right(d,Nat.mul(n,four),2n,down),
    (%Equal.sym(Nat,v,Nat.mul(n,Nat.mul(four,2n)),N.mul_assoc(n,four,2n)) : N.le(_,Nat.mul(n,five)); N.mul_le_mul_left(Nat.mul(four,2n),five,n,wide)))
  ((%twice : N.lt(r,Nat.mul(_,four)); %Big.product_order(d,four,2n) : N.lt(r,_); hi),
   (%twice : N.lt(_,Nat.mul(r,five)); N.lt_of_le_of_lt(d2,Nat.mul(n,five),Nat.mul(r,five),lo,Order.scale_strict(n,r,five,positive,lower))))

def factors(+a: Nat,+b: Nat,+u: Nat,+v: Nat) ->
    {Nat.mul(L.pow2(b),Nat.mul(Cross.term(a,u),L.pow2(v))) ==
     Nat.mul(Cross.term(Nat.add(a,b),u),L.pow2(v)) : Nat}:
  +w = L.pow2(a)
  +x = L.pow2(b)
  +y = Nat.pow(10n,u)
  +t = L.pow2(v)
  +p = Nat.mul(w,y)
  +l = Nat.mul(x,Nat.mul(p,t))
  +h = Nat.mul(Nat.mul(x,p),t)
  +h1 = Nat.mul(Nat.mul(Nat.mul(x,w),y),t)
  +h2 = Nat.mul(Nat.mul(Nat.mul(w,x),y),t)
  Equal.trans(Nat,l,h,Nat.mul(Cross.term(Nat.add(a,b),u),t),Equal.sym(Nat,h,l,N.mul_assoc(x,p,t)),
    Equal.trans(Nat,h,h1,Nat.mul(Cross.term(Nat.add(a,b),u),t),Equal.cong(Nat,Nat,k => Nat.mul(k,t),Nat.mul(x,p),Nat.mul(Nat.mul(x,w),y),Equal.sym(Nat,Nat.mul(Nat.mul(x,w),y),Nat.mul(x,p),N.mul_assoc(x,w,y))),
      Equal.trans(Nat,h1,h2,Nat.mul(Cross.term(Nat.add(a,b),u),t),Equal.cong(Nat,Nat,k => Nat.mul(Nat.mul(k,y),t),Nat.mul(x,w),Nat.mul(w,x),N.mul_comm(x,w)),
        Equal.cong(Nat,Nat,k => Nat.mul(Nat.mul(k,y),t),Nat.mul(w,x),L.pow2(Nat.add(a,b)),
          Equal.sym(Nat,L.pow2(Nat.add(a,b)),Nat.mul(w,x),Field.pow2_add(a,b))))))

def doubles(+n: Nat) -> {Nat.mul(L.pow2(n),2n) == L.pow2(1n+n) : Nat}:
  +u = L.pow2(n)
  Equal.trans(Nat,Nat.mul(u,2n),Nat.add(u,u),L.pow2(1n+n),
    Equal.trans(Nat,Nat.mul(u,2n),Nat.add(Nat.mul(u,1n),u),Nat.add(u,u),N.mul_succ(u,1n),
      Equal.cong(Nat,Nat,k => Nat.add(k,u),Nat.mul(u,1n),u,N.mul_one(u))),
    Equal.sym(Nat,L.pow2(1n+n),Nat.add(u,u),N.double_eq_add(u)))

def positive(+b: Nat,+d: Nat,+v: Nat) -> N.lt(0n,Nat.mul(Cross.term(b,d),L.pow2(v))):
  +x = L.pow2(b)
  +y = Nat.pow(10n,d)
  +p = Nat.mul(x,y)
  +z = L.pow2(v)
  +xy = Order.scale_strict(0n,x,y,Pow.power_pos(d,10n,{==}),Field.pow2_pos(b))
  +t : N.lt(0n,p) = (%N.zero_mul(y) : N.lt(_,p); xy)
  %N.zero_mul(z) : N.lt(_,Nat.mul(p,z))
  Order.scale_strict(0n,p,z,Field.pow2_pos(v),t)

def width(+f: Nat) -> N.le(Nat.mul(Fix.power(f),2n),Fix.power(1n+f)):
  +p = Fix.power(f)
  %Equal.sym(Nat,Nat.mul(p,2n),Nat.mul(2n,p),N.mul_comm(p,2n)) : N.le(_,Fix.power(1n+f))
  N.mul_le_mul_right(2n,10n,p,{==})

def finish(+n: Nat,+d: Nat,+r: Nat,+f: Nat,fit: N.lt(n,r) & N.lt(r,Nat.mul(n,2n)),
    bounds: N.le(n,Nat.mul(d,Fix.power(f))) & N.le(d,Nat.mul(n,Fix.power(f)))) ->
    N.lt(r,Nat.mul(Nat.mul(d,2n),Fix.power(f))) & N.lt(Nat.mul(d,2n),Nat.mul(r,Fix.power(1n+f))):
  (lo,hi) = fit
  coarse(n,d,r,Nat.mul(d,2n),Fix.power(f),Fix.power(1n+f),{==},width(f),lo,hi,bounds,Pow.power_pos(1n+f,10n,{==}))

def scaled_gap(+m: Nat,+floor: Nat,+scale: Nat,
    proof: N.lt(Nat.mul(L.pow2(1n+floor),scale),Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale)) &
      N.lt(Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale),Nat.mul(Nat.mul(L.pow2(1n+floor),2n),scale))) ->
    N.lt(Nat.mul(L.pow2(1n+floor),scale),Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale)) &
      N.lt(Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale),Nat.mul(Nat.mul(L.pow2(1n+floor),scale),2n)):
  (lo,hi) = proof
  +h = L.pow2(1n+floor)
  +r = Nat.mul(Nat.add(Nat.mul(m,2n),1n),scale)
  (lo,(%Equal.sym(Nat,Nat.mul(Nat.mul(h,scale),2n),Nat.mul(Nat.mul(h,2n),scale),Big.product_order(h,scale,2n)) : N.lt(r,_); hi))

def room_with(+m: Nat,+floor: Nat,+a: Nat,+b: Nat,+dp: Nat,+dn: Nat,+t: Nat,+f: Nat,
    fit: N.le(L.pow2(floor),m),large: N.lt(m,L.pow2(1n+floor)),
    up: N.le(Cross.term(Nat.add(a,1n+floor),dn),Cross.term(b,Nat.add(dp,f))),
    down: N.le(Cross.term(b,dp),Cross.term(Nat.add(a,1n+floor),Nat.add(dn,f)))) ->
    N.lt(Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t))),Nat.mul(Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n),Fix.power(f))) &
    N.lt(Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n),Nat.mul(Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t))),Fix.power(1n+f))):
  +h = L.pow2(1n+floor)
  +t2 = L.pow2(t)
  +v = Nat.mul(Cross.term(a,dn),t2)
  +d = Nat.mul(Cross.term(b,dp),t2)
  +n = Nat.mul(h,v)
  +r = Nat.mul(Nat.add(Nat.mul(m,2n),1n),v)
  finish(n,d,r,f,
    scaled_gap(m,floor,v,gap(m,L.pow2(floor),h,v,positive(a,dn,t),doubles(floor),fit,large)),
    cross_band(Nat.add(a,1n+floor),b,dp,dn,t2,n,d,f,Equal.sym(Nat,n,Nat.mul(Cross.term(Nat.add(a,1n+floor),dn),t2),factors(a,1n+floor,dn,t)),{==},up,down))

def room(+m: Nat,+floor: Nat,+a: Nat,+b: Nat,+dp: Nat,+dn: Nat,+t: Nat,
    fit: N.le(L.pow2(floor),m),large: N.lt(m,L.pow2(1n+floor)),band: Estimate.Room<Nat.add(a,1n+floor),b,dp,dn>) ->
    N.lt(Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t))),Nat.mul(Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n),Fix.power(4n))) &
    N.lt(Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n),Nat.mul(Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t))),Fix.power(5n))):
  Estimate.Room{up,down} = band
  room_with(m,floor,a,b,dp,dn,t,4n,fit,large,up,down)
