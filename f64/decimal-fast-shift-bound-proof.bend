import Base
import ./decimal-fast-growth-proof.bend as Growth
import ./decimal-fast-power-bounds-proof.bend as Cross
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-estimate-room-proof.bend as Words
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./round-clz-proof.bend as Clz
import ./decimal-positive-cut-proof.bend as Pos
import ./decimal-retained-proof.bend as Order
import ./decimal-render-balance-proof.bend as Decimal
import ./decimal-limb-proof.bend as Big
import ./decimal-fix-proof.bend as Fix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def two_exp(+a: Nat,+b: Nat,test: Bool,e: {Nat.is_le(a,b) == test : Bool},h: N.le(L.pow2(a),L.pow2(b))) -> N.le(a,b):
  match test:
    case True{}: e
    case False{}:
      +x = L.pow2(a)
      +y = L.pow2(b)
      Empty.absurd(N.le(a,b),N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,h,Field.pow2_lt(b,a,N.lt_of_not_le(a,b,e)))) )

def two_strict(+a: Nat,+b: Nat,test: Bool,e: {Nat.is_lt(a,b) == test : Bool},h: N.lt(L.pow2(a),L.pow2(b))) -> N.lt(a,b):
  match test:
    case True{}: e
    case False{}:
      +x = L.pow2(a)
      +y = L.pow2(b)
      Empty.absurd(N.lt(a,b),N.lt_irrefl(x)(N.lt_of_lt_of_le(x,y,x,h,Clz.pow_le(b,a,N.le_of_not_lt(a,b,e)))))

def cancel_factor(+a: Nat,+b: Nat,+d: Nat,test: Bool,e: {Nat.is_le(a,b) == test : Bool},pos: N.lt(0n,d),h: N.le(Nat.mul(a,d),Nat.mul(b,d))) -> N.le(a,b):
  match test:
    case True{}: e
    case False{}:
      +x = Nat.mul(a,d)
      +y = Nat.mul(b,d)
      Empty.absurd(N.le(a,b),N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,h,Order.scale_strict(b,a,d,pos,N.lt_of_not_le(a,b,e)))) )

def attach(+u: Nat,+v: Nat,+w: Nat,+s: Nat,rank: {Nat.add(u,v) == s : Nat}) ->
    {Nat.mul(L.pow2(u),Nat.mul(L.pow2(v),w)) == Nat.mul(L.pow2(s),w) : Nat}:
  +p = Nat.mul(L.pow2(u),L.pow2(v))
  Equal.trans(Nat,Nat.mul(L.pow2(u),Nat.mul(L.pow2(v),w)),Nat.mul(p,w),Nat.mul(L.pow2(s),w),
    Equal.sym(Nat,Nat.mul(p,w),Nat.mul(L.pow2(u),Nat.mul(L.pow2(v),w)),N.mul_assoc(L.pow2(u),L.pow2(v),w)),
    Equal.cong(Nat,Nat,n => Nat.mul(n,w),p,L.pow2(s),Words.split_power(u,v,s,rank)))

def regroup(+x: Nat,+e: Nat,+a: Nat,+b: Nat) -> {Nat.add(Nat.add(x,a),Nat.add(e,b)) == Nat.add(Nat.add(e,x),Nat.add(a,b)) : Nat}:
  +l = Nat.add(Nat.add(x,a),Nat.add(e,b))
  +m = Nat.add(Nat.add(Nat.add(x,a),e),b)
  +u = Nat.add(Nat.add(Nat.add(x,e),a),b)
  +v = Nat.add(Nat.add(Nat.add(e,x),a),b)
  +r = Nat.add(Nat.add(e,x),Nat.add(a,b))
  Equal.trans(Nat,l,m,r,Equal.sym(Nat,m,l,N.add_assoc(Nat.add(x,a),e,b)),
    Equal.trans(Nat,m,u,r,Equal.cong(Nat,Nat,n => Nat.add(n,b),Nat.add(Nat.add(x,a),e),Nat.add(Nat.add(x,e),a),Balance.sum_swap(x,a,e)),
      Equal.trans(Nat,u,v,r,Equal.cong(Nat,Nat,n => Nat.add(Nat.add(n,a),b),Nat.add(x,e),Nat.add(e,x),N.add_comm(x,e)),N.add_assoc(Nat.add(e,x),a,b))))

def swap_power(+a: Nat,+b: Nat,+c: Nat) -> {Nat.mul(a,Nat.mul(b,c)) == Nat.mul(b,Nat.mul(a,c)) : Nat}:
  Equal.trans(Nat,Nat.mul(a,Nat.mul(b,c)),Nat.mul(Nat.mul(a,b),c),Nat.mul(b,Nat.mul(a,c)),
    Equal.sym(Nat,Nat.mul(Nat.mul(a,b),c),Nat.mul(a,Nat.mul(b,c)),N.mul_assoc(a,b,c)),Cell.mul_twice(a,b,c))

def cache_scale(+x: Nat,+e: Nat,+i: Nat,+k: Nat,+d: Nat,+A: Nat,
    growth: Growth.Scale<i,Nat.add(x,24n),A>,
    low: N.le(Nat.mul(L.pow2(Nat.add(e,127n)),d),Nat.mul(L.pow2(k),Nat.pow(10n,i))),
    high: N.lt(Nat.mul(L.pow2(k),Nat.pow(10n,i)),Nat.mul(L.pow2(Nat.add(e,128n)),d))) ->
    N.lt(Nat.mul(L.pow2(k),A),Nat.mul(L.pow2(Nat.add(Nat.add(e,x),153n)),d)) &
    N.le(Nat.mul(L.pow2(Nat.add(Nat.add(e,x),151n)),d),Nat.mul(L.pow2(Nat.add(k,4n)),A)):
  Growth.Scale{grow_lo,grow_hi} = growth
  +z = Nat.add(x,24n)
  +y : Nat = 1n+z
  +g = Nat.add(e,x)
  +hi_p = L.pow2(Nat.add(e,128n))
  +lo_p = L.pow2(Nat.add(e,127n))
  +target = Nat.pow(10n,i)
  +K = L.pow2(k)
  +up = Nat.mul(L.pow2(y),Nat.mul(hi_p,d))
  +down = Nat.mul(L.pow2(z),Nat.mul(lo_p,d))
  +u = Nat.mul(L.pow2(Nat.add(g,153n)),d)
  +l = Nat.mul(L.pow2(Nat.add(g,151n)),d)
  +mid_h = Nat.mul(K,Nat.mul(L.pow2(y),target))
  +mid_l = Nat.mul(K,Nat.mul(L.pow2(z),target))
  +oo = Nat.mul(K,Nat.mul(L.pow2(4n),A))
  +lo_terms = Equal.trans(Nat,down,Nat.mul(L.pow2(Nat.add(z,Nat.add(e,127n))),d),l,
    attach(z,Nat.add(e,127n),d,Nat.add(z,Nat.add(e,127n)),{==}),
    Equal.cong(Nat,Nat,n => Nat.mul(L.pow2(n),d),Nat.add(z,Nat.add(e,127n)),Nat.add(g,151n),regroup(x,e,24n,127n)))
  +y_eq = Equal.sym(Nat,Nat.add(x,25n),y,N.add_succ(x,24n))
  +up_idx = Equal.trans(Nat,Nat.add(y,Nat.add(e,128n)),Nat.add(Nat.add(x,25n),Nat.add(e,128n)),Nat.add(g,153n),
    Equal.cong(Nat,Nat,n => Nat.add(n,Nat.add(e,128n)),y,Nat.add(x,25n),y_eq),regroup(x,e,25n,128n))
  +hi_terms = attach(y,Nat.add(e,128n),d,Nat.add(g,153n),up_idx)
  +lo_path = Cell.le_right_at(down,Nat.mul(L.pow2(z),Nat.mul(K,target)),mid_l,
    Equal.sym(Nat,mid_l,Nat.mul(L.pow2(z),Nat.mul(K,target)),swap_power(K,L.pow2(z),target)),Cell.times_right_le(Nat.mul(lo_p,d),Nat.mul(K,target),L.pow2(z),low))
  +hi_path = D.lt_at(mid_h,Nat.mul(L.pow2(y),Nat.mul(K,target)),up,swap_power(K,L.pow2(y),target),
    Cell.times_right_lt(Nat.mul(K,target),Nat.mul(hi_p,d),L.pow2(y),Field.pow2_pos(y),high))
  +out = Nat.mul(L.pow2(Nat.add(k,4n)),A)
  +lower = N.lt_of_le_of_lt(Nat.mul(K,A),mid_h,u,Cell.times_right_le(A,Nat.mul(L.pow2(y),target),K,grow_lo),Floor.lt_right_at(mid_h,up,u,hi_terms,hi_path))
  +upper = N.le_trans(l,mid_l,out,Cell.le_left_at(l,down,mid_l,Equal.sym(Nat,down,l,lo_terms),lo_path),
    Cell.le_right_at(mid_l,oo,out,attach(k,4n,A,Nat.add(k,4n),{==}),Cell.times_right_le(Nat.mul(L.pow2(z),target),Nat.mul(L.pow2(4n),A),K,grow_hi)))
  (lower,upper)

type Bounds<-x: Nat,-e: Nat> is Data:
  Bounds{lower: N.le(3052n,Nat.add(e,x)),upper: N.le(Nat.add(e,x),3058n)}

def remove_tail(+x: Nat,+e: Nat,+dl: Nat,+dh: Nat,+d: Nat,dpos: N.lt(0n,d),
    lo: N.lt(Nat.mul(L.pow2(dl),d),Nat.mul(L.pow2(Nat.add(Nat.add(e,x),153n)),d)),
    hi: N.le(Nat.mul(L.pow2(Nat.add(Nat.add(e,x),151n)),d),Nat.mul(L.pow2(dh),d)),
    lo_e: {dl == Nat.add(3051n,153n) : Nat},hi_e: {dh == Nat.add(3058n,151n) : Nat}) -> Bounds<x,e>:
  +g = Nat.add(e,x)
  +p = Nat.add(g,151n)
  +q = Nat.add(g,153n)
  +l = Nat.add(3051n,153n)
  +h = Nat.add(3058n,151n)
  +bl = L.pow2(dl)
  +bq = L.pow2(q)
  +bp = L.pow2(p)
  +bh = L.pow2(dh)
  +lt = two_strict(dl,q,Nat.is_lt(dl,q),{==},N.lt_of_mul_lt_mul_right(bl,bq,d,lo))
  +le = two_exp(p,dh,Nat.is_le(p,dh),{==},cancel_factor(bp,bh,d,Nat.is_le(bp,bh),{==},dpos,hi))
  +small = D.lt_at(l,dl,q,Equal.sym(Nat,dl,l,lo_e),lt)
  +large = Cell.le_right_at(p,dh,h,hi_e,le)
  Bounds{N.succ_le_of_lt(3051n,g,N.lt_of_add_lt_add_right(3051n,g,153n,small)),Signed.cancel(g,3058n,151n,large)}

def scaled_bounds(+x: Nat,+e: Nat,+k: Nat,+u: Nat,+v: Nat,+d: Nat,+n: Nat,+h: Nat,+dpos: N.lt(0n,d),
    +key: {Nat.mul(h,d) == n : Nat},
    lo_dec: N.le(L.pow2(u),h),hi_dec: N.le(h,L.pow2(v)),
    lo: N.lt(Nat.mul(L.pow2(k),n),Nat.mul(L.pow2(Nat.add(Nat.add(e,x),153n)),d)),
    hi: N.le(Nat.mul(L.pow2(Nat.add(Nat.add(e,x),151n)),d),Nat.mul(L.pow2(Nat.add(k,4n)),n)),
    lo_e: {Nat.add(k,u) == Nat.add(3051n,153n) : Nat},hi_e: {Nat.add(Nat.add(k,4n),v) == Nat.add(3058n,151n) : Nat}) -> Bounds<x,e>:
  +g = Nat.add(e,x)
  +l0 = Nat.add(k,u)
  +r0 = Nat.add(Nat.add(k,4n),v)
  +p = Nat.mul(L.pow2(k),n)
  +q = Nat.mul(L.pow2(Nat.add(g,153n)),d)
  +w = Nat.mul(L.pow2(Nat.add(k,4n)),n)
  +r = Nat.mul(L.pow2(r0),d)
  +l = Nat.mul(L.pow2(l0),d)
  +low = N.lt_of_le_of_lt(l,p,q,Cell.le_left_at(l,Nat.mul(L.pow2(k),Nat.mul(L.pow2(u),d)),p,
    Equal.sym(Nat,Nat.mul(L.pow2(k),Nat.mul(L.pow2(u),d)),l,attach(k,u,d,l0,{==})),
    Cell.times_right_le(Nat.mul(L.pow2(u),d),n,L.pow2(k),Cell.le_right_at(Nat.mul(L.pow2(u),d),Nat.mul(h,d),n,key,
      N.mul_le_mul_right(L.pow2(u),h,d,lo_dec)))),lo)
  +upper = N.le_trans(Nat.mul(L.pow2(Nat.add(g,151n)),d),w,r,hi,Cell.le_right_at(w,Nat.mul(L.pow2(Nat.add(k,4n)),Nat.mul(L.pow2(v),d)),r,
    attach(Nat.add(k,4n),v,d,r0,{==}),Cell.times_right_le(n,Nat.mul(L.pow2(v),d),L.pow2(Nat.add(k,4n)),
      Cell.le_left_at(n,Nat.mul(h,d),Nat.mul(L.pow2(v),d),Equal.sym(Nat,Nat.mul(h,d),n,key),N.mul_le_mul_right(h,L.pow2(v),d,hi_dec)))))
  remove_tail(x,e,l0,r0,d,dpos,low,upper,lo_e,hi_e)

def fringe(+a: Nat,+b: Nat,+m: Nat,+r: Nat,+s: Nat,+i: Nat,+j: Nat,
    ie: {i == Nat.add(Nat.mul(a,m),r) : Nat},je: {j == Nat.add(Nat.mul(b,m),s) : Nat},fit: N.le(Nat.mul(r,b),Nat.mul(s,a))) ->
    N.le(Nat.mul(i,b),Nat.mul(j,a)):
  +x = Nat.mul(Nat.mul(a,m),b)
  +y = Nat.mul(Nat.mul(b,m),a)
  +p = Nat.mul(r,b)
  +q = Nat.mul(s,a)
  +l = Nat.mul(i,b)
  +h = Nat.mul(j,a)
  +left = Equal.trans(Nat,l,Nat.mul(Nat.add(Nat.mul(a,m),r),b),Nat.add(x,p),
    Equal.cong(Nat,Nat,n => Nat.mul(n,b),i,Nat.add(Nat.mul(a,m),r),ie),N.add_mul(Nat.mul(a,m),r,b))
  +right = Equal.trans(Nat,h,Nat.mul(Nat.add(Nat.mul(b,m),s),a),Nat.add(y,q),
    Equal.cong(Nat,Nat,n => Nat.mul(n,a),j,Nat.add(Nat.mul(b,m),s),je),N.add_mul(Nat.mul(b,m),s,a))
  +swap = Equal.trans(Nat,x,Nat.mul(Nat.mul(a,b),m),y,Big.product_order(a,m,b),
    Equal.trans(Nat,Nat.mul(Nat.mul(a,b),m),Nat.mul(Nat.mul(b,a),m),y,
      Equal.cong(Nat,Nat,n => Nat.mul(n,m),Nat.mul(a,b),Nat.mul(b,a),N.mul_comm(a,b)),
      Equal.sym(Nat,y,Nat.mul(Nat.mul(b,a),m),Big.product_order(b,m,a))))
  Cell.le_left_at(l,Nat.add(x,p),h,left,Cell.le_right_at(Nat.add(x,p),Nat.add(y,q),h,Equal.sym(Nat,h,Nat.add(y,q),right),
    Cell.le_left_at(Nat.add(x,p),Nat.add(y,p),Nat.add(y,q),Equal.cong(Nat,Nat,n => Nat.add(n,p),x,y,swap),N.add_le_add_left(p,q,y,fit))))

def power_lower() -> N.le(Nat.mul(1156n,87n),Nat.mul(289n,348n)):
  Cell.le_right_at(Nat.mul(1156n,87n),Nat.mul(348n,289n),Nat.mul(289n,348n),N.mul_comm(348n,289n),fringe(289n,87n,4n,0n,0n,1156n,348n,{==},{==},{==}))

def power_upper() -> N.le(Nat.mul(348n,103n),Nat.mul(31n,1157n)):
  Cell.le_right_at(Nat.mul(348n,103n),Nat.mul(1157n,31n),Nat.mul(31n,1157n),N.mul_comm(1157n,31n),fringe(31n,103n,11n,7n,24n,348n,1157n,{==},{==},{==}))

def decimal_band(+base: Nat,+cap: Nat,+u: Nat,+v: Nat,+i: Nat,+h: Nat,+radix: Fix.Radix<base,cap>,
    +magnitude: {Nat.pow(10n,i) == h : Nat},
    lo: N.le(Nat.mul(u,87n),Nat.mul(289n,i)),hi: N.le(Nat.mul(i,103n),Nat.mul(31n,v))) ->
    N.le(L.pow2(u),h) & N.le(h,L.pow2(v)):
  (Cell.le_right_at(L.pow2(u),Nat.pow(10n,i),h,magnitude,Cross.bin_to_dec(base,cap,u,i,radix,lo)),
    Cell.le_left_at(h,Nat.pow(10n,i),L.pow2(v),Equal.sym(Nat,Nat.pow(10n,i),h,magnitude),Cross.dec_to_bin(base,cap,i,v,radix,hi)))

def bounds_at(+x: Nat,+e: Nat,+k: Nat,+u: Nat,+v: Nat,+d: Nat,+n: Nat,+h: Nat,
    dpos: N.lt(0n,d),key: {Nat.mul(h,d) == n : Nat},binary: N.le(L.pow2(u),h) & N.le(h,L.pow2(v)),
    window: N.lt(Nat.mul(L.pow2(k),n),Nat.mul(L.pow2(Nat.add(Nat.add(e,x),153n)),d)) &
      N.le(Nat.mul(L.pow2(Nat.add(Nat.add(e,x),151n)),d),Nat.mul(L.pow2(Nat.add(k,4n)),n)),
    l: {Nat.add(k,u) == Nat.add(3051n,153n) : Nat},r: {Nat.add(Nat.add(k,4n),v) == Nat.add(3058n,151n) : Nat}) -> Bounds<x,e>:
  (low_dec,high_dec) = binary
  (lo,hi) = window
  scaled_bounds(x,e,k,u,v,d,n,h,dpos,key,low_dec,high_dec,lo,hi,l,r)
