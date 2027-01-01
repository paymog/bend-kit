import Base
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def inside(+x: Nat,+lo: Nat,+hi: Nat) -> Bool:
  Bool.and(Nat.is_le(lo,x),Nat.is_le(x,hi))

def shifted.lower(+x: Nat,+lo: Nat,+p: Nat,h: N.le(p,lo)) ->
  {Nat.is_le(lo,Nat.add(x,p)) == Nat.is_le(Nat.sub(lo,p),x) : Bool}:
  +d = Nat.sub(lo,p)
  %N.sub_add_cancel(lo,p,h) : {Nat.is_le(_,Nat.add(x,p)) == Nat.is_le(d,x) : Bool}
  Equal.sym(Bool,Nat.is_le(d,x),Nat.is_le(Nat.add(d,p),Nat.add(x,p)),N.add_le_add_iff_right(d,x,p))

def shifted.upper(+x: Nat,+hi: Nat,+p: Nat,h: N.le(p,hi)) ->
  {Nat.is_le(Nat.add(x,p),hi) == Nat.is_le(x,Nat.sub(hi,p)) : Bool}:
  +d = Nat.sub(hi,p)
  %N.sub_add_cancel(hi,p,h) : {Nat.is_le(Nat.add(x,p),_) == Nat.is_le(x,d) : Bool}
  Equal.sym(Bool,Nat.is_le(x,d),Nat.is_le(Nat.add(x,p),Nat.add(d,p)),N.add_le_add_iff_right(x,d,p))

def and_right_false(v: Bool) -> {Bool.and(v,False{}) == False{} : Bool}:
  match v:
    case False{}: {==}
    case True{}: {==}

def nowrap(+x: Nat,+p: Nat,+lo: Nat,+hi: Nat,+cap: Nat,hlo: N.le(p,lo),hhi: N.le(p,hi),fit: N.lt(Nat.add(x,p),cap)) ->
  {inside(Nat.mod(Nat.add(x,p),cap),lo,hi) == inside(x,Nat.sub(lo,p),Nat.sub(hi,p)) : Bool}:
  +s = Nat.add(x,p)
  +l = Nat.sub(lo,p)
  +h = Nat.sub(hi,p)
  %Equal.sym(Nat,Nat.mod(s,cap),s,N.mod_eq_of_lt(s,cap,fit)) : {inside(_,lo,hi) == inside(x,l,h) : Bool}
  %Equal.sym(Bool,Nat.is_le(lo,s),Nat.is_le(l,x),shifted.lower(x,lo,p,hlo)) :
    {Bool.and(_,Nat.is_le(s,hi)) == inside(x,l,h) : Bool}
  Equal.cong(Bool,Bool,v => Bool.and(Nat.is_le(l,x),v),Nat.is_le(s,hi),Nat.is_le(x,h),shifted.upper(x,hi,p,hhi))

def wrap_remainder(+x: Nat,+p: Nat,+cap: Nat,+room: N.le(cap,Nat.add(x,p)),bound: N.lt(x,cap),small: N.lt(p,cap)) ->
  +Sigma<{Nat.mod(Nat.add(x,p),cap) == Nat.sub(Nat.add(x,p),cap) : Nat},_ => N.lt(Nat.sub(Nat.add(x,p),cap),p)>:
  +sum = Nat.add(x,p)
  +r = Nat.sub(sum,cap)
  +e = N.sub_add_cancel(sum,cap,room)
  +gap : N.lt(Nat.add(r,cap),Nat.add(p,cap)) =
    (%Equal.sym(Nat,Nat.add(r,cap),sum,e) : N.lt(_,Nat.add(p,cap));
     %Equal.sym(Nat,Nat.add(p,cap),Nat.add(cap,p),N.add_comm(p,cap)) : N.lt(sum,_); N.add_lt_add_right(x,cap,p,bound))
  +lt = N.lt_of_add_lt_add_right(r,p,cap,gap)
  +same : {sum == A.pack(cap,1n,r) : Nat} =
    (%Equal.sym(Nat,Nat.mul(cap,1n),cap,N.mul_one(cap)) : {sum == Nat.add(r,_) : Nat}; Equal.sym(Nat,Nat.add(r,cap),sum,e))
  (Equal.trans(Nat,Nat.mod(sum,cap),Nat.mod(A.pack(cap,1n,r),cap),r,
    Equal.cong(Nat,Nat,v => Nat.mod(v,cap),sum,A.pack(cap,1n,r),same),A.remainder(cap,1n,r,N.lt_trans(r,p,cap,lt,small))),lt)

def rejected(+x: Nat,+p: Nat,+lo: Nat,+hi: Nat,+cap: Nat,hp: N.le(p,lo),hhi: N.le(p,hi),top: N.lt(hi,cap),
  +wrap: N.le(cap,Nat.add(x,p)),r: +Sigma<{Nat.mod(Nat.add(x,p),cap) == Nat.sub(Nat.add(x,p),cap) : Nat},_ => N.lt(Nat.sub(Nat.add(x,p),cap),p)>) ->
  {inside(Nat.mod(Nat.add(x,p),cap),lo,hi) == inside(x,Nat.sub(lo,p),Nat.sub(hi,p)) : Bool}:
  (eq,h) = r
  +sum = Nat.add(x,p)
  +z = Nat.sub(sum,cap)
  +nl = Nat.sub(lo,p)
  +nh = Nat.sub(hi,p)
  +outside = N.not_le_of_lt(z,lo,N.lt_of_lt_of_le(z,p,lo,h,hp))
  +after = N.not_le_of_lt(hi,sum,N.lt_of_lt_of_le(hi,cap,sum,top,wrap))
  +no = Equal.trans(Bool,Nat.is_le(x,nh),Nat.is_le(sum,hi),False{},Equal.sym(Bool,Nat.is_le(sum,hi),Nat.is_le(x,nh),shifted.upper(x,hi,p,hhi)),after)
  %Equal.sym(Nat,Nat.mod(sum,cap),z,eq) : {inside(_,lo,hi) == inside(x,nl,nh) : Bool}
  %Equal.sym(Bool,Nat.is_le(lo,z),False{},outside) : {Bool.and(_,Nat.is_le(z,hi)) == inside(x,nl,nh) : Bool}
  %Equal.sym(Bool,Nat.is_le(x,nh),False{},no) : {False{} == Bool.and(Nat.is_le(nl,x),_) : Bool}
  Equal.sym(Bool,Bool.and(Nat.is_le(nl,x),False{}),False{},and_right_false(Nat.is_le(nl,x)))

def translate(fits: Bool,+x: Nat,+p: Nat,+lo: Nat,+hi: Nat,+cap: Nat,branch: {Nat.is_lt(Nat.add(x,p),cap) == fits : Bool},
  xfit: N.lt(x,cap),+plo: N.le(p,lo),+top: N.lt(hi,cap),ordered: N.le(lo,hi)) ->
  {inside(Nat.mod(Nat.add(x,p),cap),lo,hi) == inside(x,Nat.sub(lo,p),Nat.sub(hi,p)) : Bool}:
  match fits:
    case True{}:
      nowrap(x,p,lo,hi,cap,plo,N.le_trans(p,lo,hi,plo,ordered),branch)
    case False{}:
      +wrap = N.le_of_not_lt(Nat.add(x,p),cap,branch)
      +phi = N.le_trans(p,lo,hi,plo,ordered)
      rejected(x,p,lo,hi,cap,plo,phi,top,wrap,wrap_remainder(x,p,cap,wrap,xfit,N.lt_of_le_of_lt(p,hi,cap,phi,top)))
