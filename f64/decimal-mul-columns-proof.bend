import Base
import ./decimal-fast-div10-proof.bend as Rank
import ./decimal-limb-proof.bend as Big
import ./decimal-right-bits-proof.bend as Spill
import ./round-wide-add-proof.bend as Add
import bend-mathlib@0.8.0.0/nat.bend as N

def column(+half: Nat,+base: Nat,+p00: Nat,+p01: Nat,+p10: Nat,+p11: Nat) -> Nat:
  Nat.add(Nat.mul(p11,base),Rank.push(half,Nat.add(p01,p10),p00))

def mul_push(+half: Nat,+m: Nat,+hi: Nat,+lo: Nat) ->
    {Nat.mul(m,Rank.push(half,hi,lo)) == Rank.push(half,Nat.mul(m,hi),Nat.mul(m,lo)) : Nat}:
  +x = Nat.mul(m,Nat.mul(hi,half))
  +y = Nat.mul(Nat.mul(m,hi),half)
  +z = Nat.mul(m,lo)
  Equal.trans(Nat,Nat.mul(m,Rank.push(half,hi,lo)),Nat.add(x,z),Nat.add(y,z),N.mul_add(m,Nat.mul(hi,half),lo),
    Equal.cong(Nat,Nat,j => Nat.add(j,z),x,y,Equal.sym(Nat,y,x,N.mul_assoc(m,hi,half))))

def push_mul(+half: Nat,+m: Nat,+hi: Nat,+lo: Nat) ->
    {Nat.mul(Rank.push(half,hi,lo),m) == Rank.push(half,Nat.mul(hi,m),Nat.mul(lo,m)) : Nat}:
  +x = Nat.mul(Nat.mul(hi,half),m)
  +y = Nat.mul(Nat.mul(hi,m),half)
  +z = Nat.mul(lo,m)
  Equal.trans(Nat,Nat.mul(Rank.push(half,hi,lo),m),Nat.add(x,z),Nat.add(y,z),N.add_mul(Nat.mul(hi,half),lo,m),
    Equal.cong(Nat,Nat,j => Nat.add(j,z),x,y,Big.product_order(hi,half,m)))

def regroup(+half: Nat,+base: Nat,+p00: Nat,+p01: Nat,+p10: Nat,+p11: Nat,square: {Nat.mul(half,half) == base : Nat}) ->
    {Rank.push(half,Rank.push(half,p11,p01),Rank.push(half,p10,p00)) == column(half,base,p00,p01,p10,p11) : Nat}:
  +h = Nat.mul(p11,base)
  +a = Nat.mul(p01,half)
  +b = Rank.push(half,p10,p00)
  +x = Nat.add(a,b)
  +z = Rank.push(half,Nat.add(p01,p10),p00)
  +merged = Equal.trans(Nat,x,Nat.add(Nat.add(a,Nat.mul(p10,half)),p00),z,
    Equal.sym(Nat,Nat.add(Nat.add(a,Nat.mul(p10,half)),p00),x,N.add_assoc(a,Nat.mul(p10,half),p00)),
    Equal.cong(Nat,Nat,j => Nat.add(j,p00),Nat.add(a,Nat.mul(p10,half)),Nat.mul(Nat.add(p01,p10),half),
      Equal.sym(Nat,Nat.mul(Nat.add(p01,p10),half),Nat.add(a,Nat.mul(p10,half)),N.add_mul(p01,p10,half))))
  Equal.trans(Nat,Rank.push(half,Rank.push(half,p11,p01),b),Rank.push(base,p11,x),Rank.push(base,p11,z),
    Spill.spill_balance(base,half,half,p01,b,p11,Rank.push(half,p11,p01),x,square,{==},{==}),
    Equal.cong(Nat,Nat,j => Nat.add(h,j),x,z,merged))

def exact(+half: Nat,+base: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat,square: {Nat.mul(half,half) == base : Nat}) ->
    {Nat.mul(Rank.push(half,a,x),Rank.push(half,b,y)) == column(half,base,Nat.mul(x,y),Nat.mul(a,y),Nat.mul(x,b),Nat.mul(a,b)) : Nat}:
  +right = Rank.push(half,b,y)
  +h = Nat.mul(a,right)
  +l = Nat.mul(x,right)
  +p00 = Nat.mul(x,y)
  +p01 = Nat.mul(a,y)
  +p10 = Nat.mul(x,b)
  +p11 = Nat.mul(a,b)
  +aa = Rank.push(half,p11,p01)
  +bb = Rank.push(half,p10,p00)
  +out = column(half,base,p00,p01,p10,p11)
  Equal.trans(Nat,Nat.mul(Rank.push(half,a,x),right),Rank.push(half,h,l),out,push_mul(half,right,a,x),
    Equal.trans(Nat,Rank.push(half,h,l),Rank.push(half,aa,bb),out,
      Equal.trans(Nat,Rank.push(half,h,l),Rank.push(half,aa,l),Rank.push(half,aa,bb),
        Equal.cong(Nat,Nat,j => Rank.push(half,j,l),h,aa,mul_push(half,a,b,y)),
        Equal.cong(Nat,Nat,j => Rank.push(half,aa,j),l,bb,mul_push(half,x,b,y))),regroup(half,base,p00,p01,p10,p11,square)))

def sum_push(+base: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat) ->
    {Rank.push(base,Nat.add(a,b),Nat.add(x,y)) == Nat.add(Rank.push(base,a,x),Rank.push(base,b,y)) : Nat}:
  +l = Nat.mul(a,base)
  +r = Nat.mul(b,base)
  +s = Nat.mul(Nat.add(a,b),base)
  Equal.trans(Nat,Nat.add(s,Nat.add(x,y)),Nat.add(Nat.add(l,r),Nat.add(x,y)),Nat.add(Nat.add(l,x),Nat.add(r,y)),
    Equal.cong(Nat,Nat,j => Nat.add(j,Nat.add(x,y)),s,Nat.add(l,r),N.add_mul(a,b,base)),Add.cross(l,r,x,y))

def prepend(+base: Nat,+a: Nat,+b: Nat,+x: Nat) ->
    {Nat.add(Nat.mul(a,base),Rank.push(base,b,x)) == Rank.push(base,Nat.add(a,b),x) : Nat}:
  +m = Nat.mul(a,base)
  +n = Nat.mul(b,base)
  Equal.trans(Nat,Nat.add(m,Nat.add(n,x)),Nat.add(Nat.add(m,n),x),Rank.push(base,Nat.add(a,b),x),
    Equal.sym(Nat,Nat.add(Nat.add(m,n),x),Nat.add(m,Nat.add(n,x)),N.add_assoc(m,n,x)),
    Equal.cong(Nat,Nat,j => Nat.add(j,x),Nat.add(m,n),Nat.mul(Nat.add(a,b),base),
      Equal.sym(Nat,Nat.mul(Nat.add(a,b),base),Nat.add(m,n),N.add_mul(a,b,base))))

def middle(+h00: Nat,+l01: Nat,+l10: Nat) -> Nat: Nat.add(Nat.add(h00,l01),l10)

def folded_middle(+half: Nat,+p00: Nat,+h00: Nat,+l00: Nat,+l01: Nat,+l10: Nat,
    split: {Rank.push(half,h00,l00) == p00 : Nat}) ->
    {Rank.push(half,Nat.add(l01,l10),p00) == Rank.push(half,middle(h00,l01,l10),l00) : Nat}:
  +t = Nat.add(l01,l10)
  +a = Nat.mul(t,half)
  +b = Rank.push(half,h00,l00)
  +z = middle(h00,l01,l10)
  +out = Rank.push(half,z,l00)
  Equal.trans(Nat,Nat.add(a,p00),Nat.add(a,b),out,Equal.cong(Nat,Nat,j => Nat.add(a,j),p00,b,Equal.sym(Nat,b,p00,split)),
    Equal.trans(Nat,Nat.add(a,b),Rank.push(half,Nat.add(t,h00),l00),out,prepend(half,t,h00,l00),
      Equal.cong(Nat,Nat,j => Rank.push(half,j,l00),Nat.add(t,h00),z,
        Equal.trans(Nat,Nat.add(t,h00),Nat.add(h00,t),z,N.add_comm(t,h00),Equal.sym(Nat,z,Nat.add(h00,t),N.add_assoc(h00,l01,l10))))))

def folded_cross(+half: Nat,+base: Nat,+p00: Nat,+p01: Nat,+p10: Nat,+h01: Nat,+l01: Nat,+h10: Nat,+l10: Nat,
    square: {Nat.mul(half,half) == base : Nat},a: {Rank.push(half,h01,l01) == p01 : Nat},b: {Rank.push(half,h10,l10) == p10 : Nat}) ->
    {Rank.push(half,Nat.add(p01,p10),p00) == Rank.push(base,Nat.add(h01,h10),Rank.push(half,Nat.add(l01,l10),p00)) : Nat}:
  +h = Nat.add(h01,h10)
  +l = Nat.add(l01,l10)
  +x = Rank.push(half,h,l)
  +y = Nat.add(p01,p10)
  +p = Rank.push(half,h01,l01)
  +q = Rank.push(half,h10,l10)
  +e = Equal.trans(Nat,x,Nat.add(p,q),y,sum_push(half,h01,l01,h10,l10),
    Equal.trans(Nat,Nat.add(p,q),Nat.add(p01,q),y,Equal.cong(Nat,Nat,j => Nat.add(j,q),p,p01,a),Equal.cong(Nat,Nat,j => Nat.add(p01,j),q,p10,b)))
  Spill.spill_balance(base,half,half,l,p00,h,y,Rank.push(half,l,p00),square,Equal.sym(Nat,x,y,e),{==})

def high_word(+p11: Nat,+h01: Nat,+h10: Nat,+mh: Nat) -> Nat: Nat.add(Nat.add(Nat.add(p11,h01),h10),mh)

def accumulate(+half: Nat,+base: Nat,+p00: Nat,+p01: Nat,+p10: Nat,+p11: Nat,
    +h00: Nat,+l00: Nat,+h01: Nat,+l01: Nat,+h10: Nat,+l10: Nat,+mh: Nat,+ml: Nat,
    +square: {Nat.mul(half,half) == base : Nat},r0: {Rank.push(half,h00,l00) == p00 : Nat},
    r1: {Rank.push(half,h01,l01) == p01 : Nat},r2: {Rank.push(half,h10,l10) == p10 : Nat},
    mid: {Rank.push(half,mh,ml) == middle(h00,l01,l10) : Nat}) ->
    {column(half,base,p00,p01,p10,p11) == Rank.push(base,high_word(p11,h01,h10,mh),Rank.push(half,ml,l00)) : Nat}:
  +h = Nat.add(h01,h10)
  +l = Nat.add(l01,l10)
  +b = Rank.push(half,Nat.add(p01,p10),p00)
  +t = Rank.push(half,l,p00)
  +m = middle(h00,l01,l10)
  +x = Rank.push(half,m,l00)
  +y = Rank.push(half,ml,l00)
  +v = Rank.push(base,mh,y)
  +n = Nat.mul(p11,base)
  +a = Nat.add(p11,h)
  +z = high_word(p11,h01,h10,mh)
  +out = Rank.push(base,z,y)
  +middle_step = Equal.trans(Nat,t,x,v,folded_middle(half,p00,h00,l00,l01,l10,r0),
    Spill.spill_balance(base,half,half,ml,l00,mh,m,y,square,Equal.sym(Nat,Rank.push(half,mh,ml),m,mid),{==}))
  +cross = Equal.trans(Nat,b,Rank.push(base,h,t),Rank.push(base,h,v),folded_cross(half,base,p00,p01,p10,h01,l01,h10,l10,square,r1,r2),
    Equal.cong(Nat,Nat,j => Rank.push(base,h,j),t,v,middle_step))
  +last = Equal.trans(Nat,Nat.add(n,Rank.push(base,h,v)),Rank.push(base,a,v),out,prepend(base,p11,h,v),
    Equal.trans(Nat,Rank.push(base,a,v),Rank.push(base,Nat.add(a,mh),y),out,prepend(base,a,mh,y),
      Equal.cong(Nat,Nat,j => Rank.push(base,Nat.add(j,mh),y),a,Nat.add(Nat.add(p11,h01),h10),
        Equal.sym(Nat,Nat.add(Nat.add(p11,h01),h10),a,N.add_assoc(p11,h01,h10)))))
  Equal.trans(Nat,Nat.add(n,b),Nat.add(n,Rank.push(base,h,v)),out,Equal.cong(Nat,Nat,j => Nat.add(n,j),b,Rank.push(base,h,v),cross),last)
