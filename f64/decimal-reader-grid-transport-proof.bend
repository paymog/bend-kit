import Base
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-reader-rational-scale-proof.bend as Ratio
import ./decimal-neighbors-proof.bend as Printer
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-boundary-proof.bend as Boundary
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def point_eq(+C: Nat,+n: Nat,+two: Nat,+q: Nat,+f: Nat,+h: Nat,
    cross: {Nat.mul(C,f) == Nat.mul(n,h) : Nat}) ->
    {Nat.mul(Nat.mul(C,Nat.mul(two,q)),f) == Nat.mul(Nat.mul(n,two),Nat.mul(h,q)) : Nat}:
  +k = Nat.mul(two,q)
  +a = Nat.mul(C,f)
  +b = Nat.mul(n,h)
  Equal.trans(Nat,Nat.mul(Nat.mul(C,k),f),Nat.mul(a,k),Nat.mul(Nat.mul(n,two),Nat.mul(h,q)),Big.product_order(C,k,f),
    Equal.trans(Nat,Nat.mul(a,k),Nat.mul(b,k),Nat.mul(Nat.mul(n,two),Nat.mul(h,q)),
      Equal.cong(Nat,Nat,t => Nat.mul(t,k),a,b,cross),Ratio.pair_product(n,h,two,q)))

def margin_eq(+p: Nat,+Cden: Nat,+d: Nat,+bias: Nat,+h: Nat,+q: Nat,+step: Nat,
    powers: {Nat.mul(p,bias) == Nat.mul(step,Nat.mul(h,q)) : Nat}) ->
    {Nat.mul(Nat.mul(p,Cden),Nat.mul(d,bias)) == Nat.mul(Nat.mul(step,d),Nat.mul(Nat.mul(h,Cden),q)) : Nat}:
  +pC = Nat.mul(p,Cden)
  +db = Nat.mul(d,bias)
  +margin = Nat.mul(step,d)
  +hq = Nat.mul(h,q)
  +all = Nat.mul(Nat.mul(h,Cden),q)
  +pb = Nat.mul(p,bias)
  +c = Nat.mul(Cden,d)
  +left = Nat.mul(pC,db)
  +right = Nat.mul(margin,all)
  +ordered : {left == Nat.mul(pb,c) : Nat} = Equal.trans(Nat,left,Nat.mul(pC,Nat.mul(bias,d)),Nat.mul(pb,c),
    Equal.cong(Nat,Nat,t => Nat.mul(pC,t),db,Nat.mul(bias,d),N.mul_comm(d,bias)),Ratio.pair_product(p,Cden,bias,d))
  +toward : {right == Nat.mul(Nat.mul(step,hq),c) : Nat} = Equal.trans(Nat,right,Nat.mul(margin,Nat.mul(hq,Cden)),Nat.mul(Nat.mul(step,hq),c),
    Equal.cong(Nat,Nat,t => Nat.mul(margin,t),all,Nat.mul(hq,Cden),Big.product_order(h,Cden,q)),
    Equal.trans(Nat,Nat.mul(margin,Nat.mul(hq,Cden)),Nat.mul(Nat.mul(step,hq),Nat.mul(d,Cden)),Nat.mul(Nat.mul(step,hq),c),
      Ratio.pair_product(step,d,hq,Cden),Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(step,hq),t),Nat.mul(d,Cden),c,N.mul_comm(d,Cden))))
  Equal.trans(Nat,left,Nat.mul(pb,c),right,ordered,
    Equal.trans(Nat,Nat.mul(pb,c),Nat.mul(Nat.mul(step,hq),c),right,
      Equal.cong(Nat,Nat,t => Nat.mul(t,c),pb,Nat.mul(step,hq),powers),Equal.sym(Nat,right,Nat.mul(Nat.mul(step,hq),c),toward)))

def common_margin(+p: Nat,+d: Nat,+f: Nat,+g: Nat,+c: Nat,
    eq: {Nat.mul(p,f) == Nat.mul(d,g) : Nat}) -> {Nat.mul(Nat.mul(c,p),f) == Nat.mul(Nat.mul(c,d),g) : Nat}:
  +x = Nat.mul(p,f)
  +y = Nat.mul(d,g)
  Equal.trans(Nat,Nat.mul(Nat.mul(c,p),f),Nat.mul(c,x),Nat.mul(Nat.mul(c,d),g),N.mul_assoc(c,p,f),
    Equal.trans(Nat,Nat.mul(c,x),Nat.mul(c,y),Nat.mul(Nat.mul(c,d),g),
      Equal.cong(Nat,Nat,t => Nat.mul(c,t),x,y,eq),Equal.sym(Nat,Nat.mul(Nat.mul(c,d),g),Nat.mul(c,y),N.mul_assoc(c,d,g))))

def aligned(+even: Bool,+m: Nat,+width: Nat,+half: Nat,+p: Nat,+q: Nat,+C: Nat,+Cden: Nat,+n: Nat,+d: Nat,+bias: Nat,+h: Nat,+step: Nat,
    f_pos: N.lt(0n,Nat.mul(d,bias)),g_pos: N.lt(0n,Nat.mul(Nat.mul(h,Cden),q)),
    same_value: {Nat.mul(C,Nat.mul(d,bias)) == Nat.mul(n,Nat.mul(h,Cden)) : Nat},
    powers: {Nat.mul(p,bias) == Nat.mul(step,Nat.mul(h,q)) : Nat},
    residence: Printer.Contains(even,Nat.mul(Nat.mul(m,width),Nat.mul(p,Cden)),Nat.mul(2n,q),Nat.mul(p,Cden),Nat.mul(half,Nat.mul(p,Cden)),C)) ->
    Move.Margins(even,Nat.mul(Nat.mul(m,width),Nat.mul(step,d)),Nat.mul(n,2n),Nat.mul(step,d),Nat.mul(half,Nat.mul(step,d))):
  +a = Nat.mul(p,Cden)
  +b = Nat.mul(step,d)
  +f = Nat.mul(d,bias)
  +g = Nat.mul(Nat.mul(h,Cden),q)
  +c = Nat.mul(m,width)
  +eq = margin_eq(p,Cden,d,bias,h,q,step,powers)
  Move.transport(even,Nat.mul(c,a),Nat.mul(2n,q),a,Nat.mul(half,a),C,Nat.mul(c,b),Nat.mul(n,2n),b,Nat.mul(half,b),f,g,f_pos,g_pos,
    common_margin(a,b,f,g,c,eq),point_eq(C,n,2n,q,f,Nat.mul(h,Cden),same_value),eq,
    common_margin(a,b,f,g,half,eq),residence)

def powered(+a: Nat,+bias: Nat,+k: Nat,+x: Nat,+q: Nat,eq: {Nat.add(a,bias) == Nat.add(k,Nat.add(x,q)) : Nat}) ->
    {Nat.mul(L.pow2(a),L.pow2(bias)) == Nat.mul(L.pow2(k),Nat.mul(L.pow2(x),L.pow2(q))) : Nat}:
  %Field.pow2_add(x,q) : {Nat.mul(L.pow2(a),L.pow2(bias)) == Nat.mul(L.pow2(k),_) : Nat}
  Ratio.product_at(a,bias,k,Nat.add(x,q),eq)

def two(+a: Nat) -> {Nat.mul(a,2n) == Nat.double(a) : Nat}:
  %Equal.sym(Nat,Nat.mul(a,2n),Nat.mul(2n,a),N.mul_comm(a,2n)) : {_ == Nat.double(a) : Nat}
  %Equal.sym(Nat,Nat.mul(2n,a),Nat.add(Nat.mul(1n,a),a),N.succ_mul(1n,a)) : {_ == Nat.double(a) : Nat}
  %Equal.sym(Nat,Nat.mul(1n,a),a,N.one_mul(a)) : {Nat.add(_,a) == Nat.double(a) : Nat}
  Equal.sym(Nat,Nat.double(a),Nat.add(a,a),N.double_eq_add(a))

def left_two(+a: Nat) -> {Nat.mul(2n,a) == Nat.double(a) : Nat}:
  Equal.trans(Nat,Nat.mul(2n,a),Nat.mul(a,2n),Nat.double(a),N.mul_comm(2n,a),two(a))

def center(+m: Nat,+d: Nat) -> {Nat.mul(Nat.mul(m,2n),d) == Cell.center(m,d) : Nat}:
  +p = Nat.mul(m,d)
  Equal.trans(Nat,Nat.mul(Nat.mul(m,2n),d),Nat.mul(p,2n),Cell.center(m,d),Big.product_order(m,2n,d),
    Equal.trans(Nat,Nat.mul(p,2n),Nat.double(p),Cell.center(m,d),two(p),Equal.sym(Nat,Cell.center(m,d),Nat.double(p),Grid.doubled(m,d))))

def regular(+even: Bool,+m: Nat,+n: Nat,+d: Nat,margin: Move.Margins(even,Nat.mul(Nat.mul(m,2n),d),Nat.mul(n,2n),d,Nat.mul(1n,d))) ->
    Cell.Cell(even,m,Nat.double(n),d):
  Move.symmetric(even,m,Nat.double(n),d,
    (%center(m,d) : Move.Margins(even,_,Nat.double(n),d,d)
     %two(n) : Move.Margins(even,Nat.mul(Nat.mul(m,2n),d),_,d,d)
     %N.one_mul(d) : Move.Margins(even,Nat.mul(Nat.mul(m,2n),d),Nat.mul(n,2n),d,_)
     margin))

def fine_center(+m: Nat,+d: Nat) -> {Nat.mul(Nat.mul(m,4n),d) == Cell.center(m,Nat.double(d)) : Nat}:
  +x = Nat.mul(2n,d)
  +u = Nat.mul(Nat.mul(m,2n),x)
  +v = Nat.mul(m,Nat.mul(Nat.mul(2n,2n),d))
  +p = Nat.mul(m,Nat.mul(2n,x))
  Equal.trans(Nat,Nat.mul(Nat.mul(m,4n),d),v,Cell.center(m,Nat.double(d)),N.mul_assoc(m,4n,d),
    Equal.trans(Nat,v,p,Cell.center(m,Nat.double(d)),
      Equal.cong(Nat,Nat,t => Nat.mul(m,t),Nat.mul(Nat.mul(2n,2n),d),Nat.mul(2n,x),N.mul_assoc(2n,2n,d)),
      Equal.trans(Nat,p,u,Cell.center(m,Nat.double(d)),
        Equal.sym(Nat,u,p,N.mul_assoc(m,2n,x)),
        (%Equal.sym(Nat,x,Nat.double(d),left_two(d)) : {Nat.mul(Nat.mul(m,2n),_) == Cell.center(m,Nat.double(d)) : Nat}; center(m,Nat.double(d))))))

def power_boundary(+m: Nat,+n: Nat,+d: Nat,margin: Move.Margins(True{},Nat.mul(Nat.mul(m,4n),d),Nat.mul(n,2n),d,Nat.mul(2n,d))) ->
    Boundary.Neighbor(Nat.is_lt(Nat.double(n),Cell.center(m,Nat.double(d))),m,d,Nat.double(n)):
  Move.asymmetric(m,Nat.double(n),d,
    (%fine_center(m,d) : Move.Margins(True{},_,Nat.double(n),d,Nat.double(d))
     %two(n) : Move.Margins(True{},Nat.mul(Nat.mul(m,4n),d),_,d,Nat.double(d))
     %left_two(d) : Move.Margins(True{},Nat.mul(Nat.mul(m,4n),d),Nat.mul(n,2n),d,_)
     margin))
