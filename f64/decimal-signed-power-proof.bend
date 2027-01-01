import Base
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-bounds-proof.bend as Bounds
import ./decimal-estimate-envelope-proof.bend as Envelope
import ./decimal-log-bound-proof.bend as Log
import ./decimal-positive-cut-proof.bend as Power
import ./decimal-power-comparison-proof.bend as Cross
import ./decimal-fix-proof.bend as Fix
import ../bits/field-proof.bend as Field
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-retained-proof.bend as Order

def term(+b: Nat,+d: Nat) -> Nat: Nat.mul(L.pow2(b),Nat.pow(10n,d))

def term_add(+b: Nat,+d: Nat,+u: Nat,+v: Nat) -> {term(Nat.add(b,u),Nat.add(d,v)) == Nat.mul(term(b,d),term(u,v)) : Nat}:
  %Equal.sym(Nat,L.pow2(Nat.add(b,u)),Nat.mul(L.pow2(b),L.pow2(u)),Field.pow2_add(b,u)) : {Nat.mul(_,Nat.pow(10n,Nat.add(d,v))) == Nat.mul(term(b,d),term(u,v)) : Nat}
  %Equal.sym(Nat,Nat.pow(10n,Nat.add(d,v)),Nat.mul(Nat.pow(10n,d),Nat.pow(10n,v)),Log.add_pow(d,v,10n)) :
    {Nat.mul(Nat.mul(L.pow2(b),L.pow2(u)),_) == Nat.mul(term(b,d),term(u,v)) : Nat}
  Equal.sym(Nat,Nat.mul(term(b,d),term(u,v)),Nat.mul(Nat.mul(L.pow2(b),L.pow2(u)),Nat.mul(Nat.pow(10n,d),Nat.pow(10n,v))),
    Bounds.product(L.pow2(b),L.pow2(u),Nat.pow(10n,d),Nat.pow(10n,v)))

def attach(+l: Nat,+r: Nat,+a: Nat,+b: Nat,+u: Nat,+v: Nat,+b1: Nat,+b2: Nat,+d1: Nat,+d2: Nat,
    bl: {Nat.add(l,u) == b1 : Nat},br: {Nat.add(r,u) == b2 : Nat},dl: {Nat.add(a,v) == d1 : Nat},dr: {Nat.add(b,v) == d2 : Nat},
    order: N.le(term(l,a),term(r,b))) -> N.le(term(b1,d1),term(b2,d2)):
  +c = term(u,v)
  %bl : N.le(term(_,d1),term(b2,d2))
  %br : N.le(term(Nat.add(l,u),d1),term(_,d2))
  %dl : N.le(term(Nat.add(l,u),_),term(Nat.add(r,u),d2))
  %dr : N.le(term(Nat.add(l,u),Nat.add(a,v)),term(Nat.add(r,u),_))
  %Equal.sym(Nat,term(Nat.add(l,u),Nat.add(a,v)),Nat.mul(term(l,a),c),term_add(l,a,u,v)) : N.le(_,term(Nat.add(r,u),Nat.add(b,v)))
  %Equal.sym(Nat,term(Nat.add(r,u),Nat.add(b,v)),Nat.mul(term(r,b),c),term_add(r,b,u,v)) : N.le(Nat.mul(term(l,a),c),_)
  N.mul_le_mul_right(term(l,a),term(r,b),c,order)

def exponents(+u: Nat,+v: Nat,+x: Nat,+y: Nat,+p: Nat,+q: Nat,+a: Nat,+b: Nat,
    left: {Nat.add(x,u) == a : Nat},right: {Nat.add(y,v) == b : Nat},
    h: N.le(Nat.add(Nat.mul(a,p),Nat.mul(v,q)),Nat.add(Nat.mul(u,p),Nat.mul(b,q)))) -> N.le(Nat.mul(x,p),Nat.mul(y,q)):
  +xl = Nat.mul(x,p)
  +yl = Nat.mul(y,q)
  +ul = Nat.mul(u,p)
  +vl = Nat.mul(v,q)
  +pad = Nat.add(ul,vl)
  +l = Nat.add(xl,pad)
  +r = Nat.add(yl,pad)
  +ek = Balance.sum_swap(ul,yl,vl)
  +l1 : {l == Nat.add(Nat.mul(a,p),vl) : Nat} = (
    %left : {l == Nat.add(Nat.mul(_,p),vl) : Nat};
    %Equal.sym(Nat,Nat.mul(Nat.add(x,u),p),Nat.add(xl,ul),N.add_mul(x,u,p)) : {l == Nat.add(_,vl) : Nat};
    Equal.sym(Nat,Nat.add(Nat.add(xl,ul),vl),l,N.add_assoc(xl,ul,vl)))
  +r1 : {r == Nat.add(ul,Nat.mul(b,q)) : Nat} = (
    %right : {r == Nat.add(ul,Nat.mul(_,q)) : Nat};
    %Equal.sym(Nat,Nat.mul(Nat.add(y,v),q),Nat.add(yl,vl),N.add_mul(y,v,q)) : {r == Nat.add(ul,_) : Nat};
    Equal.trans(Nat,r,Nat.add(Nat.add(ul,vl),yl),Nat.add(ul,Nat.add(yl,vl)),N.add_comm(yl,pad),
      Equal.trans(Nat,Nat.add(Nat.add(ul,vl),yl),Nat.add(Nat.add(ul,yl),vl),Nat.add(ul,Nat.add(yl,vl)),Equal.sym(Nat,Nat.add(Nat.add(ul,yl),vl),Nat.add(Nat.add(ul,vl),yl),ek),N.add_assoc(ul,yl,vl))))
  Envelope.cancel(xl,yl,1n,pad,{==},
    (%Equal.sym(Nat,Nat.mul(xl,1n),xl,N.mul_one(xl)) : N.le(Nat.add(_,pad),Nat.add(Nat.mul(yl,1n),pad));
     %Equal.sym(Nat,Nat.mul(yl,1n),yl,N.mul_one(yl)) : N.le(l,Nat.add(_,pad));
     %Equal.sym(Nat,l,Nat.add(Nat.mul(a,p),vl),l1) : N.le(_,r);
     %Equal.sym(Nat,r,Nat.add(ul,Nat.mul(b,q)),r1) : N.le(Nat.add(Nat.mul(a,p),vl),_); h))

def binary_dominates(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,
    +bin: N.le(b,a),+dec: N.le(c,d),fit: N.le(Nat.add(Nat.mul(a,16n),Nat.mul(c,53n)),Nat.add(Nat.mul(b,16n),Nat.mul(d,53n)))) -> N.le(term(a,c),term(b,d)):
  +x = Nat.sub(a,b)
  +y = Nat.sub(d,c)
  +ba = N.sub_add_cancel(a,b,bin)
  +dd = N.sub_add_cancel(d,c,dec)
  +test = exponents(b,c,x,y,16n,53n,a,d,ba,dd,fit)
  +le = Cross.hi(x,y,base,cap,radix,(%N.mul_comm(y,53n) : N.le(Nat.mul(x,16n),_); test))
  +pure : N.le(term(x,0n),term(0n,y)) = (%Equal.sym(Nat,term(x,0n),L.pow2(x),N.mul_one(L.pow2(x))) : N.le(_,term(0n,y)); %Equal.sym(Nat,term(0n,y),Nat.pow(10n,y),N.one_mul(Nat.pow(10n,y))) : N.le(L.pow2(x),_); le)
  attach(x,0n,0n,y,b,c,a,b,c,d,ba,{==},{==},dd,pure)

def decimal_dominates(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+bin: N.le(a,b),+dec: N.le(d,c),
    fit: N.le(Nat.add(Nat.mul(c,10n),Nat.mul(a,3n)),Nat.add(Nat.mul(d,10n),Nat.mul(b,3n)))) -> N.le(term(a,c),term(b,d)):
  +x = Nat.sub(c,d)
  +y = Nat.sub(b,a)
  +dc = N.sub_add_cancel(c,d,dec)
  +bb = N.sub_add_cancel(b,a,bin)
  +raw = exponents(d,a,x,y,10n,3n,c,b,dc,bb,fit)
  +need : N.le(Nat.mul(x,10n),Nat.mul(3n,y)) = (%N.mul_comm(y,3n) : N.le(Nat.mul(x,10n),_); raw)
  +le = Cross.lo(x,y,need)
  +pure : N.le(term(0n,x),term(y,0n)) = (%Equal.sym(Nat,term(0n,x),Nat.pow(10n,x),N.one_mul(Nat.pow(10n,x))) : N.le(_,term(y,0n)); %Equal.sym(Nat,term(y,0n),L.pow2(y),N.mul_one(L.pow2(y))) : N.le(Nat.pow(10n,x),_); le)
  attach(0n,y,x,0n,a,d,a,b,c,d,{==},bb,dc,{==},pure)

def checked(binary: Bool,decimal: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>,
    eb: {Cmp.is_lt(Nat.cmp(b,a)) == binary : Bool},ed: {Cmp.is_lt(Nat.cmp(d,c)) == decimal : Bool},
    wide: N.le(Nat.add(Nat.mul(a,16n),Nat.mul(c,53n)),Nat.add(Nat.mul(b,16n),Nat.mul(d,53n))),
    narrow: N.le(Nat.add(Nat.mul(c,10n),Nat.mul(a,3n)),Nat.add(Nat.mul(d,10n),Nat.mul(b,3n)))) -> N.le(term(a,c),term(b,d)):
  match binary decimal:
    case False{} False{}:
      +x = L.pow2(a)
      +y = L.pow2(b)
      +v = Nat.pow(10n,c)
      +w = Nat.pow(10n,d)
      +binary_le : N.le(x,y) = (%Cross.binary(a) : N.le(_,y); %Cross.binary(b) : N.le(Nat.pow(2n,a),_); Power.power_mono(a,b,2n,{==},N.le_of_not_lt(b,a,eb)))
      N.le_trans(Nat.mul(x,v),Nat.mul(y,v),Nat.mul(y,w),N.mul_le_mul_right(x,y,v,binary_le),
        N.mul_le_mul_left(v,w,y,Power.power_mono(c,d,10n,{==},N.le_of_not_lt(d,c,ed))))
    case True{} False{}:
      binary_dominates(a,b,c,d,base,cap,radix,N.le_of_lt(b,a,eb),N.le_of_not_lt(d,c,ed),wide)
    case False{} True{}:
      decimal_dominates(a,b,c,d,N.le_of_not_lt(b,a,eb),N.le_of_lt(d,c,ed),narrow)
    case True{} True{}:
      +ax = Nat.mul(a,16n)
      +bx = Nat.mul(b,16n)
      +cy = Nat.mul(c,53n)
      +dy = Nat.mul(d,53n)
      +l = Nat.add(ax,cy)
      +r = Nat.add(bx,dy)
      +mid = Nat.add(ax,dy)
      +gt = N.lt_trans(r,mid,l,N.add_lt_add_right(bx,ax,dy,Order.scale_strict(b,a,16n,{==},eb)),
        N.add_lt_add_left(dy,cy,ax,Order.scale_strict(d,c,53n,{==},ed)))
      Empty.absurd(N.le(term(a,c),term(b,d)),Trunc.false_true(Equal.trans(Bool,False{},Cmp.is_lt(Nat.cmp(r,l)),True{},
        Equal.sym(Bool,Cmp.is_lt(Nat.cmp(r,l)),False{},N.not_lt_of_le(l,r,wide)),gt)))

def compare(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>,
    wide: N.le(Nat.add(Nat.mul(a,16n),Nat.mul(c,53n)),Nat.add(Nat.mul(b,16n),Nat.mul(d,53n))),
    narrow: N.le(Nat.add(Nat.mul(c,10n),Nat.mul(a,3n)),Nat.add(Nat.mul(d,10n),Nat.mul(b,3n)))) -> N.le(term(a,c),term(b,d)):
  checked(Cmp.is_lt(Nat.cmp(b,a)),Cmp.is_lt(Nat.cmp(d,c)),a,b,c,d,base,cap,radix,{==},{==},wide,narrow)
