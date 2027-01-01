import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def range(under: Bool,+a: Nat,+b: Nat,+width: Nat) -> Bool:
  match under:
    case True{}: False{}
    case False{}: Nat.is_le(Nat.sub(a,b),width)

def wrap_large(+a: Nat,+b: Nat,+w: Nat,+cap: Nat,h: N.lt(Nat.add(w,b),cap),hb: N.le(b,cap)) ->
  N.lt(w,Nat.sub(Nat.add(a,cap),b)):
  +top = Nat.add(a,cap)
  +low = N.le_add_left(cap,a)
  +e = N.sub_add_cancel(top,b,N.le_trans(b,cap,top,hb,low))
  N.lt_of_add_lt_add_right(w,Nat.sub(top,b),b,
    (%Equal.sym(Nat,Nat.add(Nat.sub(top,b),b),top,e) : N.lt(Nat.add(w,b),_);
     N.lt_of_lt_of_le(Nat.add(w,b),cap,top,h,low)))

def width(+b: U32,+w: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(U32.to_nat(w),U32.to_nat(b)),cap)) ->
  N.lt(Nat.add(U32.to_nat(w),U32.to_nat(b)),L.pow2(32n)):
  %ec : N.lt(Nat.add(U32.to_nat(w),U32.to_nat(b)),_)
  fit

def compare(under: Bool,+a: U32,+b: U32,+w: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(U32.to_nat(w),U32.to_nat(b)),cap),
  e: {Nat.is_lt(U32.to_nat(a),U32.to_nat(b)) == under : Bool}) ->
  {U32.is_le(U32.sub(a,b),w) == range(under,U32.to_nat(a),U32.to_nat(b),U32.to_nat(w)) : Bool}:
  match under:
    case False{}:
      +x = U32.sub(a,b)
      %Equal.sym(Bool,U32.is_le(x,w),Nat.is_le(U32.to_nat(x),U32.to_nat(w)),L.u32_is_le_nat(x,w)) : {_ == Nat.is_le(Nat.sub(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(w)) : Bool}
      %Equal.sym(Nat,U32.to_nat(x),Nat.sub(U32.to_nat(a),U32.to_nat(b)),L.u32_sub_nat(a,b,N.le_of_not_lt(U32.to_nat(a),U32.to_nat(b),e))) :
        {Nat.is_le(_,U32.to_nat(w)) == Nat.is_le(Nat.sub(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(w)) : Bool}
      {==}
    case True{}:
      +x = U32.sub(a,b)
      +w0 = U32.to_nat(w)
      +n = U32.to_nat(a)
      +m = U32.to_nat(b)
      +e0 = L.u32_sub_wrap(a,b,e)
      +r = Nat.sub(Nat.add(n,L.pow2(32n)),m)
      %Equal.sym(Bool,U32.is_le(x,w),Nat.is_le(U32.to_nat(x),w0),L.u32_is_le_nat(x,w)) : {_ == False{} : Bool}
      %Equal.sym(Nat,U32.to_nat(x),r,e0) : {Nat.is_le(_,w0) == False{} : Bool}
      N.not_le_of_lt(w0,r,wrap_large(n,m,w0,L.pow2(32n),width(b,w,cap,ec,fit),N.le_of_lt(m,L.pow2(32n),L.u32_to_nat_lt(b))))
