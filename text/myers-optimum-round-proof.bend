import Base
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as Width
import ./myers-opposite-slot-proof.bend as Slot
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def limit(a: C.Chars(),+b: C.Chars()) -> N.le(I.optimal(a,b),Nat.add(Width.width(a),Width.width(b))):
  match a:
    case Nil{}: N.le_refl(Width.width(b))
    case Con{+x,+xs}:
      N.le_trans(I.optimal(x <> xs,b),1n+I.optimal(xs,b),1n+Nat.add(Width.width(xs),Width.width(b)),I.del_bound(x,xs,b),
        N.succ_le_succ(I.optimal(xs,b),Nat.add(Width.width(xs),Width.width(b)),limit(xs,b)))

type Halves<-n: Nat> is Data:
  Even{k: Nat,eq: {n == Nat.add(k,k) : Nat}}
  Odd{k: Nat,eq: {n == 1n+Nat.add(k,k) : Nat}}

def advance(+n: Nat,h: Halves<n>) -> Halves<1n+1n+n>:
  match h:
    case Even{+k,e}:
      Even{1n+k,Equal.trans(Nat,2n+n,2n+Nat.add(k,k),Nat.add(1n+k,1n+k),
        Equal.cong(Nat,Nat,p => 2n+p,n,Nat.add(k,k),e),
        Equal.cong(Nat,Nat,p => 1n+p,1n+Nat.add(k,k),Nat.add(k,1n+k),Equal.sym(Nat,Nat.add(k,1n+k),1n+Nat.add(k,k),N.add_succ(k,k))))}
    case Odd{+k,e}:
      Odd{1n+k,Equal.trans(Nat,2n+n,3n+Nat.add(k,k),1n+Nat.add(1n+k,1n+k),
        Equal.cong(Nat,Nat,p => 2n+p,n,1n+Nat.add(k,k),e),
        Equal.cong(Nat,Nat,p => 2n+p,1n+Nat.add(k,k),Nat.add(k,1n+k),Equal.sym(Nat,Nat.add(k,1n+k),1n+Nat.add(k,k),N.add_succ(k,k))))}

def halves(n: Nat) -> Halves<n>:
  match n:
    case 0n: Even{0n,{==}}
    case 1n+0n: Odd{0n,{==}}
    case 1n+1n+ +k: advance(k,halves(k))

def smaller(+r: U32,h: {U32.is_ne(r,0) == True{} : Bool}) -> {U32.to_nat(U32.sub(r,1)) == Nat.sub(U32.to_nat(r),1n) : Nat}:
  L.u32_sub_nat(r,1,Slot.nonzero(Nat.is_le(1n,U32.to_nat(r)),r,{==},h))

def not_zero(z: Bool,+r: U32,+k: Nat,e: {U32.is_eq(r,0) == z : Bool},h: {U32.to_nat(r) == 1n+k : Nat}) -> {Bool.not(z) == True{} : Bool}:
  match z:
    case False{}: {==}
    case True{}:
      +zero = L.u32_is_eq_nat(r,0)
      +bad : {Nat.is_eq(1n+k,0n) == True{} : Bool} = (%h : {Nat.is_eq(_,0n) == True{} : Bool}; %zero : {_ == True{} : Bool}; e)
      Empty.absurd({False{} == True{} : Bool},P.ft(bad))


def positive(+r: U32,+k: Nat,e: {U32.to_nat(r) == 1n+k : Nat}) -> {U32.is_ne(r,0) == True{} : Bool}:
  +open = U32.is_eq(r,0)
  not_zero(open,r,k,{==},e)
def prev(+r: U32,+k: Nat,+e: {U32.to_nat(r) == 1n+k : Nat}) -> {U32.to_nat(U32.sub(r,1)) == k : Nat}:
  +n = U32.to_nat(r)
  Equal.trans(Nat,U32.to_nat(U32.sub(r,1)),Nat.sub(n,1n),k,smaller(r,positive(r,k,e)),
    Equal.trans(Nat,Nat.sub(n,1n),Nat.sub(1n+k,1n),k,Equal.cong(Nat,Nat,j => Nat.sub(j,1n),n,1n+k,e),N.add_sub_cancel_left(1n,k)))

def forward_even(+r: U32,+k: Nat,+h: {U32.is_ne(r,0) == True{} : Bool},+fit: N.le(U32.to_nat(r),k)) ->
  N.le(Nat.add(U32.to_nat(r),U32.to_nat(U32.sub(r,1))),Nat.add(k,k)):
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  N.add_le_add(p,q,k,k,fit,N.le_trans(q,p,k,Slot.before(r,Slot.nonzero(Nat.is_le(1n,p),r,{==},h)),fit))

def forward_odd(+r: U32,+k: Nat,h: {U32.is_ne(r,0) == True{} : Bool},+fit: N.le(U32.to_nat(r),1n+k)) ->
  N.le(Nat.add(U32.to_nat(r),U32.to_nat(U32.sub(r,1))),1n+Nat.add(k,k)):
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  +le : N.le(q,k) = (
    %Equal.sym(Nat,q,Nat.sub(p,1n),smaller(r,h)) : N.le(_,k);
    %N.add_sub_cancel_left(1n,k) : N.le(Nat.sub(p,1n),_);
    N.sub_le_sub_right(p,1n+k,fit,1n))
  N.add_le_add(p,q,1n+k,k,fit,le)

def reverse_even(+r: U32,+k: Nat,+fit: N.le(U32.to_nat(r),k)) -> N.le(Nat.add(U32.to_nat(r),U32.to_nat(r)),Nat.add(k,k)):
  N.add_le_add(U32.to_nat(r),U32.to_nat(r),k,k,fit,fit)

def reverse_odd(+r: U32,+k: Nat,fit: N.lt(U32.to_nat(r),1n+k)) -> N.le(Nat.add(U32.to_nat(r),U32.to_nat(r)),1n+Nat.add(k,k)):
  +p = U32.to_nat(r)
  +n = Nat.add(k,k)
  N.le_trans(Nat.add(p,p),n,1n+n,reverse_even(r,k,N.le_of_lt_succ(p,k,fit)),N.le_of_lt(n,1n+n,N.lt_succ_self(n)))
