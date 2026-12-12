import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-edge-check-proof.bend as Check
import ./decimal-cache-narrow-proof.bend as Cell
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-sub-proof.bend as Sub
import ./decimal-whole-shift-proof.bend as Whole
import ./round-remainder-proof.bend as Rem
import ../bytes/append-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+base: Nat,+p: P.Power,+tail: U32) -> Nat:
  Big.value(base,E.endpoint(p,tail))

def center(+base: Nat,+word: Nat,+p: P.Power) -> Nat:
  Nat.mul(W.rank(B.w4(p),word),base)

def zero_at(+a: Nat,+t: U32,+n: Nat,test: {U32.is_zero(t) == True{} : Bool},eq: {n == Nat.add(a,U32.to_nat(t)) : Nat}) -> {a == n : Nat}:
  +x = Nat.add(a,0n)
  +y = Nat.add(a,U32.to_nat(t))
  Equal.trans(Nat,a,x,n,Equal.sym(Nat,x,a,N.add_zero(a)),
    Equal.trans(Nat,x,y,n,Equal.cong(U32,Nat,u => Nat.add(a,U32.to_nat(u)),0,t,Equal.sym(U32,t,0,U.u32_eq_true(t,0,test))),
      Equal.sym(Nat,n,y,eq)))

def positive_at(+a: Nat,+t: U32,+n: Nat,test: {Bool.not(U32.is_zero(t)) == True{} : Bool},eq: {n == Nat.add(a,U32.to_nat(t)) : Nat}) -> N.lt(a,n):
  +r = U32.to_nat(t)
  +z = U32.is_zero(t)
  +u = Nat.is_eq(r,0n)
  +flag = Equal.trans(Bool,Bool.not(z),Bool.not(u),Nat.is_lt(0n,r),
    Equal.cong(Bool,Bool,Bool.not,z,u,L.u32_is_eq_nat(t,0)),Whole.nonzero(r))
  +nz : N.lt(0n,r) = (%flag : {_ == True{} : Bool}; test)
  +lt : N.lt(Nat.add(a,0n),Nat.add(a,r)) = N.add_lt_add_left(0n,r,a,nz)
  %Equal.sym(Nat,n,Nat.add(a,r),eq) : N.lt(a,_)
  %N.add_zero(a) : N.lt(_,Nat.add(a,r))
  lt

def tail_exact(+a: Nat,+l: U32,+h: U32,+lo: Nat,+hi: Nat,+ex: Bool,flag: {ex == True{} : Bool},
    le: {lo == Nat.add(a,U32.to_nat(l)) : Nat},he: {hi == Nat.add(a,U32.to_nat(h)) : Nat},
    test: {U32.is_zero(l) == True{} : Bool} & {U32.is_zero(h) == True{} : Bool}) -> Cell.Tails<ex,a,lo,hi>:
  (lz,hz) = test
  Cell.ExactTails{flag,zero_at(a,l,lo,lz,le),zero_at(a,h,hi,hz,he)}

def tail_case(b: Bool,+ex: Bool,+a: Nat,+l: U32,+h: U32,+lo: Nat,+hi: Nat,
    flag: {ex == b : Bool},le: {lo == Nat.add(a,U32.to_nat(l)) : Nat},he: {hi == Nat.add(a,U32.to_nat(h)) : Nat},
    test: {Bool.pick(Bool,b,Bool.and(U32.is_zero(l),U32.is_zero(h)),Bool.not(U32.is_zero(l))) == True{} : Bool}) -> Cell.Tails<ex,a,lo,hi>:
  match b:
    case True{}: tail_exact(a,l,h,lo,hi,ex,flag,le,he,Check.both(U32.is_zero(l),U32.is_zero(h),test))
    case False{}: Cell.StrictTail{flag,positive_at(a,l,lo,test,le)}

def tails(+base: Nat,+word: Nat,+p: P.Power,+l: U32,+h: U32,+r: B.Radix<base,word>,test: {E.tail_ok(p,l,h) == True{} : Bool}) ->
    Cell.Tails<E.exact(p),center(base,word,p),value(base,p,l),value(base,p,h)>:
  B.Radix{+radix,cap,+square,pos} = r
  tail_case(E.exact(p),E.exact(p),center(base,word,p),B.lo(l),B.lo(h),value(base,p,l),value(base,p,h),{==},
    B.endpoint_rank(base,word,p,l,radix,square),B.endpoint_rank(base,word,p,h,radix,square),test)

def narrowed(+base: Nat,+word: Nat,+p: P.Power,+l: U32,+h: U32,+D: Nat,+C: Nat,
    constants: B.Radix<base,word>,dp: N.lt(0n,D),test: {E.tail_ok(p,l,h) == True{} : Bool},
    enclosure: A.Range<D,Nat.mul(C,base),value(base,p,l),value(base,p,h)>) -> Cell.TableCell<W.rank(B.w4(p),word),D,C,E.exact(p)>:
  B.Radix{+radix,+cap,+square,+bp} = constants
  +w = W.rank(B.w4(p),word)
  +edge = center(base,word,p)
  +lo = value(base,p,l)
  +hi = value(base,p,h)
  +x = U32.to_nat(B.lo(l))
  +y = U32.to_nat(B.lo(h))
  +lfit : N.le(edge,lo) = (%Equal.sym(Nat,lo,Nat.add(edge,x),B.endpoint_rank(base,word,p,l,radix,square)) : N.le(edge,_); N.le_add_right(edge,x))
  +hfit : N.lt(hi,Nat.mul(1n+w,base)) = (%Equal.sym(Nat,hi,Nat.add(edge,y),B.endpoint_rank(base,word,p,h,radix,square)) : N.lt(_,Nat.mul(1n+w,base));
    Rem.rem_lt(base,w,y,1n+w,N.lt_succ_self(w),Sub.low_at(h,base,radix)))
  Cell.at(w,base,D,C,lo,hi,E.exact(p),bp,dp,lfit,hfit,enclosure,tails(base,word,p,l,h,B.Radix{radix,cap,square,bp},test))
