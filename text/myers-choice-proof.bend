import Base
import ./myers-cell-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def max_left(+a: Nat,+b: Nat,h: N.le(b,a)) -> {Nat.max(a,b) == a : Nat}:
  N.le_antisymm(Nat.max(a,b),a,F.max_bound(a,b,a,N.le_refl(a),h),N.le_max_left(a,b))

def max_right(+a: Nat,+b: Nat,h: N.le(a,b)) -> {Nat.max(a,b) == b : Nat}:
  N.le_antisymm(Nat.max(a,b),b,F.max_bound(a,b,b,h,N.le_refl(b)),N.le_max_right(a,b))

def chosen(down: Bool,+lo: Nat,+hi: Nat,e: {Nat.is_lt(lo,hi) == down : Bool}) ->
  {R.start(down,lo,hi) == Nat.max(1n+lo,hi) : Nat}:
  match down:
    case True{}: Equal.sym(Nat,Nat.max(1n+lo,hi),hi,max_right(1n+lo,hi,N.succ_le_of_lt(lo,hi,e)))
    case False{}:
      +h = N.le_trans(hi,lo,1n+lo,N.le_of_not_lt(lo,hi,e),N.le_of_lt(lo,1n+lo,N.lt_succ_self(lo)))
      Equal.sym(Nat,Nat.max(1n+lo,hi),1n+lo,max_left(1n+lo,hi,h))

def shift_at(lt: Bool,+n: Nat,+l: Nat,+r: Nat,e: {Nat.is_lt(l,r) == lt : Bool}) ->
  {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,Nat.max(l,r)) : Nat}:
  match lt:
    case True{}:
      +h = N.le_of_lt(l,r,e)
      %Equal.sym(Nat,Nat.max(l,r),r,max_right(l,r,h)) : {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,_) : Nat}
      max_right(Nat.add(n,l),Nat.add(n,r),N.add_le_add_left(l,r,n,h))
    case False{}:
      +h = N.le_of_not_lt(l,r,e)
      %Equal.sym(Nat,Nat.max(l,r),l,max_left(l,r,h)) : {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,_) : Nat}
      max_left(Nat.add(n,l),Nat.add(n,r),N.add_le_add_left(r,l,n,h))

def pick_word(k: Bool,+lo: U32,+hi: U32,inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat}) ->
  {U32.to_nat(Bool.pick(U32,k,hi,U32.add(lo,1))) == R.start(k,U32.to_nat(lo),U32.to_nat(hi)) : Nat}:
  match k:
    case True{}: {==}
    case False{}: inc

def interior(+lo: U32,+hi: U32,+d: U32,+k: U32,
  left: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},right: {U32.is_ne(k,d) == True{} : Bool},
  inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat}) ->
  {U32.to_nat(C.choose(lo,hi,d,k)) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}:
  %Equal.sym(Bool,U32.is_eq(k,U32.sub(0,d)),False{},left) :
    {U32.to_nat(Bool.pick(U32,Bool.or(_,Bool.and(U32.is_ne(k,d),U32.is_lt(lo,hi))),hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  %Equal.sym(Bool,U32.is_ne(k,d),True{},right) :
    {U32.to_nat(Bool.pick(U32,Bool.and(_,U32.is_lt(lo,hi)),hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  %Equal.sym(Bool,U32.is_lt(lo,hi),Nat.is_lt(U32.to_nat(lo),U32.to_nat(hi)),L.u32_is_lt_nat(lo,hi)) :
    {U32.to_nat(Bool.pick(U32,_,hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  +b = Nat.is_lt(U32.to_nat(lo),U32.to_nat(hi))
  Equal.trans(Nat,U32.to_nat(Bool.pick(U32,b,hi,U32.add(lo,1))),R.start(b,U32.to_nat(lo),U32.to_nat(hi)),Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)),
    pick_word(b,lo,hi,inc),chosen(b,U32.to_nat(lo),U32.to_nat(hi),{==}))

def decode(+lo: U32,+hi: U32,+d: U32,+k: U32,+p: Nat,+l: Nat,+r: Nat,
  el: {U32.to_nat(lo) == Nat.add(p,l) : Nat},eh: {U32.to_nat(hi) == Nat.add(1n+p,r) : Nat},
  inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat},
  left: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},right: {U32.is_ne(k,d) == True{} : Bool}) ->
  {U32.to_nat(C.choose(lo,hi,d,k)) == Nat.add(1n+p,Nat.max(l,r)) : Nat}:
  +e = interior(lo,hi,d,k,left,right,inc)
  +z = U32.to_nat(C.choose(lo,hi,d,k))
  %shift_at(Nat.is_lt(l,r),1n+p,l,r,{==}) : {z == _ : Nat}
  %eh : {z == Nat.max(Nat.add(1n+p,l),_) : Nat}
  %el : {z == Nat.max(1n+_,U32.to_nat(hi)) : Nat}
  e
