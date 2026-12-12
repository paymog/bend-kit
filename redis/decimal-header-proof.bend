import Base
import ./decimal-div10-proof.bend as D
import ./decimal-step-proof.bend as Step
import ./decimal-string-proof.bend as S
import ./decimal-width-proof.bend as Width
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def remaining(f: Nat,+w: U32) -> U32:
  match f:
    case 0n: w
    case 1n+p: remaining(p,U32.div(w,10))

def reflect(f: Nat,+w: U32) -> {S.shrink(f,U32.to_nat(w)) == U32.to_nat(remaining(f,w)) : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +p:
      %Step.div_exact(w) : {S.shrink(p,_) == U32.to_nat(remaining(p,U32.div(w,10))) : Nat}
      reflect(p,U32.div(w,10))

def max_zero() -> {remaining(10n,2147483648) == 0 : U32}:
  {==}

def enough(+w: U32,+top: Nat,eq: {U32.to_nat(2147483648) == top : Nat},small: N.le(U32.to_nat(w),top)) -> {S.shrink(10n,U32.to_nat(w)) == 0n : Nat}:
  Width.enough(10n,U32.to_nat(w),top,small,
    (%eq : {S.shrink(10n,_) == 0n : Nat}
      Equal.trans(Nat,S.shrink(10n,U32.to_nat(2147483648)),U32.to_nat(remaining(10n,2147483648)),0n,
        reflect(10n,2147483648),Equal.cong(U32,Nat,U32.to_nat,remaining(10n,2147483648),0,max_zero()))))

def zero(+w: U32,z: {U32.is_zero(w) == True{} : Bool}) -> {U32.to_nat(w) == 0n : Nat}:
  N.eq_of_is_eq(U32.to_nat(w),0n,(%L.u32_is_eq_nat(w,0) : {_ == True{} : Bool}; z))

def step(z: Bool,+p: Nat,+w: U32,+s: String,+end: Nat,e: {U32.is_zero(w) == z : Bool},tail: S.Chain(s,U32.to_nat(w),end),
    rest: S.Chain(U32.show.go(p,U32.div(w,10),SCon{Chr{U32.add(48,U32.mod(w,10))},s}),0n,end)) -> S.Chain(U32.show.fin(p,s,w,z),0n,end):
  match z:
    case True{}: S.skip(s,U32.to_nat(w),end,zero(w,e),tail)
    case False{}: rest

def show_go(f: Nat,+w: U32,+s: String,+end: Nat,
    sufficient: {S.shrink(f,U32.to_nat(w)) == 0n : Nat},+tail: S.Chain(s,U32.to_nat(w),end)) -> S.Chain(U32.show.go(f,w,s),0n,end):
  match f:
    case 0n: S.skip(s,U32.to_nat(w),end,sufficient,tail)
    case 1n+ +p:
      +x = U32.to_nat(w)
      +q = Step.Qty(w)
      +r = U32.mod(w,10)
      +d : D.divided(x,q,U32.to_nat(r)) = Step.divide(w)
      +small = Step.rem_small(w)
      +acc : String = SCon{Chr{U32.add(48,r)},s}
      step(U32.is_zero(w),p,w,s,end,{==},tail,
        show_go(p,U32.div(w,10),acc,end,S.enough_rest(p,x,q,U32.to_nat(r),d,small,sufficient),S.prepend(s,x,q,r,end,d,small,tail)))

def show(z: Bool,+w: U32,e: {U32.is_zero(w) == z : Bool},fuel: {S.shrink(10n,U32.to_nat(w)) == 0n : Nat}) -> S.Chain(U32.show.if(w,z),0n,U32.to_nat(w)):
  match z:
    case True{}:
      (0,{==},{==},Equal.sym(Nat,U32.to_nat(w),0n,zero(w,e)))
    case False{}: show_go(10n,w,"",U32.to_nat(w),fuel,{==})

def length_step(z: Bool,+p: Nat,+w: U32,+s: String,
    more: N.le(String.length(U32.show.go(p,U32.div(w,10),SCon{Chr{U32.add(48,U32.mod(w,10))},s})),Nat.add(p,1n+String.length(s)))) ->
    N.le(String.length(U32.show.fin(p,s,w,z)),1n+Nat.add(p,String.length(s))):
  match z:
    case True{}: N.le_add_left(String.length(s),1n+p)
    case False{}: %N.add_succ(p,String.length(s)) : N.le(String.length(U32.show.fin(p,s,w,False{})),_); more

def length_go(f: Nat,+w: U32,+s: String) -> N.le(String.length(U32.show.go(f,w,s)),Nat.add(f,String.length(s))):
  match f:
    case 0n: N.le_refl(String.length(s))
    case 1n+ +p:
      +acc : String = SCon{Chr{U32.add(48,U32.mod(w,10))},s}
      length_step(U32.is_zero(w),p,w,s,length_go(p,U32.div(w,10),acc))

def length(z: Bool,+w: U32) -> N.le(String.length(U32.show.if(w,z)),10n):
  match z:
    case True{}: {==}
    case False{}: length_go(10n,w,"")
