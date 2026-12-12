import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-scale-proof.bend as Scale
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def folded(+p: Nat,+q: Nat,+x: Nat,+y: Nat,+r: Nat,+t: Nat,+n: Nat,
    first: {W.push(p,y,r) == n : Nat},second: {W.push(q,x,t) == y : Nat}) ->
    {W.push(Nat.mul(q,p),x,W.push(p,t,r)) == n : Nat}:
  +a = Nat.mul(x,q)
  +b = Nat.mul(a,p)
  +c = Nat.mul(t,p)
  %Equal.sym(Nat,Nat.mul(x,Nat.mul(q,p)),b,Equal.sym(Nat,b,Nat.mul(x,Nat.mul(q,p)),N.mul_assoc(x,q,p))) :
    {Nat.add(_,Nat.add(c,r)) == n : Nat}
  %N.add_assoc(b,c,r) : {_ == n : Nat}
  %N.add_mul(a,t,p) : {Nat.add(_,r) == n : Nat}
  %Equal.sym(Nat,Nat.add(a,t),y,second) : {Nat.add(Nat.mul(_,p),r) == n : Nat}
  first

def positive(t: Nat,r: Nat,+p: Nat,pos: N.lt(0n,p)) ->
    {Bool.or(Nat.is_lt(0n,r),Nat.is_lt(0n,t)) == Nat.is_lt(0n,W.push(p,t,r)) : Bool}:
  match t r:
    case 0n 0n:
      %Equal.sym(Nat,Nat.mul(0n,p),0n,N.zero_mul(p)) : {False{} == Nat.is_lt(0n,Nat.add(_,0n)) : Bool}
      {==}
    case 0n 1n+ +x:
      Equal.sym(Bool,Nat.is_lt(0n,W.push(p,0n,1n+x)),True{},
        N.lt_of_lt_of_le(0n,1n+x,W.push(p,0n,1n+x),{==},N.le_add_left(1n+x,Nat.mul(0n,p))))
    case 1n+ +y 0n:
      Equal.sym(Bool,Nat.is_lt(0n,W.push(p,1n+y,0n)),True{},Scale.small_product(1n+y,p,0n,{==},pos))
    case 1n+ +y 1n+ +x:
      Equal.sym(Bool,Nat.is_lt(0n,W.push(p,1n+y,1n+x)),True{},Scale.small_product(1n+y,p,1n+x,{==},pos))

def compose_at(+base: Nat,+n: Nat,+p: Nat,+q: Nat,+u: F.W4,+v: F.W4,+a: Bool,+b: Bool,
    pos: N.lt(0n,p),first: Restore.Restored(base,n,p,(u,a)),second: Restore.Restored(base,W.rank(u,base),q,(v,b))) ->
    Restore.Restored(base,n,Nat.mul(q,p),(v,Bool.or(a,b))):
  (+r,(r_value,r_fit,r_bad)) = first
  (+t,(t_value,t_fit,t_bad)) = second
  (W.push(p,t,r),(folded(p,q,W.rank(v,base),W.rank(u,base),r,t,n,r_value,t_value),
    Rem.rem_lt(p,t,r,q,t_fit,r_fit),
    (%Equal.sym(Bool,a,Nat.is_lt(0n,r),r_bad) : {Bool.or(_,b) == Nat.is_lt(0n,W.push(p,t,r)) : Bool}
     %Equal.sym(Bool,b,Nat.is_lt(0n,t),t_bad) : {Bool.or(Nat.is_lt(0n,r),_) == Nat.is_lt(0n,W.push(p,t,r)) : Bool}
     positive(t,r,p,pos))))

def keeping(+lost: Bool,out: F.W4 & Bool) -> F.W4 & Bool:
  (w,more) = out
  (w,Bool.or(lost,more))

def keep_zero(lost: Bool,+w: F.W4) -> {(w,lost) == keeping(lost,(w,False{})) : F.W4 & Bool}:
  match lost:
    case True{}: {==}
    case False{}: {==}

def keep_active(+k: Nat,+j: Nat,w: F.W4,+lost: Bool) ->
    {F.W4.shr.bits.go(k,j,w,lost) == keeping(lost,F.W4.shr.bits.go(k,j,w,False{})) : F.W4 & Bool}:
  match w:
    case F.W4{a,b,c,d}: {==}

def bits_case(z: Bool,+n: U32,+w: F.W4,+lost: Bool) ->
    {F.W4.shr.bits.z(z,n,w,lost) == keeping(lost,F.W4.shr.bits.z(z,n,w,False{})) : F.W4 & Bool}:
  match z:
    case True{}: keep_zero(lost,w)
    case False{}: keep_active(U32.to_nat(n),U32.to_nat(U32.sub(32,n)),w,lost)

def after_bits(+n: U32,+w: F.W4,+lost: Bool,r: F.W4 & Bool,
    eq: {F.W4.shr.bits(n,w,False{}) == r : F.W4 & Bool}) -> {F.W4.shr.bits(n,w,lost) == keeping(lost,r) : F.W4 & Bool}:
  %eq : {F.W4.shr.bits(n,w,lost) == keeping(lost,_) : F.W4 & Bool}
  bits_case(U32.is_zero(n),n,w,lost)
