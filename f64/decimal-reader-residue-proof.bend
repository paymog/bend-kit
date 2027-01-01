import Base
import ./decimal-reader-grid-proof.bend as Grid
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def union(h: Nat,r: Nat,+d: Nat,pos: N.lt(0n,d)) ->
    {Bool.or(Nat.is_lt(0n,r),Nat.is_lt(0n,h)) == Nat.is_lt(0n,Nat.add(Nat.mul(h,d),r)) : Bool}:
  match h r:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+ +j 0n:
      %N.add_zero_sym(Nat.mul(1n+j,d)) : {True{} == Nat.is_lt(0n,_) : Bool}
      Equal.sym(Bool,Nat.is_lt(0n,Nat.mul(1n+j,d)),True{},Grid.mul_pos(1n+j,d,{==},pos))
    case 1n+ +j 1n+ +k:
      +t = Nat.mul(1n+j,d)
      +r : Nat = 1n+k
      Equal.sym(Bool,Nat.is_lt(0n,Nat.add(t,r)),True{},N.lt_of_lt_of_le(0n,r,Nat.add(t,r),{==},N.le_add_left(r,t)))

def group(+q: Nat,+z: Nat,+h: Nat,+d: Nat,+r: Nat) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(q,z),h),d),r) == Nat.add(Nat.mul(q,Nat.mul(z,d)),Nat.add(Nat.mul(h,d),r)) : Nat}:
  +p = Nat.mul(q,z)
  +a = Nat.mul(p,d)
  +b = Nat.mul(h,d)
  %Equal.sym(Nat,Nat.mul(Nat.add(p,h),d),Nat.add(a,b),N.add_mul(p,h,d)) : {Nat.add(_,r) == Nat.add(Nat.mul(q,Nat.mul(z,d)),Nat.add(b,r)) : Nat}
  %Equal.sym(Nat,a,Nat.mul(q,Nat.mul(z,d)),N.mul_assoc(q,z,d)) : {Nat.add(Nat.add(_,b),r) == Nat.add(Nat.mul(q,Nat.mul(z,d)),Nat.add(b,r)) : Nat}
  N.add_assoc(Nat.mul(q,Nat.mul(z,d)),b,r)

type Shift<-q: Nat,-n: Nat,-z: Nat,-d: Nat,-r: Nat,-sticky: Bool,-lost: Bool> is Data:
  Shift{rem: Nat,rank: {Nat.add(Nat.mul(q,Nat.mul(z,d)),rem) == Nat.add(Nat.mul(n,d),r) : Nat},
    fit: N.lt(rem,Nat.mul(z,d)),loss: {Bool.or(sticky,lost) == Nat.is_lt(0n,rem) : Bool}}

def shifted(+q: Nat,+n: Nat,+z: Nat,+d: Nat,+r: Nat,+discarded: Nat,+sticky: Bool,+lost: Bool,
    rank: {Nat.add(Nat.mul(q,z),discarded) == n : Nat},h_fit: N.lt(discarded,z),r_fit: N.lt(r,d),+dp: N.lt(0n,d),
    h_loss: {lost == Nat.is_lt(0n,discarded) : Bool},r_loss: {sticky == Nat.is_lt(0n,r) : Bool}) -> Shift<q,n,z,d,r,sticky,lost>:
  +rem = Nat.add(Nat.mul(discarded,d),r)
  +amount = Nat.add(Nat.mul(Nat.add(Nat.mul(q,z),discarded),d),r)
  +left = Nat.add(Nat.mul(q,Nat.mul(z,d)),rem)
  +right = Nat.add(Nat.mul(n,d),r)
  Shift{rem,Equal.trans(Nat,left,amount,right,Equal.sym(Nat,amount,left,group(q,z,discarded,d,r)),
    Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(t,d),r),Nat.add(Nat.mul(q,z),discarded),n,rank)),
    Rem.rem_lt(d,discarded,r,z,h_fit,r_fit),
    (%Equal.sym(Bool,sticky,Nat.is_lt(0n,r),r_loss) : {Bool.or(_,lost) == Nat.is_lt(0n,rem) : Bool}
     %Equal.sym(Bool,lost,Nat.is_lt(0n,discarded),h_loss) : {Bool.or(Nat.is_lt(0n,r),_) == Nat.is_lt(0n,rem) : Bool}
     union(discarded,r,d,dp))}
