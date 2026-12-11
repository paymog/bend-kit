import Base
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def restore(+x: U32,+y: U32,+z: U32,e: {U32.add(x,z) == y : U32}) -> {U32.sub(y,z) == x : U32}:
  %e : {U32.sub(_,z) == x : U32}
  W.u32_add_sub(x,z)

def bias_sum(+off: U32,+d: U32,+i: U32) -> {U32.add(U32.add(off,U32.sub(d,i)),i) == U32.add(off,d) : U32}:
  +k = U32.sub(d,i)
  %Equal.sym(U32,U32.add(U32.add(off,k),i),U32.add(off,U32.add(k,i)),W.u32_assoc(off,k,i)) : {_ == U32.add(off,d) : U32}
  Equal.cong(U32,U32,j => U32.add(off,j),U32.add(k,i),d,W.u32_sub_add(d,i))

def bias(+off: U32,+d: U32,+i: U32) -> {U32.add(off,U32.sub(d,i)) == U32.sub(U32.add(off,d),i) : U32}:
  +a = U32.add(off,U32.sub(d,i))
  +b = U32.add(off,d)
  Equal.sym(U32,U32.sub(b,i),a,restore(a,b,i,bias_sum(off,d,i)))

def shift(+d: U32,+i: U32,+p: U32) -> {U32.sub(U32.add(d,p),U32.sub(d,i)) == U32.add(i,p) : U32}:
  +k = U32.sub(d,i)
  +a = U32.add(i,p)
  +b = U32.add(d,p)
  restore(a,b,k,(%Equal.sym(U32,U32.add(a,k),U32.add(k,a),U32.add_comm(a,k)) : {_ == b : U32};
    %W.u32_assoc(k,i,p) : {_ == b : U32};
    Equal.cong(U32,U32,j => U32.add(j,p),U32.add(k,i),d,W.u32_sub_add(d,i))))

def axis(+d: U32,p: Nat) -> U32: U32.add(d,U32.from_nat(p))

def axis_step(+d: U32,+p: Nat) -> {U32.add(axis(d,p),1) == axis(d,1n+p) : U32}:
  +w = U32.from_nat(p)
  %L.u32_add_one(w) : {U32.add(U32.add(d,w),1) == U32.add(d,_) : U32}
  W.u32_assoc(d,w,1)

def axis_shift(+d: U32,+p: Nat) -> {U32.add(axis(d,p),1) == axis(U32.add(d,1),p) : U32}:
  +w = U32.from_nat(p)
  %Equal.sym(U32,U32.add(U32.add(d,w),1),U32.add(d,U32.add(w,1)),W.u32_assoc(d,w,1)) : {_ == U32.add(U32.add(d,1),w) : U32}
  %U32.add_comm(1,w) : {U32.add(d,_) == U32.add(U32.add(d,1),w) : U32}
  Equal.sym(U32,U32.add(U32.add(d,1),w),U32.add(d,U32.add(1,w)),W.u32_assoc(d,1,w))

def axis_pair(+d: U32,+i: U32,+p: Nat) -> {U32.sub(axis(d,p),U32.sub(d,i)) == axis(i,p) : U32}:
  shift(d,i,U32.from_nat(p))

def axis_value(+d: U32,+p: Nat,+n: Nat,+cap: Nat,+e: {U32.to_nat(d) == n : Nat},ec: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(n,p),cap)) ->
  {U32.to_nat(axis(d,p)) == Nat.add(n,p) : Nat}:
  +w = U32.from_nat(p)
  +bound : N.lt(Nat.add(n,p),L.pow2(32n)) = (%ec : N.lt(Nat.add(n,p),_); fit)
  +ep = L.u32_to_from_nat(p,N.lt_of_le_of_lt(p,Nat.add(n,p),L.pow2(32n),N.le_add_left(p,n),bound))
  %e : {U32.to_nat(axis(d,p)) == Nat.add(_,p) : Nat}
  %ep : {U32.to_nat(axis(d,p)) == Nat.add(U32.to_nat(d),_) : Nat}
  L.u32_add_nat(d,w,(%Equal.sym(Nat,U32.to_nat(d),n,e) : N.lt(Nat.add(_,U32.to_nat(w)),L.pow2(32n));
    %Equal.sym(Nat,U32.to_nat(w),p,ep) : N.lt(Nat.add(n,_),L.pow2(32n)); bound))
