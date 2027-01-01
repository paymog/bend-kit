import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./layout-proof.bend as G
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def remainder(+len: U32) -> {U32.to_nat(U32.and(len,3)) == Nat.mod(U32.to_nat(len),4n) : Nat}:
  +q = U32.to_nat(U32.shrn(len,2n))
  +r = U32.to_nat(U32.and(len,3))
  +a = U32.to_nat(len)
  +e = Equal.cong(Nat,Nat,x => Nat.add(x,r),Nat.mul(q,4n),Nat.mul(4n,q),N.mul_comm(q,4n))
  L.mod_unique(q,r,a,4n,G.bound2(len),Equal.trans(Nat,Nat.add(Nat.mul(q,4n),r),Nat.add(Nat.mul(4n,q),r),a,e,
    Equal.sym(Nat,a,Nat.add(Nat.mul(4n,q),r),G.split2(len))))

def aligned(+len: U32) -> {U32.is_eq(U32.and(len,3),0) == Nat.is_eq(Nat.mod(U32.to_nat(len),4n),0n) : Bool}:
  %remainder(len) : {U32.is_eq(U32.and(len,3),0) == Nat.is_eq(_,0n) : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(U32.and(len,3),0),Nat.cmp(U32.to_nat(U32.and(len,3)),0n),L.u32_cmp_nat(U32.and(len,3),0))

def accepts(~f: U32 -> F32,ok: Bool,+len: U32,buf: Array<U32>) -> {Laws.present(A.from_bytes.if(~f,ok,len,buf)) == ok : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def model(~f: U32 -> F32,+len: U32,buf: Array<U32>) -> {Laws.present(A.from_bytes.if(~f,U32.is_eq(U32.and(len,3),0),len,buf)) == Nat.is_eq(Nat.mod(U32.to_nat(len),4n),0n) : Bool}:
  Equal.trans(Bool,Laws.present(A.from_bytes.if(~f,U32.is_eq(U32.and(len,3),0),len,buf)),U32.is_eq(U32.and(len,3),0),
    Nat.is_eq(Nat.mod(U32.to_nat(len),4n),0n),accepts(~f,U32.is_eq(U32.and(len,3),0),len,buf),aligned(len))
