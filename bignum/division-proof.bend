import Base
import ./bigint.bend as Big
import ./magnitude-proof.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

def missing(m: Maybe<&1,Big.BigInt & Big.BigInt>) -> Bool:
  match m:
    case None{}: True{}
    case Some{x}: False{}

def zero_guard(+a: Big.BigInt,+b: Big.BigInt) -> {missing(Big.BigInt.divmod(a,b)) == Big.BigInt.is_zero(b) : Bool}:
  match a b:
    case Big.BigInt{sa,x} Big.BigInt{sb,Nil{}}: {==}
    case Big.BigInt{sa,x} Big.BigInt{sb,Con{h,t}}: {==}

def Signed(neg: Bool,x: Big.BigInt) -> Data:
  match x:
    case Big.BigInt{s,Nil{}}: {s == False{} : Bool}
    case Big.BigInt{s,Con{h,t}}: {s == neg : Bool}

def signs(sa: Bool,sb: Bool,r: Maybe<&1,Big.BigInt & Big.BigInt>) -> Data:
  match r:
    case None{}: Unit
    case Some{(q,r)}: +Sigma<Signed(Bool.xor(sa,sb),q),_ => Signed(sa,r)>

def mk(neg: Bool,m: List<&2,U32>) -> Signed(neg,Big.BigInt.mk(neg,m)):
  match m:
    case Nil{}: {==}
    case Con{h,t}: {==}

def fin(+sa: Bool,+sb: Bool,r: List<&2,U32> & List<&2,U32>) -> signs(sa,sb,Some{Big.BigInt.divmod.fin(sa,sb,r)}):
  (q,r) = r
  (mk(Bool.xor(sa,sb),q),mk(sa,r))

def sign(+sa: Bool,+sb: Bool,x: List<&2,U32>,y: List<&2,U32>) ->
  signs(sa,sb,Big.BigInt.divmod(Big.BigInt{sa,x},Big.BigInt{sb,y})):
  match y:
    case Nil{}: Unit{}
    case Con{h,t}: fin(sa,sb,Big.Mag.divmod(x,h <> t))

def numeric.guard(+a: Big.BigInt,+b: Big.BigInt,+base: Nat,positive: N.lt(0n,base),b_valid: M.Canonical(b)) ->
  {missing(Big.BigInt.divmod(a,b)) == Nat.is_eq(M.magnitude(base,b),0n) : Bool}:
  Equal.trans(Bool,missing(Big.BigInt.divmod(a,b)),Big.BigInt.is_zero(b),Nat.is_eq(M.magnitude(base,b),0n),
    zero_guard(a,b),M.numeric.zero(base,b,positive,b_valid))
