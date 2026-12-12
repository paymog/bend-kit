import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-restoring-proof.bend as Restore
import ./decimal-reader-align-proof.bend as Align
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def not_gt_at(c: Cmp,+a: Nat,+b: Nat,eq: {Nat.cmp(a,b) == c : Cmp},le: N.le(a,b)) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Empty.absurd({True{} == False{} : Bool},T.false_true(
      (%eq : {Cmp.is_le(_) == True{} : Bool}; le)))

def not_gt(+a: U32,+b: U32,le: N.le(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_gt(a,b) == False{} : Bool}:
  %Equal.sym(Cmp,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b)) : {Cmp.is_gt(_) == False{} : Bool}
  not_gt_at(Nat.cmp(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(a),U32.to_nat(b),{==},le)

def not_lt(+a: U32,+b: U32,le: N.le(U32.to_nat(b),U32.to_nat(a))) -> {U32.is_lt(a,b) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(b),U32.to_nat(a),le)

def total(+nd: U32,+eb: U32) -> Nat:
  Nat.add(U32.to_nat(nd),U32.to_nat(eb))

type Guards<-xs: List<&2,U32>,-nd: U32,-eb: U32,-lo: U32,-hi: U32> is Data:
  Guards{nz: {Bool.not(F.Big.any(xs)) == False{} : Bool},
    below: {U32.is_lt(U32.add(nd,eb),lo) == False{} : Bool},above: {U32.is_gt(U32.add(nd,eb),hi) == False{} : Bool}}

def guarded(+radix: Nat,+xs: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},fit: N.lt(total(nd,eb),cap),
    nonzero: N.lt(0n,Big.value(radix,xs)),canonical: Canon.canonical(xs,radix),
    low: N.le(U32.to_nat(lo),total(nd,eb)),high: N.le(total(nd,eb),U32.to_nat(hi))) -> Guards<xs,nd,eb,lo,hi>:
  +t = U32.add(nd,eb)
  +p = total(nd,eb)
  +no_wrap = Align.add_width(nd,eb,U32.to_nat(nd),U32.to_nat(eb),cap,word,{==},{==},fit)
  +any = Equal.trans(Bool,F.Big.any(xs),Nat.is_lt(0n,Big.value(radix,xs)),True{},Restore.any(xs,radix,canonical),nonzero)
  Guards{Equal.cong(Bool,Bool,Bool.not,F.Big.any(xs),True{},any),
    not_lt(t,lo,(%Equal.sym(Nat,U32.to_nat(t),p,no_wrap) : N.le(U32.to_nat(lo),_); low)),
    not_gt(t,hi,(%Equal.sym(Nat,U32.to_nat(t),p,no_wrap) : N.le(_,U32.to_nat(hi)); high))}
