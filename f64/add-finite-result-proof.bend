import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./add-dyadic-proof.bend as D
import ./add-finite-ledger-proof.bend as Finish
import ./round-forward-ledger-proof.bend as Ledger
import ./round-remainder-proof.bend as Rem
import ../bytes/append-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Emit(+base: Nat,+cap: Nat,+s: U32,+out: F.F64,+C: Nat,+bias: Nat) -> Type:
  Ledger.Normalized<base,cap,s,out,C,L.pow2(bias),bias> -> M.rounds(s,C,L.pow2(bias),out)

def rounded(+base: Nat,+cap: Nat,+s: U32,+out: F.F64,+C: Nat,+bias: Nat,positive: N.lt(0n,C),
    native: Finish.Finite<base,cap,s,out,C,bias>,pack: Emit(base,cap,s,out,C,bias)) -> M.rounds(s,C,L.pow2(bias),out):
  match native:
    case Finish.Cancelled{zero,value}:
      Empty.absurd(M.rounds(s,C,L.pow2(bias),out),N.lt_irrefl(0n)((%zero : N.lt(0n,_); positive)))
    case Finish.Nonzero{live,rounding}: pack(rounding)

def cancelled(+base: Nat,+cap: Nat,+s: U32,+out: F.F64,+C: Nat,+bias: Nat,zero: {C == 0n : Nat},
    native: Finish.Finite<base,cap,s,out,C,bias>) -> {out == F.F64{0,0} : F.F64}:
  match native:
    case Finish.Cancelled{_,value}: value
    case Finish.Nonzero{live,rounding}: Empty.absurd({out == F.F64{0,0} : F.F64},N.lt_irrefl(0n)((%zero : N.lt(0n,_); live)))

def difference(+x: Nat,+y: Nat,+lt: N.lt(y,x)) -> N.lt(0n,Nat.sub(x,y)):
  +d = Nat.sub(x,y)
  +balance = N.sub_add_cancel(x,y,N.le_of_lt(y,x,lt))
  N.lt_of_add_lt_add_right(0n,d,y,(%Equal.sym(Nat,Nat.add(d,y),x,balance) : N.lt(Nat.add(0n,y),_); lt))

def positive_sum(+x: Nat,+y: Nat,lt: N.lt(0n,x)) -> N.lt(0n,Nat.add(x,y)):
  N.lt_of_lt_of_le(0n,x,Nat.add(x,y),lt,N.le_add_right(x,y))

def no_swap_opposite(cmp: Cmp,+base: Nat,+cap: Nat,+sa: U32,+sb: U32,+x: Nat,+y: Nat,+out: F.F64,+bias: Nat,
    order: N.le(y,x),check: {Nat.cmp(x,y) == cmp : Cmp},native: Finish.Finite<base,cap,sa,out,Nat.sub(x,y),bias>,
    pack: Emit(base,cap,sa,out,Nat.sub(x,y),bias)) -> M.opposite(cmp,sa,sb,x,y,L.pow2(bias),out):
  match cmp:
    case LT{}:
      +small = Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(x,y),LT{},check)
      Empty.absurd(M.opposite(LT{},sa,sb,x,y,L.pow2(bias),out),N.lt_irrefl(x)(N.lt_of_lt_of_le(x,y,x,small,order)))
    case EQ{}:
      +eq = Rem.eq_cmp(x,y,check)
      cancelled(base,cap,sa,out,Nat.sub(x,y),bias,N.sub_eq_zero_of_le(x,y,(%eq : N.le(x,_); N.le_refl(x))),native)
    case GT{}:
      rounded(base,cap,sa,out,Nat.sub(x,y),bias,difference(x,y,Rem.reverse_lt(x,y,check)),native,pack)

def no_swap(same: Bool,+base: Nat,+cap: Nat,+sa: U32,+sb: U32,+x: Nat,+y: Nat,+out: F.F64,+bias: Nat,
    positive: N.lt(0n,x),order: N.le(y,x),native: Finish.Finite<base,cap,sa,out,D.combine(same,x,y),bias>,
    pack: Emit(base,cap,sa,out,D.combine(same,x,y),bias)) -> M.finite_nonzero(same,sa,sb,x,y,L.pow2(bias),out):
  match same:
    case True{}: rounded(base,cap,sa,out,Nat.add(x,y),bias,positive_sum(x,y,positive),native,pack)
    case False{}: no_swap_opposite(Nat.cmp(x,y),base,cap,sa,sb,x,y,out,bias,order,{==},native,pack)

def swap(same: Bool,+base: Nat,+cap: Nat,+sa: U32,+sb: U32,+x: Nat,+y: Nat,+out: F.F64,+bias: Nat,
    eq: {U32.is_eq(sa,sb) == same : Bool},positive: N.lt(0n,y),+order: N.lt(x,y),native: Finish.Finite<base,cap,sb,out,D.combine(same,y,x),bias>,
    pack: Emit(base,cap,sb,out,D.combine(same,y,x),bias)) -> M.finite_nonzero(same,sa,sb,x,y,L.pow2(bias),out):
  match same:
    case True{}:
      +id = Word.u32_eq_true(sa,sb,eq)
      %Equal.sym(U32,sa,sb,id) : M.rounds(_,Nat.add(x,y),L.pow2(bias),out)
      %N.add_comm(y,x) : M.rounds(sb,_,L.pow2(bias),out)
      rounded(base,cap,sb,out,Nat.add(y,x),bias,positive_sum(y,x,positive),native,pack)
    case False{}:
      %Equal.sym(Cmp,Nat.cmp(x,y),LT{},Rem.lt_tag(Nat.cmp(x,y),order)) : M.opposite(_,sa,sb,x,y,L.pow2(bias),out)
      rounded(base,cap,sb,out,Nat.sub(y,x),bias,difference(y,x,order),native,pack)
