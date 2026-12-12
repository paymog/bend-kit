import Base
import ./f64.bend as F
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-digits-proof.bend as Count
import ./decimal-nearest-proof.bend as W
import ./decimal-pack-proof.bend as Zero
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-add-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def positive(+cap: Nat,w: F.W2,pos: N.lt(0n,cap),nz: {F.W2.nz(w) == True{} : Bool}) -> N.lt(0n,W.rank(cap,w)):
  match w:
    case F.W2{+a,+b}:
      +n = W.rank(cap,F.W2{a,b})
      +p = Bool.and(U32.is_zero(a),U32.is_zero(b))
      +nz_rank : {Bool.not(p) == True{} : Bool} = nz
      +z = Equal.sym(Bool,p,Nat.is_eq(n,0n),Zero.zero_rank(a,b,cap,pos))
      Equal.trans(Bool,Nat.is_lt(0n,n),Bool.not(Nat.is_eq(n,0n)),True{},
        Equal.sym(Bool,Bool.not(Nat.is_eq(n,0n)),Nat.is_lt(0n,n),Whole.nonzero(n)),
        Equal.trans(Bool,Bool.not(Nat.is_eq(n,0n)),Bool.not(p),True{},Equal.cong(Bool,Bool,Bool.not,Nat.is_eq(n,0n),p,z),nz_rank))

def select(nz: Bool,+fuel: Nat,+budget: Nat,+cap: Nat,+q: F.W2,+d: U32,+ds: List<&2,U32>,
    flag: {F.W2.nz(q) == nz : Bool},pos: N.lt(0n,cap),fit: N.lt(W.rank(cap,q),Nat.pow(10n,budget)),
    rec: N.lt(0n,W.rank(cap,q)) -> N.lt(W.rank(cap,q),Nat.pow(10n,budget)) ->
      N.le(Count.len(F.Fast.digits(fuel,F.Fast.div10(q),d <> ds)),Nat.add(budget,Count.len(d <> ds)))) ->
    N.le(Count.len(F.Txt.if(List<&2,U32>,nz,u => F.Fast.digits(fuel,F.Fast.div10(q),d <> ds),u => d <> ds)),Nat.add(budget,Count.len(d <> ds))):
  match nz:
    case False{}: N.le_add_left(Count.len(d <> ds),budget)
    case True{}: rec(positive(cap,q,pos,flag),fit)

def emit(nz: Bool,+fuel: Nat,+budget: Nat,+cap: Nat,+q: F.W2,+d: U32,+ds: List<&2,U32>,
    flag: {F.W2.nz(q) == nz : Bool},pos: N.lt(0n,cap),fit: N.lt(W.rank(cap,q),Nat.pow(10n,budget)),
    rec: N.lt(0n,W.rank(cap,q)) -> N.lt(W.rank(cap,q),Nat.pow(10n,budget)) ->
      N.le(Count.len(F.Fast.digits(fuel,F.Fast.div10(q),d <> ds)),Nat.add(budget,Count.len(d <> ds)))) ->
    N.le(Count.len(F.Txt.if(List<&2,U32>,nz,u => F.Fast.digits(fuel,F.Fast.div10(q),d <> ds),u => d <> ds)),Nat.add(1n+budget,Count.len(ds))):
  %Count.bound_step(budget,d,ds) : N.le(Count.len(F.Txt.if(List<&2,U32>,nz,u => F.Fast.digits(fuel,F.Fast.div10(q),d <> ds),u => d <> ds)),_)
  select(nz,fuel,budget,cap,q,d,ds,flag,pos,fit,rec)

def step(+fuel: Nat,+budget: Nat,+cap: Nat,+w: F.W2,+ds: List<&2,U32>,pair: F.W2 & U32,
    exact: D.Exact(cap,w,pair),pos: N.lt(0n,cap),fit: N.lt(W.rank(cap,w),Nat.pow(10n,1n+budget)),
    rec: @+q: F.W2 -> @+digit: U32 -> N.lt(0n,W.rank(cap,q)) -> N.lt(W.rank(cap,q),Nat.pow(10n,budget)) ->
      N.le(Count.len(F.Fast.digits(fuel,F.Fast.div10(q),digit <> ds)),Nat.add(budget,Count.len(digit <> ds)))) ->
    N.le(Count.len(F.Fast.digits(1n+fuel,pair,ds)),Nat.add(1n+budget,Count.len(ds))):
  (+q,+d) = pair
  (split,_) = exact
  emit(F.W2.nz(q),fuel,budget,cap,q,d,ds,{==},pos,Count.quotient_fit(W.rank(cap,w),W.rank(cap,q),U32.to_nat(d),Nat.pow(10n,budget),split,fit),rec(q,d))

def bound(fuel: Nat,budget: Nat,+half: Nat,+cap: Nat,+w: F.W2,+ds: List<&2,U32>,+radix: A.Radix<half,cap>,+ten: N.le(10n,half),+pos: N.lt(0n,cap),
    live: N.lt(0n,W.rank(cap,w)),fit: N.lt(W.rank(cap,w),Nat.pow(10n,budget))) ->
    N.le(Count.len(F.Fast.digits(fuel,F.Fast.div10(w),ds)),Nat.add(budget,Count.len(ds))):
  match fuel budget:
    case 0n +n: N.le_add_left(Count.len(ds),n)
    case 1n+f 0n:
      +n = W.rank(cap,w)
      Empty.absurd(N.le(Count.len(F.Fast.digits(1n+f,F.Fast.div10(w),ds)),Count.len(ds)),N.lt_irrefl(0n)((%Count.lt_one(n,fit) : N.lt(0n,_); live)))
    case 1n+ +f 1n+ +g:
      step(f,g,cap,w,ds,F.Fast.div10(w),D.exact(half,cap,w,radix,ten),pos,fit,
        +q => +d => nz => room => bound(f,g,half,cap,q,d <> ds,radix,ten,pos,nz,room))
