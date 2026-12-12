import Base
import ./f64.bend as F
import ./sqrt-finish-bits-proof.bend as Bits
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-restoring-math-proof.bend as Math
import ./decimal-nearest-proof.bend as Near
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-right-bits-proof.bend as Right
import ./decimal-quotient-word-proof.bend as Q
import ./round-increment-proof.bend as Inc
import ./decimal-retained-proof.bend as Retained
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def retained(+base: Nat,+h: U32,+l: U32) -> Nat:
  Inc.decode(base,F.W2{Bits.hi(h),Bits.lo(h,l)})
def guarded_at(g: Bool,+m: Nat) -> {Nat.add(Nat.double(m),L.scale(g,1n)) == Mid.guarded(g,m) : Nat}:
  match g:
    case False{}: N.add_zero(Nat.double(m))
    case True{}: N.add_comm(Nat.double(m),1n)


def guarded(g: Bool,+m: Nat) -> {Q.push(2n,m,L.scale(g,1n)) == Mid.guarded(g,m) : Nat}:
  +mul = Equal.trans(Nat,Nat.mul(m,2n),Nat.double(Nat.mul(m,1n)),Nat.double(m),Math.right_double(m,1n),
    Equal.cong(Nat,Nat,Nat.double,Nat.mul(m,1n),m,N.mul_one(m)))
  %Equal.sym(Nat,Nat.mul(m,2n),Nat.double(m),mul) : {Nat.add(_,L.scale(g,1n)) == Mid.guarded(g,m) : Nat}
  guarded_at(g,m)

def split(+base: Nat,+h: U32,+l: U32,+g: Bool,factor: {Nat.mul(L.pow2(31n),L.pow2(1n)) == base : Nat},
    rank: {Right.low(1n,l) == L.scale(g,1n) : Nat}) ->
    {Near.rank(base,F.W2{h,l}) == Mid.guarded(g,retained(base,h,l)) : Nat}:
  +m = retained(base,h,l)
  +u = Q.push(2n,m,Right.low(1n,l))
  +v = Q.push(2n,m,L.scale(g,1n))
  Equal.trans(Nat,Near.rank(base,F.W2{h,l}),u,Mid.guarded(g,m),Equal.sym(Nat,u,Near.rank(base,F.W2{h,l}),Bits.split(base,h,l,factor)),
    Equal.trans(Nat,u,v,Mid.guarded(g,m),Equal.cong(Nat,Nat,x => Q.push(2n,m,x),Right.low(1n,l),L.scale(g,1n),rank),guarded(g,m)))

def bump_odd(odd: Bool,+m: Nat) -> {Nat.add(m,L.scale(odd,1n)) == Mid.bump(odd,m) : Nat}:
  match odd:
    case False{}: N.add_zero(m)
    case True{}: N.add_comm(m,1n)

def chosen_at(g: Bool,live: Bool,+m: Nat) ->
    {Nat.add(m,L.scale(Bits.choose(g,live,Cell.odd(m)),1n)) == Bool.pick(Nat,g,Mid.round_guard(live,m),m) : Nat}:
  match g live:
    case False{} False{}: N.add_zero(m)
    case False{} True{}: N.add_zero(m)
    case True{} True{}: N.add_comm(m,1n)
    case True{} False{}: bump_odd(Cell.odd(m),m)

def chosen(g: Bool,+r: Nat,+m: Nat) ->
    {Nat.add(m,L.scale(Bits.choose(g,Nat.is_lt(0n,r),Cell.odd(m)),1n)) == Mid.choose(g,r,m) : Nat}:
  match g:
    case False{}: N.add_zero(m)
    case True{}: chosen_at(True{},Nat.is_lt(0n,r),m)

def decision(+g: Bool,+base: Nat,+half: Nat,+a: U32,+b: U32,+guard: U32,+rem: F.W2,
    radix: {Nat.double(half) == base : Nat},pos: N.lt(0n,base),cg: {guard == U32.shln(F.u01(g),31n) : U32}) ->
    {F.round.should(guard,0,b,F.W2.nz(rem)) == Bits.choose(g,Nat.is_lt(0n,Near.rank(base,rem)),Cell.odd(Inc.decode(base,F.W2{a,b}))) : Bool}:
  +r = Near.rank(base,rem)
  +s = F.W2.nz(rem)
  +m = Inc.decode(base,F.W2{a,b})
  +par = Cell.odd(U32.to_nat(b))
  +mpar = Cell.odd(m)
  +c = U32.shln(F.u01(g),31n)
  %Equal.sym(U32,guard,c,cg) : {F.round.should(_,0,b,s) == Bits.choose(g,Nat.is_lt(0n,r),mpar) : Bool}
  %Equal.sym(Bool,s,Nat.is_lt(0n,r),Bits.sticky(base,rem,pos)) : {F.round.should(c,0,b,_) == Bits.choose(g,Nat.is_lt(0n,r),mpar) : Bool}
  %Equal.sym(Bool,mpar,par,Replay.parity(base,half,a,b,radix)) :
    {F.round.should(c,0,b,Nat.is_lt(0n,r)) == Bits.choose(g,Nat.is_lt(0n,r),_) : Bool}
  Bits.decision(g,b,Nat.is_lt(0n,r))

type Selected<-base: Nat,-limb: Nat,-e: U32,-rem: F.W2,-h: U32,-l: U32> is Data:
  Selected{+guard: Bool,+word: F.W2,
    split: {Near.rank(base,F.W2{h,l}) == Mid.guarded(guard,retained(base,h,l)) : Nat},
    rank: {Inc.decode(base,word) == Mid.choose(guard,Near.rank(base,rem),retained(base,h,l)) : Nat},
    growth: N.le(retained(base,h,l),Inc.decode(base,word)),
    bound: N.le(Inc.decode(base,word),Nat.mul(limb,base)),
    result: {F.sqrt.finish(e,rem,F.W2{h,l}) == Near.carry_of(0,e,word,Nat.is_lt(Inc.decode(base,word),Nat.mul(limb,base))) : F.F64}}

def from_round(+base: Nat,+limb: Nat,+e: U32,+rem: F.W2,+h: U32,+l: U32,+g: Bool,+up: Bool,
    split_proof: {Near.rank(base,F.W2{h,l}) == Mid.guarded(g,retained(base,h,l)) : Nat},
    choice: {F.round.should(Bits.guard_word(l),0,Bits.lo(h,l),F.W2.nz(rem)) == up : Bool},
    pick: {Nat.add(retained(base,h,l),L.scale(up,1n)) == Mid.choose(g,Near.rank(base,rem),retained(base,h,l)) : Nat},
    rounded: Near.Rounded<up,0,e,Bits.hi(h),Bits.lo(h,l),base,limb>) -> Selected<base,limb,e,rem,h,l>:
  Near.Rounded{+rank,bound,pack} = rounded
  +a = Bits.hi(h)
  +b = Bits.lo(h,l)
  +c = Bits.guard_word(l)
  +s = F.W2.nz(rem)
  +m = retained(base,h,l)
  +w = Near.bumped(up,F.W2{a,b})
  +n = Inc.decode(base,w)
  +out = Near.carry_of(0,e,w,Nat.is_lt(n,Nat.mul(limb,base)))
  +partial = Nat.add(m,Local.scale(up,1n))
  +bump_rank = Equal.trans(Nat,n,partial,Nat.add(m,L.scale(up,1n)),rank,
    Equal.cong(Nat,Nat,k => Nat.add(m,k),Local.scale(up,1n),L.scale(up,1n),Replay.scale_same(up)))
  +growth : N.le(m,n) = (%Equal.sym(Nat,n,partial,rank) : N.le(m,_); N.le_add_right(m,Local.scale(up,1n)))
  Selected{g,w,split_proof,Equal.trans(Nat,n,Nat.add(m,L.scale(up,1n)),Mid.choose(g,Near.rank(base,rem),m),bump_rank,pick),growth,bound,
    (%Equal.sym(Bool,F.round.should(c,0,b,s),up,choice) : {F.round.up(_,0,e,a,b) == out : F.F64}; pack)}

def limb_below(small: Bool,+a: Nat,+b: Nat,+base: Nat,+lim: Nat,
    test: {Nat.is_lt(a,lim) == small : Bool},fit: N.lt(Q.push(base,a,b),Nat.mul(lim,base))) -> N.lt(a,lim):
  match small:
    case True{}: test
    case False{}:
      +cap = Nat.mul(lim,base)
      +q = Q.push(base,a,b)
      +le = Q.push_lower(lim,a,b,base,N.le_of_not_lt(a,lim,test))
      Empty.absurd(N.lt(a,lim),N.lt_irrefl(q)(N.lt_of_lt_of_le(q,cap,q,fit,le)))

def from_guard(+base: Nat,+half: Nat,+limb: Nat,+e: U32,+rem: F.W2,+h: U32,+l: U32,
    +word: {L.pow2(32n) == base : Nat},factor: {Nat.mul(L.pow2(31n),L.pow2(1n)) == base : Nat},radix: {Nat.double(half) == base : Nat},
    +cut: {U32.to_nat(2097152) == limb : Nat},fit: N.lt(limb,base),pos: N.lt(0n,base),
    +before: N.lt(retained(base,h,l),Nat.mul(limb,base)),guard: Bits.Guard<l>) -> Selected<base,limb,e,rem,h,l>:
  Bits.Guard{+g,cg,rank} = guard
  +a = Bits.hi(h)
  +b = Bits.lo(h,l)
  +m = retained(base,h,l)
  +r = Near.rank(base,rem)
  +live = Nat.is_lt(0n,r)
  +up = Bits.choose(g,live,Cell.odd(m))
  +hi = U32.to_nat(a)
  +a_lt = limb_below(Nat.is_lt(hi,limb),hi,U32.to_nat(b),base,limb,{==},before)
  +a_room = N.lt_of_le_of_lt(1n+hi,limb,base,N.succ_le_of_lt(hi,limb,a_lt),fit)
  from_round(base,limb,e,rem,h,l,g,up,split(base,h,l,g,factor,rank),decision(g,base,half,a,b,Bits.guard_word(l),rem,radix,pos,cg),
    chosen(g,r,m),Near.rounded(up,0,e,a,b,base,limb,Retained.local_width(32n,base,word),cut,before,a_room))
