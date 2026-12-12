import Base
import ./f64.bend as F
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-binade-exponent-proof.bend as Exp
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-under-proof.bend as Under
import ./decimal-sub-proof.bend as Sub
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-target-proof.bend as Target
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def amount(+top: U32) -> U32:
  U32.sub(116,top)

def index(+top: U32,+low: N.le(U32.to_nat(top),116n)) -> {Nat.add(U32.to_nat(top),U32.to_nat(amount(top))) == 116n : Nat}:
  L.u32_sub_prefix(116,top,116n,low,{==})

def enter(+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,
    floor: {U32.is_lt(e,4097) == False{} : Bool},nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    right: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool},
    fits: {U32.is_le(amount(top),U32.sub(e,4097)) == True{} : Bool}) ->
    {F.under(s,e,w,sticky) == F.round.go(s,U32.sub(e,amount(top)),F.W4.shl(w,amount(top)),sticky) : F.F64}:
  +need = amount(top)
  +out = F.round.go(s,U32.sub(e,need),F.W4.shl(w,need),sticky)
  %Equal.sym(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,e,w,sticky}),Under.unshifted(s,e,w,sticky,floor)) : {_ == out : F.F64}
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},head) : {F.norm.top(_,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_gt(top,116),False{},right) : {F.norm.hi(_,top,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_lt(top,116),True{},left) : {F.norm.lo(_,top,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_le(need,U32.sub(e,4097)),True{},fits) : {F.norm.left.fit(_,need,U32.sub(e,4097),s,e,w,sticky) == out : F.F64}
  {==}

def fitting(+e: U32,+need: U32,+adj: Nat,+floor: N.le(4097n,adj),+sum: {Nat.add(adj,U32.to_nat(need)) == U32.to_nat(e) : Nat}) ->
    N.le(4097n,U32.to_nat(e)) & {U32.is_le(need,U32.sub(e,4097)) == True{} : Bool} & {U32.to_nat(U32.sub(e,need)) == adj : Nat}:
  +x = U32.to_nat(e)
  +k = U32.to_nat(need)
  +hi : N.le(4097n,x) = (%sum : N.le(4097n,_); N.le_trans(4097n,adj,Nat.add(adj,k),floor,N.le_add_right(adj,k)))
  +n : N.le(k,x) = (%sum : N.le(k,_); N.le_add_left(k,adj))
  +short : N.le(Nat.add(4097n,k),x) = (%sum : N.le(Nat.add(4097n,k),_); N.add_le_add_right(4097n,adj,k,floor))
  +fits : N.le(k,U32.to_nat(U32.sub(e,4097))) = (%Equal.sym(Nat,U32.to_nat(U32.sub(e,4097)),Nat.sub(x,4097n),L.u32_sub_nat(e,4097,hi)) : N.le(k,_); Sub.remain(4097n,x,k,short))
  +calc = L.u32_sub_prefix(e,need,x,n,{==})
  (hi,(%Equal.sym(Bool,U32.is_le(need,U32.sub(e,4097)),Nat.is_le(k,U32.to_nat(U32.sub(e,4097))),L.u32_is_le_nat(need,U32.sub(e,4097))) : {_ == True{} : Bool}; fits),
    N.add_left_cancel(k,U32.to_nat(U32.sub(e,need)),adj,Equal.trans(Nat,Nat.add(k,U32.to_nat(U32.sub(e,need))),x,Nat.add(k,adj),calc,
      Equal.trans(Nat,x,Nat.add(adj,k),Nat.add(k,adj),Equal.sym(Nat,Nat.add(adj,k),x,sum),N.add_comm(adj,k)))))

type Fitting<-s: U32,-e: U32,-top: U32,-w: F.W4,-sticky: Bool,-adj: Nat> is Data:
  Fitting{out_exp: {U32.to_nat(U32.sub(e,amount(top))) == adj : Nat},
    out: {F.under(s,e,w,sticky) == F.round.go(s,U32.sub(e,amount(top)),F.W4.shl(w,amount(top)),sticky) : F.F64}}

def ready(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+adj: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    +top_fit: N.lt(U32.to_nat(top),116n),
    proof: N.le(4097n,U32.to_nat(e)) & {U32.is_le(amount(top),U32.sub(e,4097)) == True{} : Bool} & {U32.to_nat(U32.sub(e,amount(top))) == adj : Nat}) ->
    Fitting<s,e,top,w,sticky,adj>:
  (e_ok,fit,exp) = proof
  +le = N.le_of_lt(U32.to_nat(top),116n,top_fit)
  Fitting{exp,enter(s,e,top,w,sticky,Guard.not_lt(e,4097,e_ok),Word.word_nz(base,w,bp,pos),head,
    Guard.not_gt(top,116,le),Target.low_flag(top,116,top_fit),fit)}

def exact(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+adj: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    +top_fit: N.lt(U32.to_nat(top),116n),+floor: N.le(4097n,adj),+band: {Nat.add(U32.to_nat(top),U32.to_nat(e)) == Nat.add(116n,adj) : Nat}) ->
    Fitting<s,e,top,w,sticky,adj>:
  +k = U32.to_nat(amount(top))
  +x = U32.to_nat(e)
  +idx = Exp.left_exact(x,U32.to_nat(top),adj,k,116n,index(top,N.le_of_lt(U32.to_nat(top),116n,top_fit)),band)
  +sum = Equal.trans(Nat,Nat.add(adj,k),Nat.add(k,adj),x,N.add_comm(adj,k),Equal.sym(Nat,x,Nat.add(k,adj),idx))
  ready(base,s,e,top,w,sticky,adj,bp,pos,head,top_fit,fitting(e,amount(top),adj,floor,sum))
