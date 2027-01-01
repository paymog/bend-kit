import Base
import ./f64.bend as F
import ./add-wide-sub-proof.bend as Sub
import ./add-aligned-residue-proof.bend as Residue
import ./decimal-wide-add-proof.bend as Sum
import ./decimal-large-shift-proof.bend as Large
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-reader-cutoff-index-proof.bend as Order
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def target(same: Bool,+a: Nat,+b: Nat,+d: Nat) -> Nat:
  match same:
    case True{}: Nat.add(Nat.mul(a,d),b)
    case False{}: Nat.sub(Nat.mul(a,d),b)

type Aligned<-base: Nat,-s: U32,-e: U32,-d: Nat,-C: Nat,-out: F.F64> is Data:
  Cancelled{zero: {C == 0n : Nat},native: {out == F.F64{0,0} : F.F64}}
  Pending{word: F.W4,rem: Nat,sticky: Bool,live: N.lt(0n,W.rank(word,base)),fit: N.lt(rem,d),loss: {sticky == Nat.is_lt(0n,rem) : Bool},
    exact: {Residue.source(W.rank(word,base),d,rem) == C : Nat},native: {out == F.norm.go(F.Norm{s,e,word,sticky}) : F.F64}}

def nz(+base: Nat,w: F.W4,p: N.lt(0n,base)) -> {F.W4.nz(w) == Nat.is_lt(0n,W.rank(w,base)) : Bool}:
  match w:
    case F.W4{a,b,c,d}: Large.loss_four(base,a,b,c,d,p)

def flag_pick(flag: Bool,+base: Nat,+s: U32,+e: U32,+d: Nat,+C: Nat,+w: F.W4,
    test: {Nat.is_lt(0n,W.rank(w,base)) == flag : Bool},balance: {Residue.source(W.rank(w,base),d,0n) == C : Nat},pos: N.lt(0n,d)) ->
    Aligned<base,s,e,d,C,F.add.cancel(flag,s,e,w,False{})>:
  match flag:
    case True{}: Pending{w,0n,False{},test,pos,{==},balance,{==}}
    case False{}:
      +r = W.rank(w,base)
      +eq = N.le_antisymm(r,0n,N.le_of_not_lt(0n,r,test),N.zero_le(r))
      +zero : {0n == C : Nat} = (%eq : {Residue.source(_,d,0n) == C : Nat}; balance)
      Cancelled{Equal.sym(Nat,0n,C,zero),{==}}

def cancel(+base: Nat,+s: U32,+e: U32,+d: Nat,+C: Nat,+w: F.W4,p: N.lt(0n,base),pos: N.lt(0n,d),
    balance: {Residue.source(W.rank(w,base),d,0n) == C : Nat}) -> Aligned<base,s,e,d,C,F.add.cancel(F.W4.nz(w),s,e,w,False{})>:
  %Equal.sym(Bool,F.W4.nz(w),Nat.is_lt(0n,W.rank(w,base)),nz(base,w,p)) : Aligned<base,s,e,d,C,F.add.cancel(_,s,e,w,False{})>
  flag_pick(Nat.is_lt(0n,W.rank(w,base)),base,s,e,d,C,w,{==},balance,pos)

def gap(+a: Nat,+q: Nat,+t: Nat,p: N.le(Nat.add(2n,q),a),head: {a == Nat.add(q,t) : Nat}) -> N.le(2n,t):
  Order.cancel(2n,t,q,(%N.add_comm(q,t) : N.le(Nat.add(2n,q),_); %head : N.le(Nat.add(2n,q),_); p))

def one_room(+x: Nat,p: N.le(2n,x)) -> N.le(1n,x): N.le_trans(1n,2n,x,{==},p)

def stays_positive(+t: Nat,+v: Nat,p: N.le(2n,t),head: {t == Nat.add(1n,v) : Nat}) -> N.lt(0n,v):
  N.lt_of_lt_of_le(0n,1n,v,{==},N.le_of_succ_le_succ(1n,v,(%head : N.le(2n,_); p)))

def csum(+d: Nat,+r: Nat,fit: N.lt(r,d)) -> {Nat.add(r,Nat.sub(d,r)) == d : Nat}:
  Equal.trans(Nat,Nat.add(r,Nat.sub(d,r)),Nat.add(Nat.sub(d,r),r),d,N.add_comm(r,Nat.sub(d,r)),N.sub_add_cancel(d,r,N.le_of_lt(r,d,fit)))

def cfit(+d: Nat,+r: Nat,+v: Nat,pr: N.lt(0n,r),fit: N.lt(r,d),eq: {Nat.add(r,v) == d : Nat}) -> N.lt(v,d) & N.lt(0n,v):
  +l = Nat.add(v,r)
  +r0 = Nat.add(0n,r)
  +below = Equal.trans(Nat,l,Nat.add(r,v),d,N.add_comm(v,r),eq)
  +pv : N.lt(0n,v) = N.lt_of_add_lt_add_right(0n,v,r,(%Equal.sym(Nat,l,d,below) : N.lt(r0,_); fit))
  ((%below : N.lt(v,_); %N.add_zero(v) : N.lt(_,l); N.add_lt_add_left(0n,r,v,pr)),pv)

def finish_borrow(+base: Nat,+s: U32,+e: U32,+d: Nat,+C: Nat,+w: F.W4,+r: Nat,live: N.lt(0n,W.rank(w,base)),fit: N.lt(r,d),pr: N.lt(0n,r),
    balance: {Residue.source(W.rank(w,base),d,r) == C : Nat},nz_word: {F.W4.nz(w) == True{} : Bool}) -> Aligned<base,s,e,d,C,F.add.borrow(s,e,w)>:
  %Equal.sym(Bool,F.W4.nz(w),True{},nz_word) : Aligned<base,s,e,d,C,F.add.cancel(_,s,e,w,True{})>
  Pending{w,r,True{},live,fit,Equal.sym(Bool,Nat.is_lt(0n,r),True{},pr),balance,{==}}

def borrowed(+base: Nat,+s: U32,+e: U32,+d: Nat,+a: Nat,+b: Nat,+q: Nat,+r: Nat,+total: F.W4,+left: F.W4,
    cap: N.lt(0n,base),proper: N.le(b,Nat.mul(a,d)),+head: {a == Nat.add(q,W.rank(total,base)) : Nat},
    tail: {Residue.source(q,d,r) == b : Nat},+borrow: {W.rank(total,base) == Nat.add(1n,W.rank(left,base)) : Nat},
    room: N.le(Nat.add(2n,q),a),complement: {Nat.add(r,Nat.sub(d,r)) == d : Nat},fits: N.lt(Nat.sub(d,r),d) & N.lt(0n,Nat.sub(d,r))) ->
    Aligned<base,s,e,d,Nat.sub(Nat.mul(a,d),b),F.add.borrow(s,e,left)>:
  (fit,p) = fits
  +t = W.rank(left,base)
  +v = Nat.sub(d,r)
  +full = Residue.borrowed_sub(a,q,d,r,b,t,v,W.rank(total,base),tail,head,borrow,complement)
  +balance = Residue.difference(Nat.mul(a,d),b,Residue.source(t,d,v),proper,full)
  +live = stays_positive(W.rank(total,base),t,gap(a,q,W.rank(total,base),room,head),borrow)
  +test = Equal.trans(Bool,F.W4.nz(left),Nat.is_lt(0n,t),True{},nz(base,left,cap),live)
  finish_borrow(base,s,e,d,Nat.sub(Nat.mul(a,d),b),left,v,live,fit,p,balance,test)

def native_borrow(+base: Nat,+s: U32,+e: U32,+d: Nat,+a: Nat,+b: Nat,+q: Nat,+r: Nat,+total: F.W4,
    word: {L.pow2(32n) == base : Nat},cap: N.lt(0n,base),proper: N.le(b,Nat.mul(a,d)),+head: {a == Nat.add(q,W.rank(total,base)) : Nat},
    tail: {Residue.source(q,d,r) == b : Nat},+room: N.le(Nat.add(2n,q),a),+fit: N.lt(r,d),pr: N.lt(0n,r)) ->
    Aligned<base,s,e,d,Nat.sub(Nat.mul(a,d),b),F.add.borrow(s,e,F.W4.sub(total,F.W4.one()))>:
  +w = F.W4.one()
  +t = W.rank(total,base)
  +left = F.W4.sub(total,w)
  +one : {W.rank(w,base) == 1n : Nat} = Whole.rank1(base,1)
  +can : N.le(W.rank(w,base),t) = (%Equal.sym(Nat,W.rank(w,base),1n,one) : N.le(_,t); one_room(t,gap(a,q,t,room,head)))
  +native = Sub.exact(base,total,w,word)(can)
  +borrow : {t == Nat.add(1n,W.rank(left,base)) : Nat} = (%one : {t == Nat.add(_,W.rank(left,base)) : Nat}; native)
  +eq = csum(d,r,fit)
  borrowed(base,s,e,d,a,b,q,r,total,left,cap,proper,head,tail,borrow,room,eq,cfit(d,r,Nat.sub(d,r),pr,fit,eq))

def lost_at(lost: Bool,+base: Nat,+s: U32,+e: U32,+d: Nat,+a: Nat,+b: Nat,+q: Nat,+r: Nat,+total: F.W4,
    word: {L.pow2(32n) == base : Nat},cap: N.lt(0n,base),dp: N.lt(0n,d),proper: N.le(b,Nat.mul(a,d)),head: {a == Nat.add(q,W.rank(total,base)) : Nat},
    tail: {Residue.source(q,d,r) == b : Nat},fit: N.lt(r,d),loss: {lost == Nat.is_lt(0n,r) : Bool},margin: {lost == True{} : Bool} -> N.le(Nat.add(2n,q),a)) ->
    Aligned<base,s,e,d,Nat.sub(Nat.mul(a,d),b),F.add.sub.lost(lost,s,e,total)>:
  match lost:
    case False{}:
      +zero = N.le_antisymm(r,0n,N.le_of_not_lt(0n,r,Equal.sym(Bool,False{},Nat.is_lt(0n,r),loss)),N.zero_le(r))
      +rest : {Residue.source(q,d,0n) == b : Nat} = (%zero : {Residue.source(q,d,_) == b : Nat}; tail)
      +t = W.rank(total,base)
      +sum = Residue.exact_sub(a,q,d,b,t,rest,head)
      cancel(base,s,e,d,Nat.sub(Nat.mul(a,d),b),total,cap,dp,Residue.difference(Nat.mul(a,d),b,Residue.source(t,d,0n),proper,sum))
    case True{}:
      native_borrow(base,s,e,d,a,b,q,r,total,word,cap,proper,head,tail,margin({==}),fit,Equal.sym(Bool,True{},Nat.is_lt(0n,r),loss))

def selected(same: Bool,+base: Nat,+s: U32,+e: U32,+d: Nat,+b: Nat,+aa: F.W4,+qq: F.W4,+lost: Bool,+r: Nat,
    +word: {L.pow2(32n) == base : Nat},cap: N.lt(0n,base),dp: N.lt(0n,d),
    nonzero: N.lt(0n,W.rank(aa,base)),
    add_room: N.lt(Nat.add(W.rank(aa,base),W.rank(qq,base)),Sum.capacity(base)),
    sub_room: N.le(W.rank(qq,base),W.rank(aa,base)),proper: N.le(b,Nat.mul(W.rank(aa,base),d)),
    tail: {Residue.source(W.rank(qq,base),d,r) == b : Nat},fit: N.lt(r,d),loss: {lost == Nat.is_lt(0n,r) : Bool},
    margin: {lost == True{} : Bool} -> N.le(Nat.add(2n,W.rank(qq,base)),W.rank(aa,base))) ->
    Aligned<base,s,e,d,target(same,W.rank(aa,base),b,d),F.add.sign(same,s,e,aa,qq,lost)>:
  match same:
    case True{}:
      +w = F.W4.add(aa,qq)
      +a = W.rank(aa,base)
      +q = W.rank(qq,base)
      +rank = W.rank(w,base)
      +eq = Sum.exact(base,aa,qq,word,add_room)
      +live : N.lt(0n,rank) = (%Equal.sym(Nat,rank,Nat.add(a,q),eq) : N.lt(0n,_);
        N.lt_of_lt_of_le(0n,a,Nat.add(a,q),nonzero,N.le_add_right(a,q)))
      Pending{w,r,lost,live,fit,loss,Residue.plus(a,q,d,r,b,rank,tail,eq),{==}}
    case False{}:
      lost_at(lost,base,s,e,d,W.rank(aa,base),b,W.rank(qq,base),r,F.W4.sub(aa,qq),word,cap,dp,proper,Sub.exact(base,aa,qq,word)(sub_room),tail,fit,loss,margin)
