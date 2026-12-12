import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-candidate-hit-proof.bend as Hit
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Ch
import ./myers-first-round-proof.bend as First
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-round-proof.bend as F
import ./myers-frontier-search-proof.bend as Search
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-index-probe-proof.bend as Width
import ./myers-mandatory-round-proof.bend as M
import ./myers-optimum-round-proof.bend as Opt
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-probe-window-proof.bend as W
import ./myers-round-replay-proof.bend as R
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Price(+a: Ch.Chars(),+b: Ch.Chars(),+rev: Bool,+r: U32) -> Data:
  N.le(Nat.add(U32.to_nat(r),U32.to_nat(Slot.radius(rev,r))),I.optimal(a,b))

type Target<-a: Ch.Chars(),-b: Ch.Chars(),-n: Nat> is Data:
  Even{k: Nat,round: {n == k : Nat},budget: {I.optimal(a,b) == Nat.add(k,k) : Nat}}
  Odd{k: Nat,round: {n == 1n+k : Nat},budget: {I.optimal(a,b) == 1n+Nat.add(k,k) : Nat}}

def forward_price(+a: Ch.Chars(),+b: Ch.Chars(),+r: U32,+n: Nat,target: Target<a,b,n>,pos: {U32.is_ne(r,0) == True{} : Bool},fit: N.le(U32.to_nat(r),n)) -> Price(a,b,False{},r):
  match target:
    case Even{+k,e,budget}:
      %Equal.sym(Nat,I.optimal(a,b),Nat.add(k,k),budget) : N.le(Nat.add(U32.to_nat(r),U32.to_nat(U32.sub(r,1))),_)
      Opt.forward_even(r,k,pos,(%e : N.le(U32.to_nat(r),_); fit))
    case Odd{+k,e,budget}:
      %Equal.sym(Nat,I.optimal(a,b),1n+Nat.add(k,k),budget) : N.le(Nat.add(U32.to_nat(r),U32.to_nat(U32.sub(r,1))),_)
      Opt.forward_odd(r,k,pos,(%e : N.le(U32.to_nat(r),_); fit))

def reverse_odd(early: Bool,+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+xs: C.Words(),+cap: Nat,+k: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,order: {Nat.is_lt(U32.to_nat(r),1n+k) == early : Bool},fit: N.le(U32.to_nat(r),1n+k),budget: {I.optimal(a,b) == 1n+Nat.add(k,k) : Nat},
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  prior: M.Prior(left,right,seed,g,r,base,xs),miss: Scan.Misses((d => i => Hit.point(left,right,seed,False{},g,r,xs,d,i)),0n,U32.to_nat(r))) -> Price(a,b,True{},r):
  match early:
    case True{}:
      %Equal.sym(Nat,I.optimal(a,b),1n+Nat.add(k,k),budget) : N.le(Nat.add(U32.to_nat(r),U32.to_nat(r)),_)
      Opt.reverse_odd(r,k,order)
    case False{}:
      +eq = N.le_antisymm(U32.to_nat(r),1n+k,fit,N.le_of_not_lt(U32.to_nat(r),1n+k,order))
      Empty.absurd(Price(a,b,True{},r),M.odd_miss(left,right,a,b,seed,g,r,base,xs,cap,k,geom,eq,budget,center,slots,prior,miss))

def reverse_price(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+xs: C.Words(),+cap: Nat,+n: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,target: Target<a,b,n>,fit: N.le(U32.to_nat(r),n),
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  prior: M.Prior(left,right,seed,g,r,base,xs),miss: Scan.Misses((d => i => Hit.point(left,right,seed,False{},g,r,xs,d,i)),0n,U32.to_nat(r))) -> Price(a,b,True{},r):
  match target:
    case Even{+k,e,budget}:
      %Equal.sym(Nat,I.optimal(a,b),Nat.add(k,k),budget) : N.le(Nat.add(U32.to_nat(r),U32.to_nat(r)),_)
      Opt.reverse_even(r,k,(%e : N.le(U32.to_nat(r),_); fit))
    case Odd{+k,e,budget}:
      reverse_odd(Nat.is_lt(U32.to_nat(r),1n+k),left,right,a,b,seed,g,r,base,xs,cap,k,geom,{==},(%e : N.le(U32.to_nat(r),_); fit),budget,center,slots,prior,miss)

type Landing<-left: Ch.Chars(),-right: Ch.Chars(),-a: Ch.Chars(),-b: Ch.Chars(),-seed: Char,-g: T.Geo,-cap: Nat,-out: R.State> is Data:
  Forward{r: U32,base: Nat,opposite: C.Words(),front: C.Words(),p: T.Pt,d: Nat,i: Nat,sum: {Nat.add(d,i) == U32.to_nat(r) : Nat},
    hit: {Hit.point(left,right,seed,False{},g,r,opposite,d,i) == Some{p} : Maybe<&2,T.Pt>},
    center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
    row: M.Prior(left,right,seed,g,r,base,opposite),price: Price(a,b,False{},r),exact: {out == R.State{front,opposite,Some{p}} : R.State}}
  Reverse{r: U32,base: Nat,opposite: C.Words(),back: C.Words(),p: T.Pt,d: Nat,i: Nat,sum: {Nat.add(d,i) == U32.to_nat(r) : Nat},
    hit: {Hit.point(left,right,seed,True{},g,r,opposite,d,i) == Some{p} : Maybe<&2,T.Pt>},
    center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
    row: Hit.Entries(left,right,seed,False{},g,opposite,base,U32.to_nat(r)),price: Price(a,b,True{},r),exact: {out == R.State{opposite,back,Some{p}} : R.State}}

def transport(+out: R.State,+mid: R.State,+f: C.Words(),+b: C.Words(),+p: T.Pt,
  hit: {mid == R.State{f,b,Some{p}} : R.State},exact: {out == R.State{f,b,Some{p}} : R.State}) -> {out == mid : R.State}:
  +s : R.State = R.State{f,b,Some{p}}
  Equal.trans(R.State,out,s,mid,exact,Equal.sym(R.State,mid,s,hit))

def land(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+prev: C.Words(),+mid: R.State,+out: R.State,+cap: Nat,+deadline: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,target: Target<a,b,deadline>,fit: N.le(U32.to_nat(r),deadline),
  +center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},+slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  +prior: M.Prior(left,right,seed,g,r,base,prev),scan: M.ScanAt(left,right,seed,g,r,base,prev,mid),
  +f0: C.Words(),+b0: C.Words(),+p0: T.Pt,+hit0: {mid == R.State{f0,b0,Some{p0}} : R.State},+exact: {out == R.State{f0,b0,Some{p0}} : R.State}) -> Landing<left,right,a,b,seed,g,cap,out>:
  match scan:
    case F.BothDone{f,b1,miss,_,_,_,_}:
      Empty.absurd(Landing<left,right,a,b,seed,g,cap,out>,M.not_miss(mid,f,b1,f0,b0,p0,miss,hit0))
    case F.FrontHit{+f,+p,+d,+i,sum,+h,e}:
      Forward{r,base,prev,f,p,d,i,sum,h,center,slots,prior,
        forward_price(a,b,r,deadline,target,Hit.forward_hit_nonzero(g,r,prev,left,right,seed,d,i,p,h),fit),
        Equal.trans(R.State,out,mid,R.State{f,prev,Some{p}},transport(out,mid,f0,b0,p0,hit0,exact),e)}
    case F.BackHit{+f,+bb,+p,d,i,sum,h,e,row,nof}:
      Reverse{r,base,f,bb,p,d,i,sum,h,center,slots,row,
        reverse_price(left,right,a,b,seed,g,r,base,prev,cap,deadline,geom,target,fit,center,slots,prior,nof),
        Equal.trans(R.State,out,mid,R.State{f,bb,Some{p}},transport(out,mid,f0,b0,p0,hit0,exact),e)}

def Step(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo) -> U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data:
  r => base => f => b => mid => M.Check(left,right,seed,g,r,base,f,b,mid)

def landed(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+cap: Nat,+deadline: Nat,+slack: Nat,+out: R.State,
  geom: Meet.Space<g,left,right,a,b,cap>,target: Target<a,b,deadline>,proof: First.Found<Step(left,right,seed,g),deadline,slack,g,cap,out>) -> Landing<left,right,a,b,seed,g,cap,out>:
  First.Found{r,tail,_,prev,mid,fit,room,checked,ff,bb,p,hit,exact} = proof
  Radius.Bounds{center,slots,_,_,_} = room
  (_,second) = checked
  (prior,scan) = second
  land(left,right,a,b,seed,g,r,1n+Nat.add(tail,slack),prev,mid,out,cap,deadline,geom,target,fit,center,slots,prior,scan,ff,bb,p,hit,exact)

def radius_room(+a: Ch.Chars(),+b: Ch.Chars(),+front: Nat,+back: Nat,+fuel: Nat,
  budget: {I.optimal(a,b) == Nat.add(front,back) : Nat},full: {fuel == 1n+Nat.add(Width.width(a),Width.width(b)) : Nat}) -> N.lt(front,fuel):
  +z = I.optimal(a,b)
  +mass = Nat.add(Width.width(a),Width.width(b))
  N.lt_of_le_of_lt(front,z,fuel,(%Equal.sym(Nat,z,Nat.add(front,back),budget) : N.le(front,_); N.le_add_right(front,back)),
    N.lt_of_le_of_lt(z,mass,fuel,Opt.limit(a,b),(%Equal.sym(Nat,fuel,1n+mass,full) : N.lt(mass,_); N.lt_succ_self(mass))))

def search_halves(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+cap: Nat,+fuel: Nat,+slack: Nat,+f: C.Words(),+b0: C.Words(),+out: R.State,
  +geom: Meet.Space<g,left,right,a,b,cap>,pow: {cap == L.pow2(32n) : Nat},full: {fuel == 1n+Nat.add(Width.width(a),Width.width(b)) : Nat},
  room: Radius.Limits<g,0,fuel,slack,cap>,history: Search.History<Step(left,right,seed,g),fuel,slack,0,f,b0,out>,half: Opt.Halves<I.optimal(a,b)>) ->
  Landing<left,right,a,b,seed,g,cap,out>:
  match half:
    case Opt.Even{+k,+budget}:
      landed(left,right,a,b,seed,g,cap,k,slack,out,geom,Even{k,{==},budget},
        First.first(Step(left,right,seed,g),fuel,k,slack,g,cap,0,f,b0,out,k,pow,{==},radius_room(a,b,k,k,fuel,budget,full),room,history,
          +r => +tail => +ff => +bb => +mid => +vf => +vb => at => limits => checked => miss =>
            M.reject_even(left,right,a,b,seed,g,k,slack,cap,r,tail,ff,bb,mid,vf,vb,geom,budget,at,limits,checked,miss)))
    case Opt.Odd{+k,+budget}:
      landed(left,right,a,b,seed,g,cap,1n+k,slack,out,geom,Odd{k,{==},budget},
        First.first(Step(left,right,seed,g),fuel,1n+k,slack,g,cap,0,f,b0,out,1n+k,pow,{==},radius_room(a,b,1n+k,k,fuel,budget,full),room,history,
          +r => +tail => +ff => +bb => +mid => +vf => +vb => at => limits => checked => miss =>
            M.reject_odd(left,right,a,b,seed,g,k,slack,cap,r,tail,ff,bb,mid,vf,vb,geom,budget,at,limits,checked,miss)))

def search(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+cap: Nat,+fuel: Nat,+slack: Nat,+f: C.Words(),+b0: C.Words(),+out: R.State,
  geom: Meet.Space<g,left,right,a,b,cap>,pow: {cap == L.pow2(32n) : Nat},full: {fuel == 1n+Nat.add(Width.width(a),Width.width(b)) : Nat},
  room: Radius.Limits<g,0,fuel,slack,cap>,history: Search.History<Step(left,right,seed,g),fuel,slack,0,f,b0,out>) ->
  Landing<left,right,a,b,seed,g,cap,out>:
  search_halves(left,right,a,b,seed,g,cap,fuel,slack,f,b0,out,geom,pow,full,room,history,Opt.halves(I.optimal(a,b)))
