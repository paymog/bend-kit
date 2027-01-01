import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-pack-proof.bend as Pack
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-left-proof.bend as Left
import ./round-forward-source-band-proof.bend as Source
import ./round-forward-pack-index-proof.bend as Index
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-fast-floor-proof.bend as Cast
import ./div-ratio-proof.bend as Ratio
import ./div-left-source-proof.bend as Scaled
import ./div-left-replay-proof.bend as Choice
import ./div-left-scale-proof.bend as Factor
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower(+e: U32,+w: Nat,+n: Nat,+d: Nat,+r: Nat,+f: Nat,rank: {w == Nat.mul(n,f) : Nat},lo: Left.Lower<e,w>) ->
    Source.Lower<e,Scaled.source(n,d,r,f),d>:
  match lo:
    case Left.Floor{exp}: Source.Floor{exp}
    case Left.Normal{bound}: Source.Normal{Scaled.lower(n,d,r,f,w,L.pow2(116n),rank,bound)}

def limit_shift(+g: Nat,+k: Nat,split: {Nat.add(g,k) == 63n : Nat}) -> {Nat.add(Nat.add(g,54n),k) == 117n : Nat}:
  +a = Nat.add(Nat.add(g,54n),k)
  +b = Nat.add(Nat.add(g,k),54n)
  Equal.trans(Nat,a,b,117n,Ratio.swap_tail(g,54n,k),Equal.cong(Nat,Nat,x => Nat.add(x,54n),Nat.add(g,k),63n,split))

def finish(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+out: U32,+w: F.W4,+sticky: Bool,+source: F.F64,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+r: Nat,+f: Nat,
    +plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    floor: N.le(U32.to_nat(4097),U32.to_nat(out)),headroom: N.lt(1n+U32.to_nat(out),base),
    lower: Source.Lower<out,Scaled.source(n,d,r,f),d>,upper: N.lt(Scaled.source(n,d,r,f),Nat.mul(cap,d)),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: Ledger.Exact(Scaled.source(n,d,r,f),d,U32.to_nat(out),C,D,bias),step: {source == F.round.go(F.u01(s),out,w,sticky) : F.F64},
    chosen: Choice.Chosen<base,limb,F.u01(s),out,w,sticky,n,d,r,f>) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Choice.Chosen{+m,inside,resolved} = chosen
  Replay.Resolved{+whole,rank,packed} = resolved
  +x = Scaled.source(n,d,r,f)
  +ev = Bool.not(Cell.odd(m))
  +raw = Nat.mul(Nat.mul(base,base),d)
  +grid = Nat.mul(L.pow2(64n),d)
  +block = Pack.block_at(base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op,plan)
  +cell = Index.cell_at(ev,ev,m,m,x,raw,grid,{==},{==},Equal.cong(Nat,Nat,k => Nat.mul(k,d),Nat.mul(base,base),L.pow2(64n),block),inside)
  +target = Near.carry_of(F.u01(s),out,whole,Nat.is_lt(m,Nat.mul(limb,base)))
  +native = Equal.trans(F.F64,source,F.round.go(F.u01(s),out,w,sticky),target,step,packed)
  Pack.resolution(base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op,s,out,m,x,source,C,D,d,
    plan,floor,headroom,lower,upper,dp,Dp,ratio,cell,whole,rank,native)

def aligned(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+out: U32,+w: F.W4,+sticky: Bool,+source: F.F64,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+r: Nat,+k: Nat,
    +plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    +cap_power: {L.pow2(117n) == cap : Nat},floor: N.le(U32.to_nat(4097),U32.to_nat(out)),headroom: N.lt(1n+U32.to_nat(out),base),
    +left: Left.Lower<out,W.rank(w,base)>,+high: N.lt(W.rank(w,base),cap),+rank: {W.rank(w,base) == Nat.mul(n,L.pow2(k)) : Nat},
    +dp: N.lt(0n,d),Dp: N.lt(0n,D),+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    align: {Nat.add(U32.to_nat(out),k) == U32.to_nat(e) : Nat},ratio: Ledger.Exact(Nat.add(Nat.mul(n,d),r),d,U32.to_nat(e),C,D,bias),
    step: {source == F.round.go(F.u01(s),out,w,sticky) : F.F64},
    split: (&g: Nat -> N.lt(0n,L.pow2(g)) & {Nat.add(g,k) == 63n : Nat} & {Nat.mul(L.pow2(g),L.pow2(k)) == Nat.mul(half,base) : Nat})) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Pack.Plan{_,_,_,_,_,word,_,_,twice,half_word,cut,power,room,ceiling,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_} = plan
  (+g,(gp,sum,shape)) = split
  +z = W.rank(w,base)
  +f = L.pow2(k)
  +fp = Field.pow2_pos(k)
  +next = Scaled.power_edge(n,z,cap,k,Nat.add(g,54n),limit_shift(g,k,sum),cap_power,rank,high)
  +upper = Scaled.upper(n,d,r,f,z,cap,rank,fit,fp,next)
  chosen = Choice.exact(base,half,limb,cap,F.u01(s),out,w,sticky,n,d,r,L.pow2(g),f,word,twice,half_word,cut,power,ceiling,room,high,gp,fp,dp,fit,loss,shape,rank)
  finish(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,out,w,sticky,source,C,D,n,d,r,f,plan,floor,headroom,
    lower(out,z,n,d,r,f,rank,left),upper,dp,Dp,Scaled.ratio(n,d,r,U32.to_nat(e),U32.to_nat(out),k,C,D,bias,align,ratio),step,chosen)

def from_shift(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+out: U32,+w: F.W4,+sticky: Bool,+source: F.F64,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+r: Nat,+k: Nat,
    plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    +cap_power: {L.pow2(117n) == cap : Nat},half_power: {L.pow2(63n) == Nat.mul(half,base) : Nat},
    floor: N.le(U32.to_nat(4097),U32.to_nat(out)),headroom: N.lt(1n+U32.to_nat(out),base),
    left: Left.Lower<out,W.rank(w,base)>,+high: N.lt(W.rank(w,base),cap),+rank: {W.rank(w,base) == Nat.mul(n,L.pow2(k)) : Nat},
    lo: N.le(L.pow2(63n),n),dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    align: {Nat.add(U32.to_nat(out),k) == U32.to_nat(e) : Nat},ratio: Ledger.Exact(Nat.add(Nat.mul(n,d),r),d,U32.to_nat(e),C,D,bias),
    step: {source == F.round.go(F.u01(s),out,w,sticky) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  aligned(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,out,w,sticky,source,C,D,n,d,r,k,plan,cap_power,floor,headroom,left,high,rank,dp,Dp,fit,loss,align,ratio,step,
    Factor.exact(n,W.rank(w,base),k,cap,Nat.mul(half,base),lo,high,rank,cap_power,half_power))

def from_placed(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+source: F.F64,+C: Nat,+D: Nat,+d: Nat,+r: Nat,
    +plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    cap_power: {L.pow2(117n) == cap : Nat},half_power: {L.pow2(63n) == Nat.mul(half,base) : Nat},
    headroom: N.lt(1n+U32.to_nat(e),base),lo: N.le(L.pow2(63n),W.rank(w,base)),dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),
    loss: {sticky == Nat.is_lt(0n,r) : Bool},ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    placed: Left.Placed<base,limb,F.u01(s),source,e,w,sticky>) -> M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Pack.Plan{_,_,_,_,_,_,_,_,_,_,_,_,_,ceiling,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_} = plan
  Left.Placed{+out,+shift,exp,move,left,step} = placed
  (+floor,+align) = exp
  Shift.Shifted{rank,bound} = move
  +v = F.W4.shl(w,shift)
  +x = U32.to_nat(out)
  +k = U32.to_nat(shift)
  +le : N.le(x,U32.to_nat(e)) = (%align : N.le(x,_); N.le_add_right(x,k))
  +safe = N.lt_of_le_of_lt(1n+x,1n+U32.to_nat(e),base,le,headroom)
  +high = Cast.lt_right_at(W.rank(v,base),Nat.mul(limb,Wide.cube(base)),cap,Equal.sym(Nat,cap,Nat.mul(limb,Wide.cube(base)),ceiling),bound)
  from_shift(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,out,v,sticky,source,C,D,W.rank(w,base),d,r,k,plan,
    cap_power,half_power,floor,safe,left,high,rank,lo,dp,Dp,fit,loss,align,ratio,step)
