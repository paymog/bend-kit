import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-pack-proof.bend as Pack
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-left-proof.bend as Left
import ./round-forward-normalize-proof.bend as Normal
import ./decimal-reader-normalize-right-proof.bend as Stable
import ./div-under-proof.bend as Under
import ./div-left-pack-proof.bend as LeftPack
import ./decimal-under-proof.bend as Entry
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-left-proof.bend as Power
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-floor-proof.bend as Cast
import ./round-remainder-proof.bend as Rem
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Format<-base: Nat,-half: Nat,-radix: Nat,-limb: Nat,-cap: Nat,-bias: Nat,-mid: Nat,-zp: Nat,-coef: Nat,-op: Nat> is Data:
  Format{plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,range: Left.Range<base,limb>,
    cap: {L.pow2(117n) == cap : Nat},half: {L.pow2(63n) == Nat.mul(half,base) : Nat},min_room: N.lt(1n+U32.to_nat(4097),base)}

def stable(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,+bias: Nat,
    +floor: N.le(U32.to_nat(4097),U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),
    dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    lo: N.le(L.pow2(116n),W.rank(w,base)),hi: N.lt(W.rank(w,base),lim),nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{116} : Maybe<&2,U32>},ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,sticky),C,D,bias>:
  +x = F.under(s,e,w,sticky)
  +y = F.norm.go(F.Norm{s,e,w,sticky})
  +z = F.round.go(s,e,w,sticky)
  Ledger.RoundedInput{e,w,d,r,sticky,floor,room,ratio,Left.Normal{lo},hi,dp,fit,loss,
    Equal.trans(F.F64,x,y,z,Entry.unshifted(s,e,w,sticky,Guard.not_lt(e,4097,floor)),Stable.straight(s,e,w,sticky,nz,head))}

def normal(cmp: Cmp,+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,+top: U32,+t: Nat,
    fmt: Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>, +floor: N.le(U32.to_nat(4097),U32.to_nat(e)),
    room: N.lt(1n+U32.to_nat(e),base),low: N.le(L.pow2(63n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(117n)),
    +pos: N.lt(0n,W.rank(w,base)),dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +test: {Nat.cmp(t,116n) == cmp : Cmp},+idx: {U32.to_nat(top) == t : Nat},head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    lo: N.le(L.pow2(t),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+t)),ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)):
  match cmp:
    case LT{}:
      Format{plan,+range,cap_power,half_power,_} = fmt
      Left.Range{_,bp,_,_,_,_} = range
      +small : N.lt(U32.to_nat(top),116n) = (%Equal.sym(Nat,U32.to_nat(top),t,idx) : N.lt(_,116n);
        Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(t,116n),LT{},test))
      LeftPack.from_placed(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,w,sticky,F.under(F.u01(s),e,w,sticky),C,D,d,r,
        plan,cap_power,half_power,room,low,dp,Dp,fit,loss,ratio,Left.exact(base,limb,F.u01(s),e,w,sticky,top,range,bp,floor,small,pos,head,
          (%Equal.sym(Nat,U32.to_nat(top),t,idx) : N.le(L.pow2(_),W.rank(w,base)); lo),
          (%Equal.sym(Nat,U32.to_nat(top),t,idx) : N.lt(W.rank(w,base),L.pow2(1n+_)); hi)))
    case EQ{}:
      Format{plan,range,cap_power,_,_} = fmt
      Left.Range{_,bp,_,_,_,_} = range
      +id = Rem.eq_cmp(t,116n,test)
      +at = L.u32_to_nat_inj(top,116,Equal.trans(Nat,U32.to_nat(top),t,116n,idx,id))
      +h = Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{116},head,Equal.cong(U32,Maybe<&2,U32>,k => Some{k},top,116,at))
      +bound : N.le(L.pow2(116n),W.rank(w,base)) = (%id : N.le(L.pow2(_),W.rank(w,base)); lo)
      Pack.exact(base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op,s,F.under(F.u01(s),e,w,sticky),C,D,Dp,
        stable(base,cap,F.u01(s),e,w,sticky,C,D,d,r,bias,floor,room,dp,fit,loss,bound,
          Cast.lt_right_at(W.rank(w,base),L.pow2(117n),cap,cap_power,high),Word.word_nz(base,w,bp,pos),h,ratio),plan)
    case GT{}:
      +x = W.rank(w,base)
      +too_big = Rem.reverse_lt(t,116n,test)
      +le = N.succ_le_of_lt(116n,t,too_big)
      +p = L.pow2(117n)
      +q = L.pow2(t)
      +bound = N.le_trans(p,q,x,Power.power_le(Nat.is_lt(117n,t),117n,t,{==},le),lo)
      Empty.absurd(M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)),
        N.lt_irrefl(p)(N.lt_of_le_of_lt(p,x,p,bound,high)))

def from_band(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,
    fmt: Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,floor: N.le(U32.to_nat(4097),U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),
    low: N.le(L.pow2(63n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(117n)),+pos: N.lt(0n,W.rank(w,base)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),band: Band.At<W.rank(w,base),F.W4.msb(w)>) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)):
  match band:
    case Band.Unset{rank,_}:
      Empty.absurd(M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)),
        N.lt_irrefl(0n)((%rank : N.lt(0n,_); pos)))
    case Band.Seen{top,+t,idx,head,lo,hi,_}:
      normal(Nat.cmp(t,116n),base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,w,sticky,C,D,d,r,top,t,fmt,floor,room,low,high,pos,dp,Dp,fit,loss,{==},
        idx,head,lo,hi,ratio)

def low_route(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,
    fmt: Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,high: N.lt(W.rank(w,base),L.pow2(117n)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},+test: {U32.is_lt(e,4097) == True{} : Bool},
    ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)):
  Format{plan,range,+cap_power,_,min_room} = fmt
  Left.Range{+word,+bp,square,cube,_,_} = range
  +hi = Cast.lt_right_at(W.rank(w,base),L.pow2(117n),cap,cap_power,high)
  +two = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  +three = Equal.trans(Nat,L.pow2(96n),Wide.cube(base),Nat.mul(Nat.mul(base,base),base),cube,{==})
  normalized = Under.exact(base,cap,F.u01(s),e,w,sticky,d,r,C,D,bias,word,two,three,cap_power,bp,dp,fit,loss,test,min_room,hi,ratio)
  Pack.exact(base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op,s,F.under(F.u01(s),e,w,sticky),C,D,Dp,normalized,plan)

def high_route(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,
    +fmt: Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),
    +low: N.le(L.pow2(63n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(117n)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},test: {U32.is_lt(e,4097) == False{} : Bool},
    ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)):
  Format{_,range,_,_,_} = fmt
  Left.Range{+word,_,+square,cube,_,_} = range
  +floor = Normal.exponent_floor(e,4097,test)
  +pos = N.lt_of_lt_of_le(0n,L.pow2(63n),W.rank(w,base),Field.pow2_pos(63n),low)
  +two = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  +three = Equal.trans(Nat,L.pow2(96n),Wide.cube(base),Nat.mul(Nat.mul(base,base),base),cube,{==})
  band = Band.exact(base,w,word,two,three)
  from_band(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,w,sticky,C,D,d,r,fmt,floor,Normal.here_room(base,e,room),
    low,high,pos,dp,Dp,fit,loss,ratio,band)

def exact(small: Bool,+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+d: Nat,+r: Nat,
    fmt: Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),
    low: N.le(L.pow2(63n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(117n)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},+test: {U32.is_lt(e,4097) == small : Bool},
    ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,F.under(F.u01(s),e,w,sticky)):
  match small:
    case True{}: low_route(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,w,sticky,C,D,d,r,fmt,high,dp,Dp,fit,loss,test,ratio)
    case False{}: high_route(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,w,sticky,C,D,d,r,fmt,room,low,high,dp,Dp,fit,loss,test,ratio)
