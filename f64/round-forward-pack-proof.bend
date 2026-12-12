import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-kept-proof.bend as Kept
import ./round-forward-carried-proof.bend as Carried
import ./round-forward-terminal-pack-proof.bend as Term
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-ledger-replay-proof.bend as Native
import ./round-forward-replay-proof.bend as Choose
import ./round-forward-selected-proof.bend as Select
import ./round-forward-left-proof.bend as Left
import ./round-forward-source-band-proof.bend as Source
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-pack-flags-proof.bend as Flags
import ./round-forward-pack-index-proof.bend as Index
import ./round-forward-output-window-proof.bend as Output
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-large-shift-proof.bend as Large
import ./decimal-printer-packed-proof.bend as Packed
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Plan<-base: Nat,-half: Nat,-radix: Nat,-limb: Nat,-cap: Nat,-bias: Nat,-mid: Nat,-coarse: Nat,-fine: Nat,-zp: Nat,-coef: Nat,-op: Nat> is Data:
  Plan{hidden: Nat,full: Nat,last: Nat,fmt: Kept.Format<base,radix,half,hidden,coarse,fine,mid,bias,zp,coef,op>,
    hidden_pos: N.lt(0n,hidden),word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),hp: N.lt(0n,half),twice: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    cut: {U32.to_nat(2097152) == limb : Nat},limb_power: {L.pow2(U32.to_nat(21)) == limb : Nat},limb_room: N.lt(limb,base),
    norm_limit: {cap == Nat.mul(limb,Wide.cube(base)) : Nat},block: {Nat.mul(base,base) == L.pow2(coarse) : Nat},
    hidden_limb: Nat,hidden_cut: {U32.to_nat(1048576) == hidden_limb : Nat},hidden_scale: {Nat.mul(hidden_limb,base) == hidden : Nat},
    bottom: {Nat.mul(hidden,L.pow2(coarse)) == L.pow2(116n) : Nat},top: {Nat.mul(full,L.pow2(coarse)) == cap : Nat},
    full_rank: {Nat.mul(limb,base) == full : Nat},full_bits: {Inc.decode(base,F.W2{2097152,0}) == full : Nat},
    next: {1n+last == full : Nat},spread: {Nat.double(hidden) == full : Nat},coef_rank: {1n+coef == Nat.double(full) : Nat},
    pred: {U32.to_nat(6143) == 1n+U32.to_nat(6142) : Nat},tie: {Nat.add(Nat.add(coarse,U32.to_nat(6142)),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat},
    zero_scale: {Nat.add(Nat.add(coarse,U32.to_nat(4097)),zp) == Nat.add(0n,Nat.add(1n,bias)) : Nat},coarse_pos: N.le(1n,coarse)}

def selected(keep: Bool,+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+n: Nat,+source: F.F64,+C: Nat,+D: Nat,+d: Nat,
    plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>,
    floor: N.le(U32.to_nat(4097),U32.to_nat(e)),headroom: N.lt(1n+U32.to_nat(e),base),+left: Source.Lower<e,n,d>,high: N.lt(n,Nat.mul(cap,d)),
    +dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    +inside: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),+rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    +cmp: {Nat.is_lt(m,Nat.mul(limb,base)) == keep : Bool},packed: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},Nat.is_lt(m,Nat.mul(limb,base))) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  match keep:
    case True{}:
      Plan{hidden,_,_,fmt,hp,+word,_,_,_,_,cut,_,_,_,_,hidden_limb,hidden_cut,hidden_scale,bottom,_,_,_,_,_,_,_,_,_,_} = plan
      +test = Nat.is_lt(m,hidden)
      +be = U32.sub(e,4096)
      +high_word = Flags.less_flag(base,a,b,2097152,m,limb,Nat.mul(limb,base),True{},word,cut,{==},rank,cmp)
      +tiny = Flags.less_flag(base,a,b,1048576,m,hidden_limb,hidden,test,word,hidden_cut,hidden_scale,rank,{==})
      +low = Source.selected_low(e,m,hidden,n,d,L.pow2(coarse),left,bottom,Large.product_positive(L.pow2(coarse),d,Field.pow2_pos(coarse),dp),inside)
      +route = Use.change_choice(F.u01(s),e,F.W2{a,b},source,Nat.is_lt(m,Nat.mul(limb,base)),True{},packed,cmp)
      Kept.put(U32.is_lt(be,2047),Nat.is_eq(m,0n),test,base,half,radix,s,e,a,b,m,hidden,n,source,C,D,d,bias,mid,coarse,fine,zp,coef,op,
        fmt,hp,floor,left,low,rank,{==},{==},{==},tiny,high_word,dp,Dp,ratio,inside,route)
    case False{}:
      Plan{hidden,+full,last,fmt,_,word,_,_,twice,_,_,_,_,_,_,_,_,_,_,top,full_rank,full_bits,next,spread,coefficient,pred,tie,_,_} = plan
      +out = U32.add(e,1)
      +be = U32.sub(out,4096)
      +grid = Nat.mul(L.pow2(coarse),d)
      +bounded = Source.selected_upper(m,full,last,n,d,L.pow2(coarse),cap,high,top,next,Large.product_positive(L.pow2(coarse),d,Field.pow2_pos(coarse),dp),inside)
      +full_test = Equal.trans(Bool,Nat.is_lt(m,full),Nat.is_lt(m,Nat.mul(limb,base)),False{},
        Equal.cong(Nat,Bool,j => Nat.is_lt(m,j),full,Nat.mul(limb,base),Equal.sym(Nat,Nat.mul(limb,base),full,full_rank)),cmp)
      +eq = Flags.cut_rank(m,full,bounded,full_test)
      +sel = Equal.cong(Nat,Bool,j => Bool.not(Cell.odd(j)),m,full,eq)
      +p = Output.parity(base,half,2097152,0,twice)
      +even_full = Equal.trans(Bool,Bool.not(Cell.odd(full)),Bool.not(Cell.odd(Inc.decode(base,F.W2{2097152,0}))),True{},
        Equal.cong(Nat,Bool,j => Bool.not(Cell.odd(j)),full,Inc.decode(base,F.W2{2097152,0}),Equal.sym(Nat,Inc.decode(base,F.W2{2097152,0}),full,full_bits)),
        Equal.sym(Bool,True{},Bool.not(Cell.odd(Inc.decode(base,F.W2{2097152,0}))),p))
      +ev = Equal.trans(Bool,Bool.not(Cell.odd(m)),Bool.not(Cell.odd(full)),True{},sel,even_full)
      +cell = Index.cell_at(Bool.not(Cell.odd(m)),True{},m,full,n,grid,grid,ev,eq,{==},inside)
      +route = Use.change_choice(F.u01(s),e,F.W2{a,b},source,Nat.is_lt(m,Nat.mul(limb,base)),False{},packed,cmp)
      Carried.put(U32.is_lt(be,2047),base,half,radix,s,e,a,b,full,hidden,n,source,C,D,d,bias,mid,coarse,fine,zp,coef,op,fmt,word,
        floor,headroom,left,{==},spread,pred,tie,coefficient,dp,Dp,ratio,cell,route)

def resolution(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+m: Nat,+n: Nat,+source: F.F64,+C: Nat,+D: Nat,+d: Nat,
    plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>,floor: N.le(U32.to_nat(4097),U32.to_nat(e)),
    headroom: N.lt(1n+U32.to_nat(e),base),left: Source.Lower<e,n,d>,high: N.lt(n,Nat.mul(cap,d)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    inside: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),whole: F.W2,
    rank: {Inc.decode(base,whole) == m : Nat},packed: {source == Near.carry_of(F.u01(s),e,whole,Nat.is_lt(m,Nat.mul(limb,base))) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  F.W2{a,b} = whole
  selected(Nat.is_lt(m,Nat.mul(limb,base)),base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op,s,e,a,b,m,n,source,C,D,d,
    plan,floor,headroom,left,high,dp,Dp,ratio,inside,rank,{==},packed)

def block_at(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>) -> {Nat.mul(base,base) == L.pow2(coarse) : Nat}:
  Plan{_,_,_,_,_,_,_,_,_,_,_,_,_,_,block,_,_,_,_,_,_,_,_,_,_,_,_,_,_} = plan
  block

def word_resolution(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+m: Nat,+w: F.W4,+source: F.F64,+C: Nat,+D: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    +plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>,floor: N.le(U32.to_nat(4097),U32.to_nat(e)),
    headroom: N.lt(1n+U32.to_nat(e),base),left: Left.Lower<e,W.rank(w,base)>,high: N.lt(W.rank(w,base),cap),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    step: {source == F.round.go(F.u01(s),e,w,sticky) : F.F64},
    inside: Replay.Input(base,w,d,r,m),resolved: Replay.Resolved<base,limb,F.u01(s),e,w,sticky,m>) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Replay.Resolved{+whole,rank,packed} = resolved
  +n = Replay.source(base,w,d,r)
  +ev = Bool.not(Cell.odd(m))
  +raw = Nat.mul(Nat.mul(base,base),d)
  +grid = Nat.mul(L.pow2(coarse),d)
  +block = block_at(base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op,plan)
  +cell = Index.cell_at(ev,ev,m,m,n,raw,grid,{==},{==},Equal.cong(Nat,Nat,k => Nat.mul(k,d),Nat.mul(base,base),L.pow2(coarse),block),inside)
  +target = Near.carry_of(F.u01(s),e,whole,Nat.is_lt(m,Nat.mul(limb,base)))
  +native = Equal.trans(F.F64,source,F.round.go(F.u01(s),e,w,sticky),target,step,packed)
  resolution(base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op,s,e,m,n,source,C,D,d,plan,floor,headroom,
    Source.from_word(base,e,w,d,r,left),Source.word_upper(base,cap,w,d,r,high,fit),dp,Dp,ratio,cell,whole,rank,native)

def from_choice(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+e: U32,+w: F.W4,+source: F.F64,+C: Nat,+D: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>,floor: N.le(U32.to_nat(4097),U32.to_nat(e)),
    headroom: N.lt(1n+U32.to_nat(e),base),left: Left.Lower<e,W.rank(w,base)>,high: N.lt(W.rank(w,base),cap),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.lt(r,d),ratio: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    step: {source == F.round.go(F.u01(s),e,w,sticky) : F.F64},choice: Choose.Chosen<base,limb,F.u01(s),e,w,sticky,d,r>) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Choose.Chosen{m,inside,resolved} = choice
  word_resolution(base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op,s,e,m,w,source,C,D,d,r,sticky,
    plan,floor,headroom,left,high,dp,Dp,fit,ratio,step,inside,resolved)

def exact(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+source: F.F64,+C: Nat,+D: Nat,Dp: N.lt(0n,D),normalized: Ledger.Normalized<base,cap,F.u01(s),source,C,D,bias>,
    +plan: Plan<base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op>) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  match normalized:
    case Ledger.Flushed{n,d,ratio,dp,fit,step}:
      Plan{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,zero_scale,coarse_pos} = plan
      Term.flush(s,C,D,n,d,coarse,U32.to_nat(4097),bias,zp,Nat.mul(coef,L.pow2(op)),radix,source,dp,Dp,ratio,zero_scale,coarse_pos,fit,step)
    case Ledger.RoundedInput{+e,+w,+d,+r,+sticky,floor,room,ratio,left,+high,+dp,+fit,loss,step}:
      Plan{_,_,_,_,_,word,bp,hp,twice,half_word,cut,power,limb_room,upper,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_} = plan
      from_choice(base,half,radix,limb,cap,bias,mid,coarse,fine,zp,coef,op,s,e,w,source,C,D,d,r,sticky,
        plan,floor,room,left,high,dp,Dp,fit,ratio,step,
        Native.exact(base,half,limb,cap,F.u01(s),e,w,sticky,d,r,word,twice,half_word,cut,power,upper,limb_room,high,bp,hp,dp,fit,loss))
