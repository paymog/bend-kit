import Base
import ./f64.bend as F
import ./add-normalize-left-proof.bend as Sticky
import ./add-normalize-exact-proof.bend as Exact
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-round-cell-proof.bend as Cell
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-normalize-right-proof.bend as Stable
import ./decimal-reader-cutoff-proof.bend as Guard
import ./round-remainder-proof.bend as Rem
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-cache-product-interval-proof.bend as LE
import ./decimal-under-proof.bend as Under
import ./round-forward-normalize-proof.bend as Norm
import ./round-forward-left-proof.bend as Left
import ./round-forward-right-proof.bend as Right
import ./round-forward-ledger-proof.bend as Ledger
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Shape<-base: Nat,-lim: Nat,-cap: Nat,-half: Nat> is Data:
  Shape{word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),half_word: {L.pow2(31n) == half : Nat},
    square: {L.pow2(64n) == Wide.square(base) : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat},capacity: {L.pow2(128n) == Wide.capacity(base) : Nat},
    ceiling: {L.pow2(117n) == cap : Nat},cut: {Nat.mul(lim,Wide.cube(base)) == cap : Nat},clear: {L.pow2(127n) == W.room(half,base) : Nat}}

def moved(+base: Nat,+cap: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,
    floor: N.le(4097n,U32.to_nat(e)),proof: Ledger.Normalized<base,cap,s,F.under(s,e,w,sticky),C,D,bias>) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  +x = F.under(s,e,w,sticky)
  +y = F.norm.go(F.Norm{s,e,w,sticky})
  %Under.unshifted(s,e,w,sticky,Guard.not_lt(e,4097,floor)) : Ledger.Normalized<base,cap,s,_,C,D,bias>
  proof

def power_le_at(less: Bool,+a: Nat,+b: Nat,le: N.le(a,b),flag: {Nat.is_lt(a,b) == less : Bool}) -> N.le(L.pow2(a),L.pow2(b)):
  match less:
    case True{}: N.le_of_lt(L.pow2(a),L.pow2(b),Field.pow2_lt(a,b,flag))
    case False{}:
      %N.le_antisymm(a,b,le,N.le_of_not_lt(a,b,flag)) : N.le(L.pow2(a),L.pow2(_))
      N.le_refl(L.pow2(a))

def top115_at(less: Bool,+top: Nat,+x: Nat,flag: {Nat.is_lt(top,115n) == less : Bool},hi: N.lt(top,116n),
    below: N.lt(x,L.pow2(1n+top)),above: N.le(L.pow2(115n),x)) -> {top == 115n : Nat}:
  match less:
    case False{}: N.le_antisymm(top,115n,N.le_of_lt_succ(top,115n,hi),N.le_of_not_lt(top,115n,flag))
    case True{}:
      +e = power_le_at(Nat.is_lt(1n+top,115n),1n+top,115n,N.succ_le_of_lt(top,115n,flag),{==})
      Empty.absurd({top == 115n : Nat},N.lt_irrefl(x)(N.lt_of_lt_of_le(x,L.pow2(1n+top),x,below,N.le_trans(L.pow2(1n+top),L.pow2(115n),x,e,above))))

def top115(+top: U32,+x: Nat,hi: N.lt(U32.to_nat(top),116n),below: N.lt(x,L.pow2(1n+U32.to_nat(top))),above: N.le(L.pow2(115n),x)) -> {top == 115 : U32}:
  L.u32_to_nat_inj(top,115,top115_at(Nat.is_lt(U32.to_nat(top),115n),U32.to_nat(top),x,{==},hi,below,above))

def top_shift(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),fit: N.lt(r,d),live: N.lt(0n,r),rank: N.lt(0n,W.rank(w,base)),
    +up: N.le(L.pow2(115n),W.rank(w,base)),before: N.lt(U32.to_nat(top),116n),+below: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),above: N.lt(4097n,U32.to_nat(e))) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  Shape{word,bp,half_word,_,_,_,ceiling,_,clear} = shape
  +x = W.rank(w,base)
  +i = U32.to_nat(top)
  +ix = top115_at(Nat.is_lt(i,115n),i,x,{==},before,below,up)
  +t = L.u32_to_nat_inj(top,115,ix)
  +high = Cast.lt_right_at(x,L.pow2(1n+U32.to_nat(top)),L.pow2(116n),
    Equal.cong(Nat,Nat,j => L.pow2(1n+j),i,115n,ix),below)
  +seen = Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{115},head,Equal.cong(U32,Maybe<&2,U32>,j => Some{j},top,115,t))
  +spare = W.clear(w,base,half,half_word,Cast.lt_right_at(x,L.pow2(127n),W.room(half,base),clear,
    N.lt_trans(x,L.pow2(116n),L.pow2(127n),high,Field.pow2_lt(116n,127n,{==}))))
  Sticky.placed(base,cap,s,e,w,d,r,C,D,bias,word,spare,ceiling,bp,room,dp,fit,live,rank,up,high,seen,cross,Sticky.decreased(e,above))

def exact_left(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+d: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,+floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),rank: N.lt(0n,W.rank(w,base)),
    before: N.lt(U32.to_nat(top),116n),lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,0n),d,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,False{}}),C,D,bias>:
  Shape{word,+bp,_,square,cube,capacity,ceiling,+cut,_} = shape
  +x = Nat.mul(lim,Wide.cube(base))
  range : Left.Range<base,lim> = Left.Range{word,bp,square,cube,capacity,Equal.trans(Nat,L.pow2(117n),cap,x,ceiling,Equal.sym(Nat,x,cap,cut))}
  moved(base,cap,s,e,w,False{},C,D,bias,floor,Exact.normalized(base,lim,cap,s,F.under(s,e,w,False{}),e,w,d,C,D,bias,cut,room,dp,cross,
    Left.exact(base,lim,s,e,w,False{},top,range,bp,floor,before,rank,head,lo,hi)))

def sticky_left(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),fit: N.lt(r,d),live: N.lt(0n,r),rank: N.lt(0n,W.rank(w,base)),
    before: N.lt(U32.to_nat(top),116n),below: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),gap: N.le(L.pow2(115n),W.rank(w,base)) & N.lt(4097n,U32.to_nat(e))) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  (up,above) = gap
  top_shift(base,lim,cap,half,s,e,w,top,d,r,C,D,bias,shape,room,dp,fit,live,rank,up,before,below,head,cross,above)
def left_at(sticky: Bool,+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    rank: N.lt(0n,W.rank(w,base)),before: N.lt(U32.to_nat(top),116n),lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    gap: {sticky == True{} : Bool} -> N.le(L.pow2(115n),W.rank(w,base)) & N.lt(4097n,U32.to_nat(e))) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  match sticky:
    case False{}:
      +r0 = N.le_antisymm(r,0n,N.le_of_not_lt(0n,r,Equal.sym(Bool,False{},Nat.is_lt(0n,r),loss)),N.zero_le(r))
      exact_left(base,lim,cap,half,s,e,w,top,d,C,D,bias,shape,floor,room,dp,rank,before,lo,hi,head,
        (%r0 : Ledger.Exact(Cell.source(base,w,d,_),d,U32.to_nat(e),C,D,bias); cross))
    case True{}:
      sticky_left(base,lim,cap,half,s,e,w,top,d,r,C,D,bias,shape,room,dp,fit,Equal.sym(Bool,True{},Nat.is_lt(0n,r),loss),rank,before,hi,head,cross,gap({==}))


def steady(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    pos: N.lt(0n,W.rank(w,base)),lo: N.le(L.pow2(116n),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(117n)),
    head: {F.W4.msb(w) == Some{116} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  Shape{_,bp,_,_,_,_,ceiling,_,_} = shape
  Ledger.RoundedInput{e,w,d,r,sticky,floor,room,cross,Left.Normal{lo},Cast.lt_right_at(W.rank(w,base),L.pow2(117n),cap,ceiling,hi),dp,fit,loss,
    Stable.straight(s,e,w,sticky,Word.word_nz(base,w,bp,pos),head)}

def right_at(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,+floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    pos: N.lt(0n,W.rank(w,base)),lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),width: N.lt(U32.to_nat(top),128n),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),test: {Nat.cmp(U32.to_nat(top),116n) == GT{} : Cmp}) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  Shape{word,bp,_,_,_,_,ceiling,_,_} = shape
  +large = Norm.larger_top(top,test)
  +le = N.le_of_lt(116n,U32.to_nat(top),Word.greater(top,116,large))
  moved(base,cap,s,e,w,sticky,C,D,bias,floor,Ledger.from_right(base,cap,s,e,w,sticky,d,r,C,D,bias,floor,cross,
    Right.exact(base,cap,s,e,top,w,sticky,d,r,word,bp,dp,fit,loss,ceiling,Norm.right_room(base,e,top,le,width,room),
      head,pos,Guard.not_lt(e,4097,floor),large,lo,hi)))

def compare(cmp: Cmp,+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+top: U32,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    gap: {sticky == True{} : Bool} -> N.le(L.pow2(115n),W.rank(w,base)) & N.lt(4097n,U32.to_nat(e)),test: {Nat.cmp(U32.to_nat(top),116n) == cmp : Cmp},
    band: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)) & N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))) & N.lt(U32.to_nat(top),128n)) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  match cmp:
    case LT{}:
      (lo,(hi,width)) = band
      +small = Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(U32.to_nat(top),116n),LT{},test)
      left_at(sticky,base,lim,cap,half,s,e,w,top,d,r,C,D,bias,shape,floor,Norm.here_room(base,e,room),dp,fit,loss,pos,small,lo,hi,head,cross,gap)
    case EQ{}:
      (lo,(hi,width)) = band
      +n = W.rank(w,base)
      +id = Rem.eq_cmp(U32.to_nat(top),116n,test)
      +word_id = L.u32_to_nat_inj(top,116,id)
      +h = Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{116},head,Equal.cong(U32,Maybe<&2,U32>,k => Some{k},top,116,word_id))
      +small = Cast.lt_right_at(n,L.pow2(1n+U32.to_nat(top)),L.pow2(117n),Equal.cong(Nat,Nat,j => L.pow2(1n+j),U32.to_nat(top),116n,id),hi)
      +bottom = LE.le_left_at(L.pow2(116n),L.pow2(U32.to_nat(top)),n,
        Equal.cong(Nat,Nat,L.pow2,116n,U32.to_nat(top),Equal.sym(Nat,U32.to_nat(top),116n,id)),lo)
      steady(base,lim,cap,half,s,e,w,sticky,d,r,C,D,bias,shape,floor,Norm.here_room(base,e,room),dp,fit,loss,pos,bottom,small,h,cross)
    case GT{}:
      (lo,(hi,width)) = band
      right_at(base,lim,cap,half,s,e,w,top,sticky,d,r,C,D,bias,shape,floor,room,dp,fit,loss,pos,lo,hi,width,head,cross,test)

def band_at(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +pos: N.lt(0n,W.rank(w,base)),cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    gap: {sticky == True{} : Bool} -> N.le(L.pow2(115n),W.rank(w,base)) & N.lt(4097n,U32.to_nat(e)),band: Band.At<W.rank(w,base),F.W4.msb(w)>) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  match band:
    case Band.Unset{zero,seen}:
      Empty.absurd(Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>,N.lt_irrefl(0n)((%zero : N.lt(0n,_); pos)))
    case Band.Seen{+top,t,idx,seen,lo,hi,width}:
      compare(Nat.cmp(U32.to_nat(top),116n),base,lim,cap,half,s,e,w,top,sticky,d,r,C,D,bias,shape,floor,room,dp,fit,loss,pos,seen,cross,gap,{==},
        Norm.band_index(U32.to_nat(top),t,W.rank(w,base),idx,lo,hi,width))

def exact(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    shape: Shape<base,lim,cap,half>,floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    pos: N.lt(0n,W.rank(w,base)),cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    gap: {sticky == True{} : Bool} -> N.le(L.pow2(115n),W.rank(w,base)) & N.lt(4097n,U32.to_nat(e))) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,sticky}),C,D,bias>:
  Shape{+word,bp,half_word,+square,+cube,capacity,ceiling,cut,clear} = shape
  +sq = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  +cu = Equal.trans(Nat,L.pow2(96n),Wide.cube(base),Nat.mul(Nat.mul(base,base),base),cube,{==})
  band_at(base,lim,cap,half,s,e,w,sticky,d,r,C,D,bias,Shape{word,bp,half_word,square,cube,capacity,ceiling,cut,clear},
    floor,room,dp,fit,loss,pos,cross,gap,Band.exact(base,w,word,sq,cu))
