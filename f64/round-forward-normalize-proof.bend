import Base
import ./f64.bend as F
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-under-proof.bend as Low
import ./round-forward-left-proof.bend as Left
import ./round-forward-right-proof.bend as Right
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-normalize-right-proof.bend as Stable
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-under-proof.bend as Under
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./round-remainder-proof.bend as Rem
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def source_ratio(+base: Nat,+w: F.W4,+e: U32,+C: Nat,+D: Nat,+bias: Nat,
    ratio: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias)) -> Ledger.Exact(Replay.source(base,w,1n,0n),1n,U32.to_nat(e),C,D,bias):
  %Equal.sym(Nat,Replay.source(base,w,1n,0n),W.rank(w,base),Ledger.source_zero(W.rank(w,base))) : Ledger.Exact(_,1n,U32.to_nat(e),C,D,bias)
  ratio

def stable(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    head: {F.W4.msb(w) == Some{116} : Maybe<&2,U32>},nz: {F.W4.nz(w) == True{} : Bool},
    +floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+U32.to_nat(e),base),lo: N.le(L.pow2(116n),W.rank(w,base)),hi: N.lt(W.rank(w,base),lim),
    ratio: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias)) -> Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  +x = F.under(s,e,w,False{})
  +y = F.norm.go(F.Norm{s,e,w,False{}})
  +z = F.round.go(s,e,w,False{})
  Ledger.RoundedInput{e,w,1n,0n,False{},floor,room,source_ratio(base,w,e,C,D,bias,ratio),Left.Normal{lo},hi,{==},{==},{==},
    Equal.trans(F.F64,x,y,z,Under.unshifted(s,e,w,False{},Guard.not_lt(e,4097,floor)),Stable.straight(s,e,w,False{},nz,head))}

def right_room(+base: Nat,+e: U32,+top: U32,fit: N.le(116n,U32.to_nat(top)),width: N.lt(U32.to_nat(top),128n),
    room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base)) -> N.lt(1n+Nat.add(U32.to_nat(e),U32.to_nat(Word.amount(top))),base):
  +k = U32.to_nat(Word.amount(top))
  +t = U32.to_nat(top)
  +x = U32.to_nat(e)
  +a = Nat.add(x,k)
  +b = Nat.add(x,127n)
  +le : N.le(k,t) = (%Word.width(top,fit) : N.le(k,_); N.le_add_right(k,116n))
  N.lt_of_le_of_lt(1n+a,1n+b,base,N.add_le_add_left(k,127n,x,N.le_trans(k,t,127n,le,N.le_of_lt_succ(t,127n,width))),room)

def here_room(+base: Nat,+e: U32,room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base)) -> N.lt(1n+U32.to_nat(e),base):
  N.lt_of_le_of_lt(1n+U32.to_nat(e),1n+Nat.add(U32.to_nat(e),127n),base,N.le_add_right(U32.to_nat(e),127n),room)

def compare(cmp: Cmp,+base: Nat,+lim: Nat,+limit: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    +right_cap: {L.pow2(117n) == lim : Nat},range: Left.Range<base,limit>,word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),
    +upper: {lim == Nat.mul(limit,Wide.cube(base)) : Nat},+floor: N.le(4097n,U32.to_nat(e)),
    +lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),+hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),width: N.lt(U32.to_nat(top),128n),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),
    test: {Nat.cmp(U32.to_nat(top),116n) == cmp : Cmp},cross: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  match cmp:
    case LT{}:
      +small = Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(U32.to_nat(top),116n),LT{},test)
      +res = Left.exact(base,limit,s,e,w,False{},top,range,bp,floor,small,pos,head,lo,hi)
      Ledger.from_left(base,limit,lim,s,F.under(s,e,w,False{}),e,w,C,D,bias,Equal.sym(Nat,lim,Nat.mul(limit,Wide.cube(base)),upper),here_room(base,e,room),cross,res)
    case EQ{}:
      +t = U32.to_nat(top)
      +n = W.rank(w,base)
      +id = Rem.eq_cmp(t,116n,test)
      +word_id = L.u32_to_nat_inj(top,116,id)
      +h = Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{116},head,Equal.cong(U32,Maybe<&2,U32>,k => Some{k},top,116,word_id))
      +small : N.lt(n,L.pow2(117n)) = (%id : N.lt(n,L.pow2(1n+_)); hi)
      stable(base,lim,s,e,w,C,D,bias,h,Word.word_nz(base,w,bp,pos),floor,here_room(base,e,room),(%id : N.le(L.pow2(_),n); lo),
        Strict.lt_right_at(n,L.pow2(117n),lim,right_cap,small),cross)
    case GT{}:
      +t = U32.to_nat(top)
      +native = Equal.trans(Cmp,U32.cmp(top,116),Nat.cmp(t,116n),GT{},L.u32_cmp_nat(top,116),test)
      +large = Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(top,116),GT{},native)
      +le = N.le_of_lt(116n,t,Word.greater(top,116,large))
      Ledger.from_right(base,lim,s,e,w,False{},1n,0n,C,D,bias,floor,source_ratio(base,w,e,C,D,bias,cross),
        Right.exact(base,lim,s,e,top,w,False{},1n,0n,word,bp,{==},{==},{==},right_cap,right_room(base,e,top,le,width,room),head,pos,
          Guard.not_lt(e,4097,floor),large,lo,hi))

def at_band(+base: Nat,+lim: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    right_cap: {L.pow2(117n) == lim : Nat},range: Left.Range<base,limit>,word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),
    upper: {lim == Nat.mul(limit,Wide.cube(base)) : Nat},floor: N.le(4097n,U32.to_nat(e)),room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),
    +pos: N.lt(0n,W.rank(w,base)),cross: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias),band: Band.At<W.rank(w,base),F.W4.msb(w)>) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  match band:
    case Band.Unset{rank,seen}:
      Empty.absurd(Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>,N.lt_irrefl(0n)((%rank : N.lt(0n,_); pos)))
    case Band.Seen{+top,+t,idx,seen,lo,hi,width}:
      +x = U32.to_nat(top)
      +n = W.rank(w,base)
      compare(Nat.cmp(x,116n),base,lim,limit,s,e,top,w,C,D,bias,right_cap,range,word,bp,upper,floor,
        (%Equal.sym(Nat,x,t,idx) : N.le(L.pow2(_),n); lo),(%Equal.sym(Nat,x,t,idx) : N.lt(n,L.pow2(1n+_)); hi),
        room,(%Equal.sym(Nat,x,t,idx) : N.lt(_,128n); width),seen,pos,{==},cross)

def at(low: Bool,+base: Nat,+lim: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    right_cap: {L.pow2(117n) == lim : Nat},range: Left.Range<base,limit>,
    +word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Wide.square(base) : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat},
    bp: N.lt(0n,base),upper: {lim == Nat.mul(limit,Wide.cube(base)) : Nat},room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),min_room: N.lt(1n+U32.to_nat(4097),base),
    hi: N.lt(W.rank(w,base),L.pow2(118n)),pos: N.lt(0n,W.rank(w,base)),test: {U32.is_lt(e,4097) == low : Bool},
    cross: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias)) -> Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  match low:
    case True{}: Low.exact(base,lim,s,e,w,C,D,bias,word,square,cube,right_cap,bp,test,min_room,hi,cross)
    case False{}:
      +floor = N.le_of_not_lt(U32.to_nat(e),4097n,(%L.u32_is_lt_nat(e,4097) : {_ == False{} : Bool}; test))
      at_band(base,lim,limit,s,e,w,C,D,bias,right_cap,range,word,bp,upper,floor,room,pos,cross,Band.exact(base,w,word,square,cube))
