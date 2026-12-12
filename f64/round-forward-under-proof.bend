import Base
import ./f64.bend as F
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-left-proof.bend as Left
import ./round-forward-floor-proof.bend as Floor
import ./decimal-under-proof.bend as Under
import ./decimal-reader-under-ratio-proof.bend as Ratio
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-fast-floor-proof.bend as Cast
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def absent(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+q: F.W4,+lost: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    pos: N.lt(0n,d),fit: N.lt(r,d),exact: Ledger.Exact(n,d,U32.to_nat(4097),C,D,bias),balance: {Replay.source(base,q,d,r) == n : Nat},
    step: {source == F.norm.go(F.Norm{s,4097,q,lost}) : F.F64},rank: {W.rank(q,base) == 0n : Nat},seen: {F.W4.msb(q) == None{} : Maybe<&2,U32>}) ->
    Ledger.Normalized<base,lim,s,source,C,D,bias>:
  +x = W.rank(q,base)
  +v = Nat.add(Nat.mul(x,d),r)
  +eq = Equal.trans(Nat,v,Nat.add(Nat.mul(0n,d),r),r,Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(t,d),r),x,0n,rank),{==})
  +moved = Equal.trans(Nat,n,v,r,Equal.sym(Nat,v,n,balance),eq)
  Ledger.Flushed{n,d,exact,pos,(%Equal.sym(Nat,n,r,moved) : N.lt(_,d); fit),
    Equal.trans(F.F64,source,F.norm.go(F.Norm{s,4097,q,lost}),F.F64.zero.sign(s),step,Floor.no_top(F.W4.nz(q),s,q,lost,seen))}

def floor_step(+base: Nat,+s: U32,+source: F.F64,+q: F.W4,+lost: Bool,+top: U32,
    bp: N.lt(0n,base),step: {source == F.norm.go(F.Norm{s,4097,q,lost}) : F.F64},seen: {F.W4.msb(q) == Some{top} : Maybe<&2,U32>},
    positive: N.lt(0n,W.rank(q,base)),le: N.le(U32.to_nat(top),116n)) -> {source == F.round.go(s,4097,q,lost) : F.F64}:
  +i = U32.to_nat(top)
  +round = Floor.floor_nonzero(Nat.is_lt(i,116n),s,top,q,lost,Word.word_nz(base,q,bp,positive),seen,le,{==})
  Equal.trans(F.F64,source,F.norm.go(F.Norm{s,4097,q,lost}),F.round.go(s,4097,q,lost),step,round)

def floor_ready(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+q: F.W4,+lost: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,+e: U32,
    pos: N.lt(0n,d),fit: N.lt(r,d),loss: {lost == Nat.is_lt(0n,r) : Bool},bound: N.lt(W.rank(q,base),lim),
    exact: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),balance: {Replay.source(base,q,d,r) == n : Nat},
    floor: N.le(4097n,U32.to_nat(e)),same: {e == 4097 : U32},min_room: N.lt(1n+U32.to_nat(e),base),
    step: {source == F.round.go(s,e,q,lost) : F.F64}) -> Ledger.Normalized<base,lim,s,source,C,D,bias>:
  Ledger.RoundedInput{e,q,d,r,lost,floor,min_room,Ledger.rank_at(n,Replay.source(base,q,d,r),d,U32.to_nat(e),C,D,bias,balance,exact),
    Left.Floor{same},bound,pos,fit,loss,step}

def present(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+q: F.W4,+lost: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,+top: U32,
    bp: N.lt(0n,base),pos: N.lt(0n,d),fit: N.lt(r,d),loss: {lost == Nat.is_lt(0n,r) : Bool},bound: N.lt(W.rank(q,base),lim),
    exact: Ledger.Exact(n,d,U32.to_nat(4097),C,D,bias),balance: {Replay.source(base,q,d,r) == n : Nat},
    min_room: N.lt(1n+U32.to_nat(4097),base),
    step: {source == F.norm.go(F.Norm{s,4097,q,lost}) : F.F64},seen: {F.W4.msb(q) == Some{top} : Maybe<&2,U32>},
    positive: N.lt(0n,W.rank(q,base)),le: N.le(U32.to_nat(top),116n)) -> Ledger.Normalized<base,lim,s,source,C,D,bias>:
  floor_ready(base,lim,s,source,q,lost,n,d,r,C,D,bias,4097,pos,fit,loss,bound,exact,balance,N.le_refl(4097n),{==},min_room,
    floor_step(base,s,source,q,lost,top,bp,step,seen,positive,le))

def at_band(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+q: F.W4,+lost: Bool,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    cap: {L.pow2(117n) == lim : Nat},bp: N.lt(0n,base),pos: N.lt(0n,d),fit: N.lt(r,d),loss: {lost == Nat.is_lt(0n,r) : Bool},
    +bound: N.lt(W.rank(q,base),lim),exact: Ledger.Exact(n,d,U32.to_nat(4097),C,D,bias),balance: {Replay.source(base,q,d,r) == n : Nat},
    min_room: N.lt(1n+U32.to_nat(4097),base),
    step: {source == F.norm.go(F.Norm{s,4097,q,lost}) : F.F64},band: Band.At<W.rank(q,base),F.W4.msb(q)>) ->
    Ledger.Normalized<base,lim,s,source,C,D,bias>:
  match band:
    case Band.Unset{rank,seen}: absent(base,lim,s,source,q,lost,n,d,r,C,D,bias,pos,fit,exact,balance,step,rank,seen)
    case Band.Seen{+top,+t,index,seen,+lo,hi,room}:
      +q_rank = W.rank(q,base)
      +i = U32.to_nat(top)
      +positive = N.lt_of_lt_of_le(0n,L.pow2(t),q_rank,Field.pow2_pos(t),lo)
      +upper = Cast.lt_right_at(q_rank,lim,L.pow2(117n),Equal.sym(Nat,L.pow2(117n),lim,cap),bound)
      +small = Floor.top_limit(Nat.is_lt(t,117n),q_rank,t,{==},lo,upper)
      +le : N.le(i,116n) = (%Equal.sym(Nat,i,t,index) : N.le(_,116n); small)
      present(base,lim,s,source,q,lost,n,d,r,C,D,bias,top,bp,pos,fit,loss,bound,exact,balance,min_room,step,seen,positive,le)

def shift_ratio(+x: Nat,+k: Nat,+floor: Nat,+n: Nat,+C: Nat,+D: Nat,+bias: Nat,
    align: {Nat.add(x,k) == floor : Nat},exact: Ledger.Exact(n,1n,x,C,D,bias)) -> Ledger.Exact(n,L.pow2(k),floor,C,D,bias):
  +d = L.pow2(k)
  +power = L.pow2(bias)
  +mid = Nat.mul(C,Nat.mul(Nat.mul(d,1n),power))
  +target = Nat.mul(C,Nat.mul(d,power))
  Equal.trans(Nat,Nat.mul(Nat.mul(n,L.pow2(floor)),D),mid,target,Ratio.preserve(x,k,floor,n,1n,C,D,bias,align,exact),
    Equal.cong(Nat,Nat,q => Nat.mul(C,Nat.mul(q,power)),Nat.mul(d,1n),d,N.mul_one(d)))

def from_shift(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    +word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    +cap: {L.pow2(117n) == lim : Nat},bp: N.lt(0n,base),
    +align: {Nat.add(U32.to_nat(e),U32.to_nat(U32.sub(4097,e))) == U32.to_nat(4097) : Nat},
    min_room: N.lt(1n+U32.to_nat(4097),base),
    small: N.le(1n,U32.to_nat(U32.sub(4097,e))),hi: N.lt(W.rank(w,base),L.pow2(118n)),
    exact: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias),shift: Under.Shifted<base,s,e,w,False{}>) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  Under.Shifted{+q,+lost,+r,+balance,fit,loss,step} = shift
  +k = U32.to_nat(U32.sub(4097,e))
  +n = W.rank(w,base)
  +den = L.pow2(k)
  +proof = shift_ratio(U32.to_nat(e),k,U32.to_nat(4097),n,C,D,bias,align,exact)
  at_band(base,lim,s,F.under(s,e,w,False{}),q,lost,n,den,r,C,D,bias,cap,bp,Field.pow2_pos(k),fit,loss,
    Floor.adjust_bound(W.rank(q,base),n,r,k,117n,lim,balance,cap,small,hi),proof,balance,min_room,step,Band.exact(base,q,word,square,cube))

def positive_shift(+x: Nat,k: Nat,+floor: Nat,eq: {Nat.add(x,k) == floor : Nat},hi: N.lt(x,floor)) -> N.le(1n,k):
  match k:
    case 0n:
      +same = Equal.trans(Nat,x,Nat.add(x,0n),floor,N.add_zero_sym(x),eq)
      Empty.absurd(N.le(1n,0n),N.lt_irrefl(x)((%Equal.sym(Nat,x,floor,same) : N.lt(x,_); hi)))
    case 1n+t: N.zero_le(t)

def exact(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    +word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    cap: {L.pow2(117n) == lim : Nat},+bp: N.lt(0n,base),+test: {U32.is_lt(e,4097) == True{} : Bool},
    min_room: N.lt(1n+U32.to_nat(4097),base),hi: N.lt(W.rank(w,base),L.pow2(118n)),cross: Ledger.Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,False{}),C,D,bias>:
  +x = U32.to_nat(e)
  +a = U32.sub(4097,e)
  +k = U32.to_nat(a)
  +floor = U32.to_nat(4097)
  +lt : N.lt(x,floor) = (%L.u32_is_lt_nat(e,4097) : {_ == True{} : Bool}; test)
  +le = N.le_of_lt(x,floor,lt)
  +align = L.u32_sub_prefix(4097,e,floor,le,{==})
  +pl = positive_shift(x,k,floor,align,lt)
  from_shift(base,lim,s,e,w,C,D,bias,word,square,cube,cap,bp,align,min_room,pl,hi,cross,Under.shifted(base,s,e,w,False{},test,word,bp))
