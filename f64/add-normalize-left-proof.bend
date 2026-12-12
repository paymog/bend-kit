import Base
import ./f64.bend as F
import ./add-left-residue-proof.bend as Repair
import ./add-left-word-proof.bend as Word
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-round-cell-proof.bend as Cell
import ./decimal-reader-left-route-proof.bend as Route
import ./decimal-reader-right-route-proof.bend as NZ
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-printer-offset-proof.bend as Exp
import ./decimal-under-proof.bend as Under
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-printer-packed-proof.bend as Packed
import ./round-forward-left-proof.bend as Left
import ./round-forward-ledger-proof.bend as Ledger
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def double_le(+a: Nat,+b: Nat,+le: N.le(a,b)) -> N.le(Nat.double(a),Nat.double(b)):
  +x = Nat.add(a,a)
  +y = Nat.add(b,b)
  Cast.le_left_at(Nat.double(a),x,Nat.double(b),N.double_eq_add(a),
    Cast.le_right_at(x,y,Nat.double(b),Equal.sym(Nat,Nat.double(b),y,N.double_eq_add(b)),N.add_le_add(a,a,b,b,le,le)))

def extend_range(bit: Bool,+n: Nat,+lo: Nat,+hi: Nat,bottom: N.le(lo,n),below: N.lt(1n+n,hi)) ->
    N.le(lo,Bool.pick(Nat,bit,1n+n,n)) & N.lt(Bool.pick(Nat,bit,1n+n,n),hi):
  match bit:
    case True{}: (N.le_trans(lo,n,1n+n,bottom,N.le_succ(n)),below)
    case False{}: (bottom,N.lt_trans(n,1n+n,hi,N.lt_succ_self(n),below))

def bit_range(bit: Bool,+q: Nat,+low: Nat,+high: Nat,lo: N.le(low,q),hi: N.lt(q,high)) ->
    N.le(Nat.double(low),L.bit(bit,q)) & N.lt(L.bit(bit,q),Nat.double(high)):
  match bit:
    case True{}:
      extend_range(True{},Nat.double(q),Nat.double(low),Nat.double(high),double_le(low,q,lo),
        N.lt_of_lt_of_le(1n+Nat.double(q),Nat.double(1n+q),Nat.double(high),N.lt_succ_self(Nat.double(q)),double_le(1n+q,high,N.succ_le_of_lt(q,high,hi))))
    case False{}:
      extend_range(False{},Nat.double(q),Nat.double(low),Nat.double(high),double_le(low,q,lo),
        N.lt_of_lt_of_le(1n+Nat.double(q),Nat.double(1n+q),Nat.double(high),N.lt_succ_self(Nat.double(q)),double_le(1n+q,high,N.succ_le_of_lt(q,high,hi))))

def bounds_at(+q: Nat,+low: Nat,+high: Nat,+l: Nat,+h: Nat,
    lo: {Nat.double(low) == l : Nat},hi: {Nat.double(high) == h : Nat},proof: N.le(Nat.double(low),q) & N.lt(q,Nat.double(high))) ->
    N.le(l,q) & N.lt(q,h):
  (p,r) = proof
  (Cast.le_left_at(l,Nat.double(low),q,Equal.sym(Nat,Nat.double(low),l,lo),p),Strict.lt_right_at(q,Nat.double(high),h,hi,r))

def range_at(+bit: Bool,+q: Nat,lo: N.le(L.pow2(115n),q),hi: N.lt(q,L.pow2(116n))) ->
    N.le(L.pow2(116n),L.bit(bit,q)) & N.lt(L.bit(bit,q),L.pow2(117n)):
  bounds_at(L.bit(bit,q),L.pow2(115n),L.pow2(116n),L.pow2(116n),L.pow2(117n),Packed.power_double(115n),Packed.power_double(116n),
    bit_range(bit,q,L.pow2(115n),L.pow2(116n),lo,hi))

def finished(+base: Nat,+cap: Nat,+s: U32,+e: U32,+out: U32,+w: F.W4,+q: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+t: Nat,+n: Nat,+C: Nat,+D: Nat,+bias: Nat,
    floor: N.le(4097n,U32.to_nat(out)),room: N.lt(1n+U32.to_nat(out),base),at: {Nat.add(U32.to_nat(out),1n) == U32.to_nat(e) : Nat},
    pos: N.lt(0n,d),fit: N.lt(t,d),low: N.le(L.pow2(116n),W.rank(q,base)),high: N.lt(W.rank(q,base),cap),
    physical: {Cell.source(base,q,d,t) == Nat.mul(n,2n) : Nat},cross: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    step: {F.norm.go(F.Norm{s,e,w,True{}}) == F.round.go(s,out,q,sticky) : F.F64},loss: {sticky == Nat.is_lt(0n,t) : Bool}) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  Ledger.RoundedInput{out,q,d,t,sticky,floor,room,
    Ledger.rank_at(Nat.mul(n,2n),Cell.source(base,q,d,t),d,U32.to_nat(out),C,D,bias,physical,Repair.ledger(n,d,U32.to_nat(e),U32.to_nat(out),C,D,bias,at,cross)),
    Left.Normal{low},high,pos,fit,loss,step}

def at_bit(+bit: Bool,+base: Nat,+cap: Nat,+s: U32,+e: U32,+out: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+t: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},clear: {W.top_u32(W.high_word(w)) == False{} : Bool},ceiling: {L.pow2(117n) == cap : Nat},
    floor: N.le(4097n,U32.to_nat(out)),room: N.lt(1n+U32.to_nat(out),base),at: {Nat.add(U32.to_nat(out),1n) == U32.to_nat(e) : Nat},
    dp: N.lt(0n,d),fit: N.lt(t,d),
    bounds: N.le(L.pow2(116n),L.bit(bit,W.rank(w,base))) & N.lt(L.bit(bit,W.rank(w,base)),L.pow2(117n)),
    cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    exact: {Nat.add(Nat.mul(L.bit(bit,W.rank(w,base)),d),t) == Nat.mul(Cell.source(base,w,d,r),2n) : Nat},
    step: {F.norm.go(F.Norm{s,e,w,True{}}) == F.round.go(s,out,W.append_bit(bit,w),sticky) : F.F64},loss: {sticky == Nat.is_lt(0n,t) : Bool}) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  (lo,hi) = bounds
  +x = W.rank(w,base)
  +v = L.bit(bit,x)
  +q = W.append_bit(bit,w)
  +z = W.rank(q,base)
  +bal = Word.rank(bit,base,w,word,clear)
  +a : N.le(L.pow2(116n),z) = Cast.le_right_at(L.pow2(116n),v,z,Equal.sym(Nat,z,v,bal),lo)
  +b : N.lt(z,cap) = (%Equal.sym(Nat,z,v,bal) : N.lt(_,cap); %ceiling : N.lt(v,_); hi)
  +n = Cell.source(base,w,d,r)
  +total = Nat.mul(n,2n)
  +transport = Equal.trans(Nat,Cell.source(base,q,d,t),Nat.add(Nat.mul(v,d),t),total,
    Equal.cong(Nat,Nat,p => Nat.add(Nat.mul(p,d),t),z,v,bal),exact)
  finished(base,cap,s,e,out,w,q,sticky,d,r,t,n,C,D,bias,floor,room,at,dp,fit,a,b,transport,cross,step,loss)

def doubled_live(+r: Nat,live: N.lt(0n,r)) -> {True{} == Nat.is_lt(0n,Nat.double(r)) : Bool}:
  +t = Nat.double(r)
  +nonzero = Strict.lt_right_at(0n,Nat.add(r,r),t,Equal.sym(Nat,t,Nat.add(r,r),N.double_eq_add(r)),N.lt_of_lt_of_le(0n,r,Nat.add(r,r),live,N.le_add_right(r,r)))
  Equal.sym(Bool,Nat.is_lt(0n,t),True{},nonzero)

def split(+base: Nat,+cap: Nat,+s: U32,+e: U32,+out: U32,+w: F.W4,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},clear: {W.top_u32(W.high_word(w)) == False{} : Bool},ceiling: {L.pow2(117n) == cap : Nat},
    floor: N.le(4097n,U32.to_nat(out)),room: N.lt(1n+U32.to_nat(out),base),at: {Nat.add(U32.to_nat(out),1n) == U32.to_nat(e) : Nat},
    dp: N.lt(0n,d),low: N.le(L.pow2(115n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(116n)),
    cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),live: N.lt(0n,r),
    step: {F.norm.go(F.Norm{s,e,w,True{}}) == F.round.go(s,out,F.W4.shl1(w),True{}) : F.F64},residue: Repair.Split<r,d>) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  match residue:
    case Repair.Below{fit}:
      +t = Nat.double(r)
      at_bit(False{},base,cap,s,e,out,w,True{},d,r,t,C,D,bias,word,clear,ceiling,floor,room,at,dp,fit,range_at(False{},W.rank(w,base),low,high),cross,
        Repair.double_rank(W.rank(w,base),r,d),step,doubled_live(r,live))
    case Repair.Above{+t,fit,eq}:
      +q = F.W4.shl1(w)
      +v = F.norm.go(F.Norm{s,e,w,True{}})
      +flag = Nat.is_lt(0n,t)
      at_bit(True{},base,cap,s,e,out,w,flag,d,r,t,C,D,bias,word,clear,ceiling,floor,room,at,dp,fit,range_at(True{},W.rank(w,base),low,high),cross,
        Repair.carry_rank(W.rank(w,base),r,d,t,eq),Equal.trans(F.F64,v,F.round.go(s,out,q,True{}),F.round.go(s,out,F.W4.set0(q),flag),step,Word.round(s,out,q,flag)),{==})

def native_step(+base: Nat,+s: U32,+e: U32,+w: F.W4,bp: N.lt(0n,base),live: N.lt(0n,W.rank(w,base)),
    head: {F.W4.msb(w) == Some{115} : Maybe<&2,U32>},
    proof: N.le(4097n,U32.to_nat(e)) & {U32.is_le(1,U32.sub(e,4097)) == True{} : Bool} & {U32.to_nat(U32.sub(e,1)) == U32.to_nat(U32.sub(e,1)) : Nat}) ->
    {F.norm.go(F.Norm{s,e,w,True{}}) == F.round.go(s,U32.sub(e,1),F.W4.shl1(w),True{}) : F.F64}:
  (floor,fit,exp) = proof
  +above = Guard.not_lt(e,4097,floor)
  +x = F.under(s,e,w,True{})
  +y = F.norm.go(F.Norm{s,e,w,True{}})
  +out = U32.sub(e,1)
  +mid = F.round.go(s,out,F.W4.shl(w,1),True{})
  +goal = F.round.go(s,out,F.W4.shl1(w),True{})
  Equal.trans(F.F64,y,x,goal,Equal.sym(F.F64,x,y,Under.unshifted(s,e,w,True{},above)),
    Equal.trans(F.F64,x,mid,goal,Route.enter(s,e,115,w,True{},above,NZ.word_nz(base,w,bp,live),head,{==},{==},fit),
      Equal.cong(F.W4,F.F64,q => F.round.go(s,out,q,True{}),F.W4.shl(w,1),F.W4.shl1(w),Word.shift_one(w))))

def decreased(+e: U32,+above: N.lt(4097n,U32.to_nat(e))) ->
    N.le(4097n,U32.to_nat(U32.sub(e,1))) & {Nat.add(U32.to_nat(U32.sub(e,1)),1n) == U32.to_nat(e) : Nat}:
  +x = U32.to_nat(e)
  +y = U32.to_nat(U32.sub(e,1))
  +sum = Exp.difference(e,1,N.le_trans(1n,4097n,x,{==},N.le_of_lt(4097n,x,above)))
  +front = Equal.trans(Nat,1n+y,Nat.add(y,1n),x,N.add_comm(1n,y),sum)
  +low = N.le_of_succ_le_succ(4097n,y,Cast.le_right_at(4098n,x,1n+y,Equal.sym(Nat,1n+y,x,front),N.succ_le_of_lt(4097n,x,above)))
  (low,sum)

def placed(+base: Nat,+cap: Nat,+s: U32,+e: U32,+w: F.W4,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},clear: {W.top_u32(W.high_word(w)) == False{} : Bool},ceiling: {L.pow2(117n) == cap : Nat},
    bp: N.lt(0n,base),room: N.lt(1n+U32.to_nat(e),base),dp: N.lt(0n,d),fit: N.lt(r,d),live: N.lt(0n,r),pos: N.lt(0n,W.rank(w,base)),
    low: N.le(L.pow2(115n),W.rank(w,base)),high: N.lt(W.rank(w,base),L.pow2(116n)),head: {F.W4.msb(w) == Some{115} : Maybe<&2,U32>},
    cross: Ledger.Exact(Cell.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    shifted: N.le(4097n,U32.to_nat(U32.sub(e,1))) & {Nat.add(U32.to_nat(U32.sub(e,1)),1n) == U32.to_nat(e) : Nat}) ->
    Ledger.Normalized<base,cap,s,F.norm.go(F.Norm{s,e,w,True{}}),C,D,bias>:
  (+floor,+at) = shifted
  +out = U32.sub(e,1)
  +y = U32.to_nat(out)
  +x = U32.to_nat(e)
  +le = Cast.le_right_at(y,Nat.add(y,1n),x,at,N.le_add_right(y,1n))
  +fit_room = N.lt_of_le_of_lt(1n+y,1n+x,base,N.succ_le_succ(y,x,le),room)
  split(base,cap,s,e,out,w,d,r,C,D,bias,word,clear,ceiling,floor,fit_room,at,dp,low,high,cross,live,
    native_step(base,s,e,w,bp,pos,head,Route.fitting(e,1,y,floor,at)),Repair.split(r,d,fit))
