import Base
import ./decimal-fast-floor-proof.bend as Floor
import ./f64.bend as F
import ./decimal-fast-clz-proof.bend as Clz
import ./decimal-bits-proof.bend as Bits
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-estimate-room-proof.bend as Powers
import ./round-remainder-proof.bend as Round
import ./decimal-nearest-proof.bend as W
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-div10-proof.bend as D
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bits(+f: F.W2) -> U32: U32.add(F.W2.msb(f),1)

def append_right(+a: Nat,+b: Nat,+c: Nat,e: {Nat.add(a,c) == Nat.add(b,c) : Nat}) -> {a == b : Nat}:
  N.add_left_cancel(c,a,b,Equal.trans(Nat,Nat.add(c,a),Nat.add(a,c),Nat.add(c,b),N.add_comm(c,a),
    Equal.trans(Nat,Nat.add(a,c),Nat.add(b,c),Nat.add(c,b),e,N.add_comm(b,c))))

def native_count(+w: U32,+g: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(g,31n),
    lo: N.le(L.pow2(g),U32.to_nat(w)),hi: N.lt(U32.to_nat(w),L.pow2(1n+g))) -> {Nat.add(U32.to_nat(F.clz(w)),g) == 31n : Nat}:
  +k = Nat.sub(31n,g)
  +e = N.sub_add_cancel(31n,g,fit)
  Equal.trans(Nat,Nat.add(U32.to_nat(F.clz(w)),g),Nat.add(k,g),31n,
    Equal.cong(Nat,Nat,j => Nat.add(j,g),U32.to_nat(F.clz(w)),k,Clz.exact(w,k,g,cap,word,e,lo,hi)),e)

def msb_rank(+ceiling: U32,+x: U32,+g: Nat,+offset: Nat,+eq: {U32.to_nat(ceiling) == Nat.add(offset,31n) : Nat},
    +clz: {Nat.add(U32.to_nat(F.clz(x)),g) == 31n : Nat}) ->
    {U32.to_nat(U32.sub(ceiling,F.clz(x))) == Nat.add(offset,g) : Nat}:
  +c = U32.to_nat(F.clz(x))
  +v = U32.to_nat(ceiling)
  +q = U32.to_nat(U32.sub(ceiling,F.clz(x)))
  +base = Cell.le_right_at(c,Nat.add(c,g),31n,clz,N.le_add_right(c,g))
  +room = Cell.le_right_at(c,Nat.add(offset,31n),v,Equal.sym(Nat,v,Nat.add(offset,31n),eq),N.le_trans(c,31n,Nat.add(offset,31n),base,N.le_add_left(31n,offset)))
  +a = Nat.add(offset,g)
  +b = Nat.add(offset,31n)
  +r = Equal.trans(Nat,Nat.add(a,c),Nat.add(offset,Nat.add(g,c)),b,N.add_assoc(offset,g,c),
    Equal.cong(Nat,Nat,j => Nat.add(offset,j),Nat.add(g,c),31n,Equal.trans(Nat,Nat.add(g,c),Nat.add(c,g),31n,N.add_comm(g,c),clz)))
  append_right(q,a,c,Equal.trans(Nat,Nat.add(q,c),v,Nat.add(a,c),Offset.difference(ceiling,F.clz(x),room),
    Equal.sym(Nat,Nat.add(a,c),v,Equal.trans(Nat,Nat.add(a,c),b,v,r,Equal.sym(Nat,v,b,eq)))))

def increment(+a: U32,+g: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+rank: {U32.to_nat(a) == g : Nat},fit: N.le(1n+g,64n)) ->
    {U32.to_nat(U32.add(a,1)) == 1n+g : Nat}:
  +x = U32.to_nat(a)
  +r = Cell.le_left_at(1n+x,1n+g,64n,Equal.cong(Nat,Nat,j => 1n+j,x,g,rank),fit)
  +room = D.lt_at(Nat.add(x,1n),1n+x,cap,N.add_comm(x,1n),Index.word_fit(1n+x,cap,word,N.le_trans(1n+x,64n,2099n,r,{==})))
  Equal.trans(Nat,U32.to_nat(U32.add(a,1)),Nat.add(x,1n),1n+g,Word.add_rank(a,1,1n,cap,word,{==},room),
    Equal.trans(Nat,Nat.add(x,1n),1n+x,1n+g,N.add_comm(x,1n),Equal.cong(Nat,Nat,j => 1n+j,x,g,rank)))

type Width<-cap: Nat,-f: F.W2> is Data:
  Width{floor: Nat,count: {U32.to_nat(bits(f)) == 1n+floor : Nat},fit: N.le(1n+floor,53n),
    low: N.le(L.pow2(floor),W.rank(cap,f)),high: N.lt(W.rank(cap,f),L.pow2(1n+floor))}

def packed_band(+cap: Nat,+f: F.W2,+floor: Nat,count: {U32.to_nat(bits(f)) == 1n+floor : Nat},fit: N.le(1n+floor,53n),
    band: N.le(L.pow2(floor),W.rank(cap,f)) & N.lt(W.rank(cap,f),L.pow2(1n+floor))) -> Width<cap,f>:
  (lo,hi) = band
  Width{floor,count,fit,lo,hi}

def high_msb(+h: U32,+l: U32,flag: {U32.is_zero(h) == False{} : Bool}) ->
    {F.W2.msb(F.W2{h,l}) == U32.sub(63,F.clz(h)) : U32}:
  %Equal.sym(Bool,U32.is_zero(h),False{},flag) : {F.W2.msb.hi(_,h,l) == U32.sub(63,F.clz(h)) : U32}
  {==}

def low_msb(+h: U32,+l: U32,flag: {U32.is_zero(h) == True{} : Bool}) ->
    {F.W2.msb(F.W2{h,l}) == U32.sub(31,F.clz(l)) : U32}:
  %Equal.sym(Bool,U32.is_zero(h),True{},flag) : {F.W2.msb.hi(_,h,l) == U32.sub(31,F.clz(l)) : U32}
  {==}

def group(+k: Nat,+g: Nat,+cap: Nat,+h: Nat,+l: Nat,+v: Nat,+word: {L.pow2(k) == cap : Nat},
    +eq: {v == D.push(cap,h,l) : Nat},low_fit: N.lt(l,cap),lo: N.le(L.pow2(g),h),hi: N.lt(h,L.pow2(1n+g))) ->
    N.le(L.pow2(Nat.add(g,k)),v) & N.lt(v,L.pow2(Nat.add(1n+g,k))):
  +a = L.pow2(g)
  +b = L.pow2(1n+g)
  +p = Nat.mul(h,cap)
  +l0 = L.pow2(Nat.add(g,k))
  +h0 = L.pow2(Nat.add(1n+g,k))
  +left = Equal.trans(Nat,Nat.mul(a,cap),Nat.mul(a,L.pow2(k)),l0,
    Equal.cong(Nat,Nat,j => Nat.mul(a,j),cap,L.pow2(k),Equal.sym(Nat,L.pow2(k),cap,word)),Powers.split_power(g,k,Nat.add(g,k),{==}))
  +right = Equal.trans(Nat,Nat.mul(b,cap),Nat.mul(b,L.pow2(k)),h0,
    Equal.cong(Nat,Nat,j => Nat.mul(b,j),cap,L.pow2(k),Equal.sym(Nat,L.pow2(k),cap,word)),Powers.split_power(1n+g,k,Nat.add(1n+g,k),{==}))
  (Cell.le_left_at(l0,Nat.mul(a,cap),v,Equal.sym(Nat,Nat.mul(a,cap),l0,left),
    Cell.le_right_at(Nat.mul(a,cap),D.push(cap,h,l),v,Equal.sym(Nat,v,D.push(cap,h,l),eq),
      N.le_trans(Nat.mul(a,cap),p,D.push(cap,h,l),N.mul_le_mul_right(a,h,cap,lo),N.le_add_right(p,l)))),
    Floor.lt_right_at(v,Nat.mul(b,cap),h0,right,D.lt_at(v,D.push(cap,h,l),Nat.mul(b,cap),eq,Round.rem_lt(cap,h,l,b,hi,low_fit))))

def high_at(+h: U32,+l: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},flag: {U32.is_zero(h) == False{} : Bool},
    band: Bits.Band<U32.to_nat(h),21n>,low_fit: N.lt(U32.to_nat(l),cap)) -> Width<cap,F.W2{h,l}>:
  Bits.Band{+g,+lo,+hi,+room} = band
  +floor = Nat.add(g,32n)
  +f : F.W2 = F.W2{h,l}
  +a = U32.sub(63,F.clz(h))
  +b = F.W2.msb(f)
  +msb = Equal.trans(Nat,U32.to_nat(b),U32.to_nat(a),floor,
    Equal.cong(U32,Nat,U32.to_nat,b,a,high_msb(h,l,flag)),
    Equal.trans(Nat,U32.to_nat(a),Nat.add(32n,g),floor,msb_rank(63,h,g,32n,{==},native_count(h,g,cap,word,N.le_trans(g,21n,31n,N.le_of_lt(g,21n,room),{==}),lo,hi)),N.add_comm(32n,g)))
  +len_fit = N.add_le_add_right(1n+g,21n,32n,N.succ_le_of_lt(g,21n,room))
  packed_band(cap,f,floor,increment(b,floor,cap,word,msb,N.le_trans(1n+floor,53n,64n,len_fit,{==})),len_fit,
    group(32n,g,cap,U32.to_nat(h),U32.to_nat(l),W.rank(cap,f),word,{==},low_fit,lo,hi))

def low_rank(+h: U32,+l: U32,+cap: Nat,flag: {U32.is_zero(h) == True{} : Bool}) -> {W.rank(cap,F.W2{h,l}) == U32.to_nat(l) : Nat}:
  +a = U32.to_nat(h)
  +z = N.eq_of_is_eq(a,0n,Equal.trans(Bool,Nat.is_eq(a,0n),U32.is_zero(h),True{},
    Equal.sym(Bool,U32.is_zero(h),Nat.is_eq(a,0n),L.u32_is_eq_nat(h,0)),flag))
  Equal.cong(Nat,Nat,j => D.push(cap,j,U32.to_nat(l)),a,0n,z)

def low_at(+h: U32,+l: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+flag: {U32.is_zero(h) == True{} : Bool},
    band: Bits.Band<U32.to_nat(l),32n>) -> Width<cap,F.W2{h,l}>:
  Bits.Band{+g,+lo,+hi,+room} = band
  +f : F.W2 = F.W2{h,l}
  +a = U32.sub(31,F.clz(l))
  +b = F.W2.msb(f)
  +msb = Equal.trans(Nat,U32.to_nat(b),U32.to_nat(a),g,Equal.cong(U32,Nat,U32.to_nat,b,a,low_msb(h,l,flag)),
    msb_rank(31,l,g,0n,{==},native_count(l,g,cap,word,N.le_of_lt_succ(g,31n,room),lo,hi)))
  +fit = N.le_trans(1n+g,32n,53n,N.succ_le_of_lt(g,32n,room),{==})
  +num = W.rank(cap,f)
  +r = low_rank(h,l,cap,flag)
  Width{g,increment(b,g,cap,word,msb,N.le_trans(1n+g,53n,64n,fit,{==})),fit,
    Cell.le_right_at(L.pow2(g),U32.to_nat(l),num,Equal.sym(Nat,num,U32.to_nat(l),r),lo),
    D.lt_at(num,U32.to_nat(l),L.pow2(1n+g),r,hi)}

def route(zero: Bool,+h: U32,+l: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    hi_fit: N.lt(U32.to_nat(h),L.pow2(21n)),pos: N.lt(0n,W.rank(cap,F.W2{h,l})),+flag: {U32.is_zero(h) == zero : Bool}) ->
    Width<cap,F.W2{h,l}>:
  match zero:
    case True{}:
      +low = Floor.lt_right_at(0n,W.rank(cap,F.W2{h,l}),U32.to_nat(l),low_rank(h,l,cap,flag),pos)
      low_at(h,l,cap,word,flag,Bits.band(32n,U32.to_nat(l),low,L.u32_to_nat_lt(l)))
    case False{}:
      +high = Packed.rank_nz(Nat.is_lt(0n,U32.to_nat(h)),h,flag,{==})
      high_at(h,l,cap,word,flag,Bits.band(21n,U32.to_nat(h),high,hi_fit),Floor.lt_right_at(U32.to_nat(l),L.pow2(32n),cap,word,L.u32_to_nat_lt(l)))
