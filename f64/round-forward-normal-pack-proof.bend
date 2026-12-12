import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-finite-cases-proof.bend as Cases
import ./round-forward-pack-geometry-proof.bend as Geometry
import ./round-forward-pack-index-proof.bend as Index
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-read-proof.bend as Read
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def right_flag(+a: Bool,+b: Bool,inside: {a == True{} : Bool} & {b == True{} : Bool}) -> {b == True{} : Bool}:
  (_,gt) = inside
  gt

def near_exponent(+h: U32,+b: U32,test: {Fields.near(h,b) == True{} : Bool}) -> {U32.is_gt(Fields.exponent(h),1) == True{} : Bool}:
  +a = Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(b))
  +gt = U32.is_gt(Fields.exponent(h),1)
  right_flag(a,gt,Read.inside(a,gt,test))

def hidden_index(+base: Nat,+a: U32,+b: U32,+m: Nat,+hidden: Nat,hi: {a == 1048576 : U32},lo: {b == 0 : U32},
    rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},hidden_rank: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat}) -> {m == hidden : Nat}:
  +r = Inc.decode(base,F.W2{a,b})
  +u = Inc.decode(base,F.W2{1048576,b})
  +v = Inc.decode(base,F.W2{1048576,0})
  Equal.trans(Nat,m,r,hidden,Equal.sym(Nat,r,m,rank),Equal.trans(Nat,r,u,hidden,Equal.cong(U32,Nat,t => Inc.decode(base,F.W2{t,b}),a,1048576,hi),
    Equal.trans(Nat,u,v,hidden,Equal.cong(U32,Nat,t => Inc.decode(base,F.W2{1048576,t}),b,0,lo),hidden_rank)))

def at_center(+m: Nat,+hidden: Nat,+n: Nat,+span: Nat,index: {m == hidden : Nat},
    center: N.le(Cell.center(hidden,span),Nat.double(n))) -> N.le(Cell.center(m,span),Nat.double(n)):
  Cast.le_left_at(Cell.center(m,span),Cell.center(hidden,span),Nat.double(n),
    Equal.cong(Nat,Nat,x => Cell.center(x,span),m,hidden,index),center)

def is_even(+base: Nat,+half: Nat,+a: U32,+b: U32,+m: Nat,twice: {Nat.double(half) == base : Nat},
    rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},low_zero: {b == 0 : U32}) -> {Bool.not(Cell.odd(m)) == True{} : Bool}:
  +even = Bool.not(Cell.odd(m))
  +par = Packed.parity(b)
  Equal.trans(Bool,even,par,True{},Equal.sym(Bool,par,even,Index.parity(base,half,a,b,m,twice,rank)),
    Equal.cong(U32,Bool,k => Packed.parity(k),b,0,low_zero))

def even_cell(+even: Bool,+m: Nat,+n: Nat,+span: Nat,parity: {even == True{} : Bool},
    cell: Cell.Cell(even,m,Nat.double(n),span)) -> Cell.Cell(True{},m,Nat.double(n),span):
  %parity : Cell.Cell(_,m,Nat.double(n),span)
  cell

def stationary_cell(+base: Nat,+half: Nat,+a: U32,+b: U32,+m: Nat,+hidden: Nat,+n: Nat,+d: Nat,+fine: Nat,+coarse: Nat,
    twice: {Nat.double(half) == base : Nat},power: {L.pow2(coarse) == Nat.double(L.pow2(fine)) : Nat},
    hi: {a == 1048576 : U32},+lo: {b == 0 : U32},+rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    hidden_rank: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat},
    center: N.le(Cell.center(hidden,Nat.mul(L.pow2(coarse),d)),Nat.double(n)),
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d))) -> Geometry.Margins(True{},m,n,d,fine,1n):
  +span = Nat.mul(L.pow2(coarse),d)
  +id = hidden_index(base,a,b,m,hidden,hi,lo,rank,hidden_rank)
  +left = at_center(m,hidden,n,span,id,center)
  +parity = is_even(base,half,a,b,m,twice,rank,lo)
  Geometry.stationary(m,n,d,fine,coarse,power,left,even_cell(Bool.not(Cell.odd(m)),m,n,span,parity,cell))

def power_word(+h: U32,+b: U32,fields: {Fields.high(h) == 1048576 : U32} & {b == 0 : U32}) -> {Fields.high(h) == 1048576 : U32}:
  (head,_) = fields
  head

def zero_word(+h: U32,+b: U32,fields: {Fields.high(h) == 1048576 : U32} & {b == 0 : U32}) -> {b == 0 : U32}:
  (_,lo) = fields
  lo

def decoded_hi(+base: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,decoded: Decode.Decoded<base,s,e,a,b,e>) ->
    {Fields.high(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == a : U32}:
  Decode.Decoded{_,_,_,_,eq} = decoded
  eq

def put(near: Bool,+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+hidden: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+x: Nat,+bias: Nat,+mid: Nat,+fine: Nat,+coarse: Nat,
    basis: Cases.Basis<base,radix>,twice: {Nat.double(half) == base : Nat},+decoded: Decode.Decoded<base,s,e,a,b,e>,
    +rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},hidden_rank: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat},
    +test: {Fields.near(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),b) == near : Bool},
    center: {U32.is_gt(Fields.exponent(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))),1) == True{} : Bool} ->
      N.le(Cell.center(hidden,Nat.mul(L.pow2(coarse),d)),Nat.double(n)),
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),fit: N.le(U32.to_nat(e),2046n),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},position0: {Nat.add(Nat.add(coarse,x),U32.to_nat(0)) == Nat.add(mid,U32.to_nat(e)) : Nat},
    position1: {Nat.add(Nat.add(fine,x),U32.to_nat(1)) == Nat.add(mid,U32.to_nat(e)) : Nat},
    power: {L.pow2(coarse) == Nat.double(L.pow2(fine)) : Nat},cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),
    step: {source == F.F64.pack(F.u01(s),e,a,b) : F.F64}) -> M.rne_with(F.u01(s),C,D,z,o,radix,source):
  match near:
    case False{}:
      +h = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
      +adj = Equal.cong(Bool,U32,F.u01,Fields.near(h,b),False{},test)
      Cases.symmetric(base,radix,s,e,a,b,e,Bool.not(Cell.odd(m)),m,C,D,z,o,n,d,x,bias,mid,coarse,source,basis,decoded,rank,adj,
        Index.parity(base,half,a,b,m,twice,rank),fit,dp,Dp,ratio,split,position0,cell,step)
    case True{}:
      +h = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
      +eq = decoded_hi(base,s,e,a,b,decoded)
      +head = power_word(h,b,Fields.near_exact(h,b,test))
      +lo = zero_word(h,b,Fields.near_exact(h,b,test))
      +hi = Equal.trans(U32,a,Fields.high(h),1048576,Equal.sym(U32,Fields.high(h),a,eq),head)
      +adj = Equal.cong(Bool,U32,F.u01,Fields.near(h,b),True{},test)
      +parity = Equal.cong(U32,Bool,k => Packed.parity(k),b,0,lo)
      +at_or_above = center(near_exponent(h,b,test))
      Cases.asymmetric(base,radix,s,e,a,b,e,m,C,D,z,o,n,d,x,bias,mid,fine,source,basis,decoded,rank,adj,parity,
        fit,dp,Dp,ratio,split,position1,stationary_cell(base,half,a,b,m,hidden,n,d,fine,coarse,twice,power,hi,lo,rank,hidden_rank,at_or_above,cell),step)
