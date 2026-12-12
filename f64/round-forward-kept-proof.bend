import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-normalize-proof.bend as Norm
import ./trunc-proof.bend as Trunc
import ./round-forward-kept-normal-proof.bend as Normal
import ./round-forward-subnormal-pack-proof.bend as Sub
import ./round-forward-terminal-pack-proof.bend as Term
import ./round-forward-binade-input-proof.bend as Binade
import ./round-forward-finite-cases-proof.bend as Cases
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-pack-exponent-proof.bend as Exponent
import ./round-forward-pack-flags-proof.bend as Flags
import ./round-forward-pack-index-proof.bend as Index
import ./round-forward-pack-route-proof.bend as Route
import ./round-forward-selected-proof.bend as Select
import ./round-forward-source-band-proof.bend as Source
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-nearest-proof.bend as Near
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Format<-base: Nat,-radix: Nat,-half: Nat,-hidden: Nat,-coarse: Nat,-fine: Nat,-mid: Nat,-bias: Nat,-zp: Nat,-coef: Nat,-op: Nat> is Data:
  Format{basis: Cases.Basis<base,radix>,bp: N.lt(0n,base),twice: {Nat.double(half) == base : Nat},
    hidden_word: {U32.to_nat(1048576) == L.pow2(20n) : Nat},next_word: {U32.to_nat(2097152) == Nat.double(L.pow2(20n)) : Nat},
    hidden_full: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat},bottom: {Nat.mul(hidden,L.pow2(coarse)) == L.pow2(116n) : Nat},
    sub_floor: {Nat.add(U32.to_nat(4096),U32.to_nat(1)) == U32.to_nat(4097) : Nat},split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},
    stride: {Nat.add(fine,U32.to_nat(1)) == coarse : Nat},steps: {L.pow2(coarse) == Nat.double(L.pow2(fine)) : Nat},
    position: {Nat.add(coarse,U32.to_nat(4096)) == mid : Nat},
    zero_scale: {Nat.add(Nat.add(coarse,U32.to_nat(4097)),zp) == Nat.add(0n,Nat.add(1n,bias)) : Nat},
    sub_scale: {Nat.add(Nat.add(coarse,U32.to_nat(4097)),U32.to_nat(0)) == Nat.add(mid,U32.to_nat(1)) : Nat},
    overflow_edge: {Nat.add(U32.to_nat(4096),U32.to_nat(2047)) == U32.to_nat(6143) : Nat},
    overflow_scale: {Nat.add(116n,U32.to_nat(6143)) == Nat.add(bias,Nat.add(54n,op)) : Nat},coef_fit: N.le(coef,L.pow2(54n))}

def overflow_flag(+e: U32,+limit: U32,+before: Bool,eq: {U32.is_lt(e,limit) == before : Bool}) -> {U32.is_ge(e,limit) == Bool.not(before) : Bool}:
  +lt = U32.is_lt(e,limit)
  Equal.trans(Bool,U32.is_ge(e,limit),Bool.not(lt),Bool.not(before),Near.ov_equiv(U32.cmp(e,limit)),Equal.cong(Bool,Bool,Bool.not,lt,before,eq))

def list_pos(+base: Nat,+a: U32,+b: U32,+m: Nat,rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},pos: N.lt(0n,m)) -> N.lt(0n,Near.rank(base,F.W2{a,b})):
  %Equal.sym(Nat,Near.rank(base,F.W2{a,b}),m,rank) : N.lt(0n,_)
  pos

def power_exp_bound(+be: U32,fit: N.lt(U32.to_nat(be),U32.to_nat(2047))) -> N.lt(U32.to_nat(be),L.pow2(11n)):
  +bridge = Field.shln_one_nat(11n,{==})
  +next : {U32.to_nat(2048) == L.pow2(11n) : Nat} = bridge
  N.lt_trans(U32.to_nat(be),U32.to_nat(2047),L.pow2(11n),fit,Strict.lt_right_at(U32.to_nat(2047),U32.to_nat(2048),L.pow2(11n),next,Exponent.lt_word(2047,2048,{==})))

def floor_of_zero(+m: Nat,+hidden: Nat,eq: {m == 0n : Nat},pos: N.lt(0n,hidden)) -> N.lt(m,hidden):
  %Equal.sym(Nat,m,0n,eq) : N.lt(_,hidden)
  pos

def rank_positive(m: Nat,live: {Nat.is_eq(m,0n) == False{} : Bool}) -> N.lt(0n,m):
  match m:
    case 0n: Empty.absurd(N.lt(0n,0n),Trunc.false_true(Equal.sym(Bool,True{},False{},live)))
    case 1n+k: {==}

def put(finite: Bool,+zero: Bool,+tiny: Bool,+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+hidden: Nat,+n: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+d: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    format: Format<base,radix,half,hidden,coarse,fine,mid,bias,zp,coef,op>,+hidden_pos: N.lt(0n,hidden),
    +floor: N.le(U32.to_nat(4097),U32.to_nat(e)),left: Source.Lower<e,n,d>,low: Select.Low<e,hidden,m>,
    +rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    +before: {U32.is_lt(U32.sub(e,4096),2047) == finite : Bool},+zero_rank: {Nat.is_eq(m,0n) == zero : Bool},small: {Nat.is_lt(m,hidden) == tiny : Bool},
    +tiny_word: {U32.is_lt(a,1048576) == tiny : Bool},head: {U32.is_lt(a,2097152) == True{} : Bool},
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),
    replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},True{}) : F.F64}) -> M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  match finite zero tiny:
    case False{} _ _:
      Format{_,bp,_,_,_,_,_,_,_,_,_,_,_,_,overflow_edge,overflow_scale,coef_fit} = format
      +x = U32.to_nat(e)
      +be = U32.sub(e,4096)
      +be_nat = U32.to_nat(be)
      +f = U32.to_nat(6143)
      +range = Route.encoding(e,4096,Exponent.floor(x,floor))
      +large = Norm.exponent_floor(be,2047,before)
      +above = Exponent.absolute_ge(U32.to_nat(4096),x,be_nat,U32.to_nat(2047),f,range,overflow_edge,large)
      +more = N.lt_of_lt_of_le(U32.to_nat(4097),f,x,Exponent.lt_word(4097,6143,{==}),above)
      +point = Source.nonfloor(e,n,d,more,left)
      +step = Use.kept(F.u01(s),e,a,b,source,True{},zero,tiny,replay,overflow_flag(be,2047,False{},before),Flags.zero_flag(base,a,b,m,zero,bp,rank,zero_rank),tiny_word)
      Term.at_binade(s,C,D,n,d,116n,x,f,bias,coef,54n,op,L.pow2(zp),radix,source,dp,Dp,ratio,overflow_scale,above,point,coef_fit,step)
    case True{} True{} _:
      Format{_,bp,_,_,_,_,_,_,_,_,_,_,zero_scale,_,_,_,_} = format
      +x = U32.to_nat(e)
      +span = Nat.mul(L.pow2(coarse),d)
      +eq = N.eq_of_is_eq(m,0n,zero_rank)
      +e_floor = Index.floor_for_sub(e,m,hidden,floor_of_zero(m,hidden,eq,hidden_pos),low)
      +par = Equal.cong(Nat,Bool,j => Bool.not(Cell.odd(j)),m,0n,eq)
      +inside = Index.cell_at(Bool.not(Cell.odd(m)),True{},m,0n,n,span,span,par,eq,{==},cell)
      +place = Equal.trans(Nat,Nat.add(Nat.add(coarse,x),zp),Nat.add(Nat.add(coarse,U32.to_nat(4097)),zp),Nat.add(0n,Nat.add(1n,bias)),
        Equal.cong(U32,Nat,j => Nat.add(Nat.add(coarse,U32.to_nat(j)),zp),e,4097,e_floor),zero_scale)
      +step = Use.kept(F.u01(s),e,a,b,source,False{},True{},tiny,replay,overflow_flag(U32.sub(e,4096),2047,True{},before),Flags.zero_flag(base,a,b,m,True{},bp,rank,zero_rank),tiny_word)
      Term.zero(s,C,D,n,d,coarse,x,bias,zp,Nat.mul(coef,L.pow2(op)),radix,source,dp,Dp,ratio,place,inside,step)
    case True{} False{} True{}:
      Format{basis,bp,twice,hidden_word,_,_,_,_,split,_,_,_,_,sub_scale,_,_,_} = format
      +pos = rank_positive(m,zero_rank)
      +small_word = Strict.lt_right_at(U32.to_nat(a),U32.to_nat(1048576),L.pow2(20n),hidden_word,Exponent.lt_word(a,1048576,tiny_word))
      Sub.put(base,half,radix,s,e,a,b,m,source,C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),n,d,bias,mid,coarse,basis,twice,bp,
        Index.floor_for_sub(e,m,hidden,small,low),small_word,rank,pos,list_pos(base,a,b,m,rank,pos),tiny_word,dp,Dp,ratio,split,sub_scale,cell,replay)
    case True{} False{} False{}:
      Format{basis,bp,twice,hidden_word,next_word,hidden_full,bottom,sub_floor,split,stride,steps,position,_,_,_,_,_} = format
      +x = U32.to_nat(e)
      +be = U32.sub(e,4096)
      +be_nat = U32.to_nat(be)
      +range = Route.encoding(e,4096,Exponent.floor(x,floor))
      +finite = Exponent.lt_word(be,2047,before)
      +lo = Cast.le_left_at(L.pow2(20n),U32.to_nat(1048576),U32.to_nat(a),Equal.sym(Nat,U32.to_nat(1048576),L.pow2(20n),hidden_word),Norm.exponent_floor(a,1048576,tiny_word))
      +hi = Strict.lt_right_at(U32.to_nat(a),U32.to_nat(2097152),Nat.double(L.pow2(20n)),next_word,Exponent.lt_word(a,2097152,head))
      +ep = Exponent.finite_pos(U32.to_nat(4096),x,be_nat,range,N.lt_of_lt_of_le(U32.to_nat(4096),U32.to_nat(4097),x,Exponent.lt_word(4096,4097,{==}),floor))
      Normal.put(base,half,radix,s,e,a,b,m,hidden,n,source,C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),d,bias,mid,fine,coarse,
        basis,twice,Bits.exact(s,be,a,b,power_exp_bound(be,finite)),ep,finite,N.le_of_lt_succ(be_nat,2046n,finite),lo,hi,rank,hidden_full,left,
        Exponent.replace_sum(U32.to_nat(4096),x,be_nat,range),bottom,sub_floor,dp,Dp,ratio,split,position,stride,steps,cell,replay,
        overflow_flag(be,2047,True{},before),Flags.zero_flag(base,a,b,m,False{},bp,rank,zero_rank),tiny_word)
