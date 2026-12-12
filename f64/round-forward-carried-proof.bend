import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-kept-proof.bend as Kept
import ./round-forward-carry-pack-proof.bend as Carry
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-pack-exponent-proof.bend as Exponent
import ./round-forward-pack-route-proof.bend as Route
import ./round-forward-pack-index-proof.bend as Index
import ./round-forward-pack-position-proof.bend as Position
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-terminal-pack-proof.bend as Term
import ./round-forward-source-band-proof.bend as Source
import ./round-forward-normalize-proof.bend as Norm
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-nearest-proof.bend as Near
import ./decimal-cache-product-interval-proof.bend as Cast
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as N

def not_gt(c: Cmp) -> {Cmp.is_le(c) == Bool.not(Cmp.is_gt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def gt_at(yes: Bool,+a: U32,+b: U32,rank: N.lt(U32.to_nat(b),U32.to_nat(a)),test: {U32.is_gt(a,b) == yes : Bool}) -> {U32.is_gt(a,b) == True{} : Bool}:
  match yes:
    case True{}: test
    case False{}:
      +x = U32.to_nat(a)
      +y = U32.to_nat(b)
      +le = Equal.trans(Bool,U32.is_le(a,b),Bool.not(U32.is_gt(a,b)),True{},not_gt(U32.cmp(a,b)),Equal.cong(Bool,Bool,Bool.not,U32.is_gt(a,b),False{},test))
      +checked : N.le(x,y) = (%L.u32_is_le_nat(a,b) : {_ == True{} : Bool}; le)
      Empty.absurd({U32.is_gt(a,b) == True{} : Bool},N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,checked,rank)))

def exponent_after(+e: U32,+base: Nat,word: {L.pow2(32n) == base : Nat},floor: N.le(U32.to_nat(4097),U32.to_nat(e)),
    headroom: N.lt(1n+U32.to_nat(e),base)) -> N.le(U32.to_nat(4096),U32.to_nat(U32.add(e,1))):
  +x = U32.to_nat(e)
  +out = U32.to_nat(U32.add(e,1))
  +lo = Exponent.floor(x,floor)
  +le = N.le_trans(U32.to_nat(4096),x,1n+x,lo,N.le_of_lt(x,1n+x,N.lt_succ_self(x)))
  Cast.le_right_at(U32.to_nat(4096),1n+x,out,Equal.sym(Nat,out,1n+x,Route.bump_rank(base,e,word,headroom)),le)

def greater_than_floor(+off: Nat,+q: Nat,+x: Nat,+lo: Nat,+f: Nat,
    rank: {Nat.add(off,q) == 1n+x : Nat},floor: N.le(f,x),initial: {Nat.add(off,lo) == f : Nat}) -> N.lt(lo,q):
  +a = Nat.add(off,lo)
  +b = Nat.add(off,q)
  +strict = N.lt_of_le_of_lt(f,x,1n+x,floor,N.lt_succ_self(x))
  +low : N.lt(a,b) = (%Equal.sym(Nat,a,f,initial) : N.lt(_,b); %Equal.sym(Nat,b,1n+x,rank) : N.lt(f,_); strict)
  N.lt_of_add_lt_add_left(off,lo,q,low)

def greater_one(+e: U32,+be: U32,rank: {Nat.add(U32.to_nat(4096),U32.to_nat(be)) == 1n+U32.to_nat(e) : Nat},
    floor: N.le(U32.to_nat(4097),U32.to_nat(e)),initial: {Nat.add(U32.to_nat(4096),U32.to_nat(1)) == U32.to_nat(4097) : Nat}) ->
    N.lt(U32.to_nat(1),U32.to_nat(be)):
  greater_than_floor(U32.to_nat(4096),U32.to_nat(be),U32.to_nat(e),U32.to_nat(1),U32.to_nat(4097),rank,floor,initial)

def finite_at(+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+hidden: Nat,+m: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+n: Nat,+d: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    fmt: Kept.Format<base,radix,half,hidden,coarse,fine,mid,bias,zp,coef,op>,
    +geo: {1n+U32.to_nat(e) == Nat.add(U32.to_nat(4096),U32.to_nat(U32.sub(U32.add(e,1),4096))) : Nat},
    floor: N.le(U32.to_nat(4097),U32.to_nat(e)),+before: {U32.is_lt(U32.sub(U32.add(e,1),4096),2047) == True{} : Bool},
    spread: {Nat.double(hidden) == m : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},False{}) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Kept.Format{basis,_,_,+hidden_word,_,hidden_rank,_,initial,split,_,_,position,_,_,_,_,_} = fmt
  +be = U32.sub(U32.add(e,1),4096)
  +q = U32.to_nat(be)
  +x = U32.to_nat(e)
  +ab = Nat.add(U32.to_nat(4096),q)
  +above = greater_one(e,be,Equal.sym(Nat,1n+x,ab,geo),floor,initial)
  +gt = gt_at(U32.is_gt(be,1),be,1,above,{==})
  +ep = N.lt_of_lt_of_le(0n,U32.to_nat(1),q,{==},N.le_of_lt(U32.to_nat(1),q,above))
  +finite = Exponent.lt_word(be,2047,before)
  +bits = Bits.exact(s,be,1048576,0,Kept.power_exp_bound(be,finite))
  +alo = Cast.le_left_at(L.pow2(20n),U32.to_nat(1048576),U32.to_nat(1048576),Equal.sym(Nat,U32.to_nat(1048576),L.pow2(20n),hidden_word),N.le_refl(U32.to_nat(1048576)))
  +ahi : N.lt(U32.to_nat(1048576),Nat.double(L.pow2(20n))) = (%Equal.sym(Nat,U32.to_nat(1048576),L.pow2(20n),hidden_word) : N.lt(_,Nat.double(L.pow2(20n)));
    Field.pow2_lt(20n,21n,{==}))
  +place = Position.position(coarse,x,U32.to_nat(1),1n+x,U32.to_nat(4096),q,mid,N.add_comm(x,1n),geo,position)
  Carry.put(base,radix,s,e,a,b,hidden,m,source,C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),n,d,bias,mid,coarse,basis,
    Decode.from_normal(base,s,be,1048576,0,ep,finite,alo,ahi,bits),Carry.adjust(s,be,gt,bits),hidden_rank,spread,
    N.le_of_lt_succ(q,2046n,finite),dp,Dp,ratio,split,place,cell,replay,Kept.overflow_flag(be,2047,True{},before))

def last_before(+x: Nat,+mid: Nat,+end: Nat,+pred: {end == 1n+mid : Nat},
    lower: N.le(end,1n+x),upper: N.lt(x,end)) -> {x == mid : Nat}:
  +a : N.le(1n+mid,1n+x) = (%pred : N.le(_,1n+x); lower)
  +b : N.lt(x,1n+mid) = (%pred : N.lt(x,_); upper)
  N.le_antisymm(x,mid,N.le_of_lt_succ(x,mid,b),a)

def tie_at(+coarse: Nat,+x: Nat,+mid: Nat,+bias: Nat,+op: Nat,at: {x == mid : Nat},
    scale: {Nat.add(Nat.add(coarse,mid),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat}) ->
    {Nat.add(Nat.add(coarse,x),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat}:
  %Equal.sym(Nat,x,mid,at) : {Nat.add(Nat.add(coarse,_),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat}
  scale

def overflow_at(before: Bool,+radix: Nat,+s: Bool,+x: Nat,+m: Nat,+n: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+d: Nat,+bias: Nat,+coarse: Nat,+zp: Nat,+coef: Nat,+op: Nat,+mid: Nat,+f: Nat,
    point: N.le(f,x) -> N.le(Nat.mul(L.pow2(116n),d),n),lower: N.le(f,1n+x),test: {Nat.is_lt(x,f) == before : Bool},
    pred: {f == 1n+mid : Nat},tie_scale: {Nat.add(Nat.add(coarse,mid),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat},
    whole_scale: {Nat.add(116n,f) == Nat.add(bias,Nat.add(54n,op)) : Nat},coef_fit: N.le(coef,L.pow2(54n)),
    coef_rank: {1n+coef == Nat.double(m) : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),step: {source == F.F64.inf.sign(F.u01(s)) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  match before:
    case True{}:
      +exact = last_before(x,mid,f,pred,lower,test)
      +exp = tie_at(coarse,x,mid,bias,op,exact,tie_scale)
      Term.at_tie(s,C,D,n,d,m,coef,coarse,x,bias,op,L.pow2(zp),radix,source,dp,Dp,ratio,exp,coef_rank,cell,step)
    case False{}:
      +lo = N.le_of_not_lt(x,f,test)
      Term.at_binade(s,C,D,n,d,116n,x,f,bias,coef,54n,op,L.pow2(zp),radix,source,dp,Dp,ratio,whole_scale,lo,
        point(lo),coef_fit,step)

def put(finite: Bool,+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+hidden: Nat,+n: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+d: Nat,+bias: Nat,+mid: Nat,+coarse: Nat,+fine: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    fmt: Kept.Format<base,radix,half,hidden,coarse,fine,mid,bias,zp,coef,op>,
    +word: {L.pow2(32n) == base : Nat},+floor: N.le(U32.to_nat(4097),U32.to_nat(e)),+headroom: N.lt(1n+U32.to_nat(e),base),left: Source.Lower<e,n,d>,
    +before: {U32.is_lt(U32.sub(U32.add(e,1),4096),2047) == finite : Bool},spread: {Nat.double(hidden) == m : Nat},
    pred: {U32.to_nat(6143) == 1n+U32.to_nat(6142) : Nat},tie_scale: {Nat.add(Nat.add(coarse,U32.to_nat(6142)),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat},
    coef_rank: {1n+coef == Nat.double(m) : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},False{}) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  match finite:
    case True{}:
      +out = U32.add(e,1)
      +x = U32.to_nat(e)
      +above = exponent_after(e,base,word,floor,headroom)
      +index = Index.biased(out,4096,1n+x,above,Route.bump_rank(base,e,word,headroom))
      finite_at(base,half,radix,s,e,a,b,hidden,m,source,C,D,n,d,bias,mid,coarse,fine,zp,coef,op,
        fmt,index,floor,before,spread,dp,Dp,ratio,cell,replay)
    case False{}:
      Kept.Format{_,_,_,_,_,_,_,_,_,_,_,_,_,_,edge,scale,coef_fit} = fmt
      +out = U32.add(e,1)
      +be = U32.sub(out,4096)
      +x = U32.to_nat(e)
      +p = U32.to_nat(be)
      +f = U32.to_nat(6143)
      +above = exponent_after(e,base,word,floor,headroom)
      +index = Index.biased(out,4096,1n+x,above,Route.bump_rank(base,e,word,headroom))
      +at = Equal.sym(Nat,1n+x,Nat.add(U32.to_nat(4096),p),index)
      +lower = Exponent.absolute_ge(U32.to_nat(4096),1n+x,p,U32.to_nat(2047),f,at,edge,Norm.exponent_floor(be,2047,before))
      +step = Use.bumped(F.u01(s),e,a,b,source,True{},replay,Kept.overflow_flag(be,2047,False{},before))
      overflow_at(Nat.is_lt(x,f),radix,s,x,m,n,source,C,D,d,bias,coarse,zp,coef,op,U32.to_nat(6142),f,
        hi => Source.nonfloor(e,n,d,N.lt_of_lt_of_le(U32.to_nat(4097),f,x,Exponent.lt_word(4097,6143,{==}),hi),left),
        lower,{==},pred,tie_scale,scale,coef_fit,coef_rank,dp,Dp,ratio,cell,step)
