import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-fast-table-entry-proof.bend as Adapter
import ./decimal-cache-scale-proof.bend as Cache
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-entry-shift-proof.bend as Entry
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-fast-shift-word-proof.bend as Shift
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-floor-window-proof.bend as Bounds
import ./decimal-fast-floor-scale-proof.bend as Scale
import ./decimal-fast-power-route-proof.bend as Route
import ./decimal-fast-transfer-proof.bend as Transfer
import ./decimal-fast-midpoint-operands-proof.bend as Op
import ./decimal-printer-read-route-proof.bend as Replay
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-shifts-proof.bend as Shifts
import ./decimal-fast-index-entry-proof.bend as Index
import ./decimal-add-proof.bend as Add
import ./decimal-fix-proof.bend as Fix
import ./decimal-large-shift-proof.bend as Large
import ./decimal-nearest-proof.bend as W
import ./decimal-limb-proof.bend as Big
import ./decimal-positive-cut-proof.bend as Positive
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Setup<-base: Nat,-cap: Nat,-hal: Nat,-bias: Nat> is Data:
  Setup{word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),
    radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,ten: N.le(10n,base),cap_pos: N.lt(0n,cap),hp: N.lt(0n,hal),
    lim_eq: {L.pow2(63n) == Nat.mul(hal,cap) : Nat},wide: {Nat.mul(Nat.mul(hal,cap),2n) == Product.block(cap) : Nat},
    block: {L.pow2(64n) == Product.block(cap) : Nat},lim_fit: N.le(Nat.mul(hal,cap),Product.block(cap)),small: N.le(Nat.mul(hal,cap),Nat.pow(10n,20n))}

def shifted(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+near: Bool,+even: Bool,+index: U32,+digits: List<&2,U32>,+f: F.W2,+p: P.Power,+be: U32,
    +bits: Nat,+D: Nat,+K: Nat,setup: Setup<base,cap,hal,bias>,coeff: {W.rank(cap,f) == Big.value(base,digits) : Nat},
    be_fit: N.le(U32.to_nat(be),2046n),b_fit: N.le(bits,53n),i_min: N.le(58n,U32.to_nat(index)),i_max: N.le(U32.to_nat(index),750n),
    +D_pos: N.lt(0n,D),K_pos: N.lt(0n,K),den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},
    shift: Shift.Shift<U32.to_nat(be),U32.to_nat(Join.exp(p)),bits,U32.to_nat(Shift.amount(be,Join.exp(p)))>,
    +ranks: Bounds.Rank<near,W.rank(cap,Join.lower(f,near)),W.rank(cap,Join.center(f)),W.rank(cap,Join.upper(f)),W.rank(cap,f),bits>,
    band: N.le(Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),127n)),D),Cache.num(K,U32.to_nat(index))) &
      N.lt(Cache.num(K,U32.to_nat(index)),Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),128n)),D)),
    cells: Cell.TableCell<Product.power_rank(cap,p),Cache.den(D,U32.to_nat(Join.exp(p))),Cache.num(K,U32.to_nat(index)),Product.power_exact(p)> &
      Cell.TableCell<Product.power_rank(cap,p),Cache.den(D,U32.to_nat(Join.exp(p))),Cache.num(K,U32.to_nat(index)),Product.power_exact(p)> &
      Cell.TableCell<Product.power_rank(cap,p),Cache.den(D,U32.to_nat(Join.exp(p))),Cache.num(K,U32.to_nat(index)),Product.power_exact(p)>) ->
    Replay.FastReader(base,sign,even,Print.seed(base,digits,be,F.u01(near)),F.Fast.show.power(f,be,near,even,index,p)):
  Setup{+word,double,bias_eq,ascii,radix,+add,ten,+cap_pos,hp,lim_eq,+wide,block,lim_fit,small} = setup
  Shift.Shift{balance,s_min,s_max} = shift
  Bounds.Rank{scale,lower,upper,lp,mp,hp0,_,_,_} = ranks
  (cache_l,cache_h) = band
  +s = Shift.amount(be,Join.exp(p))
  +v = U32.to_nat(s)
  +e = U32.to_nat(Join.exp(p))
  +i = U32.to_nat(index)
  +C = Cache.num(K,i)
  +d0 = Cache.den(D,e)
  +l = W.rank(cap,Join.lower(f,near))
  +h = W.rank(cap,Join.upper(f))
  +m = W.rank(cap,Join.center(f))
  +lim = Nat.mul(hal,cap)
  +seed = Print.seed(base,digits,be,F.u01(near))
  +center = Equal.trans(Nat,m,Nat.mul(W.rank(cap,f),4n),Nat.mul(Big.value(base,digits),4n),scale,
    Equal.cong(Nat,Nat,j => Nat.mul(j,4n),W.rank(cap,f),Big.value(base,digits),coeff))
  +d_eq = Scale.shifted(cap,s,e,D,d0,64n,block,{==})
  +C_pos = Large.product_positive(Nat.pow(10n,i),K,Positive.power_pos(i,10n,{==}),K_pos)
  +d0_pos = Large.product_positive(L.pow2(e),D,Field.pow2_pos(e),D_pos)
  +fit = N.le_trans(v,Nat.add(bits,9n),63n,s_max,N.le_trans(Nat.add(bits,9n),62n,63n,N.add_le_add_right(bits,53n,9n,b_fit),{==}))
  +wide0 = Equal.trans(Nat,Nat.mul(2n,lim),Nat.mul(lim,2n),Product.block(cap),N.mul_comm(2n,lim),wide)
  +shifts = Shifts.exact(be,F.u01(near),cap,word,be_fit,Packed.u01_fit(near))
  Route.certified(base,cap,hal,bias,sign,near,even,index,seed,f,p,be,d0,C,word,double,bias_eq,ascii,radix,add,ten,cap_pos,hp,wide,lim_fit,small,i_min,i_max,
    Join.accept_three(base,cap,near,f,p,s,d0,C,add,word,cap_pos,d0_pos,lp,hp0,mp,cells),
    Bounds.native(cap,lim,near,s,e,bits,l,m,h,W.rank(cap,f),D,C,cap_pos,D_pos,C_pos,d_eq,lim_eq,wide0,s_min,fit,cache_l,cache_h,ranks),
    +t => +k => count => inside => Transfer.native(base,cap,even,near,digits,be,v,e,index,l,h,m,C,Join.denom(cap,s,d0),D,K,C_pos,
      lower,upper,center,d_eq,{==},den,key,balance,shifts,t,k,count,inside))

def window(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+near: Bool,+even: Bool,+digits: List<&2,U32>,+f: F.W2,+be: U32,+p: P.Power,
    +D: Nat,+K: Nat,+A: Nat,+H: Nat,+setup: Setup<base,cap,hal,bias>,coeff: {W.rank(cap,f) == Big.value(base,digits) : Nat},
    f_pos: N.lt(0n,W.rank(cap,f)),be_fit: N.le(U32.to_nat(be),2046n),+D_pos: N.lt(0n,D),K_pos: N.lt(0n,K),
    den: {Nat.pow(10n,350n) == D : Nat},+key: {L.pow2(2048n) == K : Nat},a_eq: {Nat.pow(10n,698n) == A : Nat},h_eq: {Nat.mul(H,D) == A : Nat},
    binary: N.le(L.pow2(1156n),H) & N.le(H,L.pow2(1157n)),selected: Index.Selected<cap,be,f>,
    result: Adapter.Cached<cap,D,K,U32.to_nat(Index.index(be,f)),p>) ->
    Replay.FastReader(base,sign,even,Print.seed(base,digits,be,F.u01(near)),F.Fast.show.power(f,be,near,even,Index.index(be,f),p)):
  Setup{word,double,_,_,radix,_,_,_,hp,lim_eq,_,_,lim_fit,_} = setup
  Index.Selected{+bits,_,+b_fit,+high,x_eq,x_fit,index_eq,i_min,i_max} = selected
  Adapter.Cached{table,+lo,+hi} = result
  +e = U32.to_nat(Join.exp(p))
  +x = Index.input(be,f)
  +i = Index.index(be,f)
  +j = U32.to_nat(i)
  +band = Entry.normalized_to_bounds(base,cap,x,i,e,2048n,D,A,H,K,radix,key,a_eq,h_eq,D_pos,x_fit,index_eq,(lo,hi),binary,{==},{==})
  +ranks = Bounds.ranks(cap,near,f,bits,high,Op.native(cap,hal,f,near,bits,word,double,hp,lim_eq,lim_fit,b_fit,high,f_pos))
  shifted(base,cap,hal,bias,sign,near,even,i,digits,f,p,be,bits,D,K,setup,coeff,be_fit,b_fit,i_min,N.le_trans(j,698n,750n,i_max,{==}),
    D_pos,K_pos,den,key,Entry.from_bounds(be,Join.exp(p),U32.to_nat(x),bits,x_eq,band),ranks,(lo,hi),
    Adapter.cells_at(cap,D,K,j,p,table))
