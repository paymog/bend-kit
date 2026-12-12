import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-floor-narrow-proof.bend as Narrow
import ./decimal-fast-floor-route-proof.bend as Route
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-accepted-cursor-proof.bend as Cursor
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-floor-window-proof.bend as Window
import ./decimal-fast-shift-word-proof.bend as Shift
import ./decimal-printer-read-route-proof.bend as Read
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-fix-proof.bend as Fix
import ./decimal-add-proof.bend as Add
import ./decimal-nearest-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def spelling(+base: Nat,+sign: Bool,+even: Bool,+cell: Sc.Ratio,+a: Maybe<&2,String>,+b: Maybe<&2,String>,eq: {a == b : Maybe<&2,String>},proof: Read.FastReader(base,sign,even,cell,b)) -> Read.FastReader(base,sign,even,cell,a):
  %Equal.sym(Maybe<&2,String>,a,b,eq) : Read.FastReader(base,sign,even,cell,_)
  proof

def Floors(+cap: Nat,+f: F.W2,+near: Bool,+p: P.Power,+s: U32,+d: Nat,+C: Nat) -> Type:
  Floor.RationalFloor<cap,Join.denom(cap,s,d),Join.numer(cap,Join.lower(f,near),C),F.Fast.floor(s,F.Fast.mul(Join.lower(f,near),p))> &
    Floor.RationalFloor<cap,Join.denom(cap,s,d),Join.numer(cap,Join.upper(f),C),F.Fast.floor(s,F.Fast.mul(Join.upper(f),p))> &
    Floor.RationalFloor<cap,Join.denom(cap,U32.sub(s,1),d),Join.numer(cap,Join.center(f),C),F.Fast.floor(U32.sub(s,1),F.Fast.mul(Join.center(f),p))>

def certified(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+near: Bool,+even: Bool,+index: U32,+cell: Sc.Ratio,+f: F.W2,+p: P.Power,+be: U32,
    +d0: Nat,+C: Nat,+word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),
    radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,ten: N.le(10n,base),cap_pos: N.lt(0n,cap),hp: N.lt(0n,hal),
    wide: {Nat.mul(Nat.mul(hal,cap),2n) == Product.block(cap) : Nat},+lim_fit: N.le(Nat.mul(hal,cap),Product.block(cap)),
    small: N.le(Nat.mul(hal,cap),Nat.pow(10n,20n)),i_min: N.le(58n,U32.to_nat(index)),i_max: N.le(U32.to_nat(index),750n),
    floors: Floors(cap,f,near,p,Shift.amount(be,Join.exp(p)),d0,C),
    bounds: Window.ThreeBounds<near,W.rank(cap,Join.lower(f,near)),W.rank(cap,Join.center(f)),W.rank(cap,Join.upper(f)),C,
      Join.denom(cap,Shift.amount(be,Join.exp(p)),d0),Join.denom(cap,U32.sub(Shift.amount(be,Join.exp(p)),1),d0),Nat.mul(hal,cap),Product.block(cap)>,
    transfer: Cursor.Transfer(cap,even,Join.numer(cap,Join.lower(f,near),C),Join.numer(cap,Join.upper(f),C),Join.denom(cap,Shift.amount(be,Join.exp(p)),d0),index,cell)) ->
    Read.FastReader(base,sign,even,cell,F.Fast.show.power(f,be,near,even,index,p)):
  (lo,hi,mid) = floors
  Window.ThreeBounds{pos,doubled,geometry,l_fit,h_fit,c_fit} = bounds
  +s = Shift.amount(be,Join.exp(p))
  +sc = U32.sub(s,1)
  +d = Join.denom(cap,s,d0)
  +dc = Join.denom(cap,sc,d0)
  +l = Join.lower(f,near)
  +h = Join.upper(f)
  +m = Join.center(f)
  +a = Join.numer(cap,l,C)
  +b = Join.numer(cap,h,C)
  +n = Join.numer(cap,m,C)
  +floor_l = F.Fast.floor(s,F.Fast.mul(l,p))
  +floor_h = F.Fast.floor(s,F.Fast.mul(h,p))
  +floor_m = F.Fast.floor(sc,F.Fast.mul(m,p))
  +lim = Nat.mul(hal,cap)
  +block = Product.block(cap)
  spelling(base,sign,even,cell,F.Fast.show.power(f,be,near,even,index,p),Join.setup(near,even,index,f,p,s),Join.native_spelling(near,even,index,f,p,be),
    Route.bind(base,cap,sign,even,near,index,cell,d,a,b,dc,n,lim,block,floor_l,floor_h,floor_m,
      Narrow.narrow(cap,d,a,lim,floor_l,l_fit,lim_fit,lo),Narrow.narrow(cap,d,b,lim,floor_h,h_fit,lim_fit,hi),
      Narrow.narrow(cap,dc,n,block,floor_m,c_fit,N.le_refl(block),mid),
      l0 => h0 => c0 => low => high => center => Cursor.on_floors(base,cap,hal,bias,sign,near,even,index,cell,a,b,d,dc,n,word,double,bias_eq,ascii,radix,add,ten,cap_pos,hp,pos,
        doubled,wide,small,i_min,i_max,geometry,transfer,l0,h0,c0,low,high,center)))
