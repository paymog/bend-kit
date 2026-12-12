import Base
import ./div-left-grid-proof.bend as Grid
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-left-cell-proof.bend as Scale
import ./round-forward-remainder-proof.bend as Forward
import ./round-forward-grid-proof.bend as Pick
import ./round-even-proof.bend as Even
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled_cmp(+lo: Nat,+half: Nat,+factor: Nat,+raw_lo: Nat,+raw_half: Nat,+fp: N.lt(0n,factor),
    le: {Nat.mul(lo,factor) == raw_lo : Nat},he: {Nat.mul(half,factor) == raw_half : Nat}) ->
    {Nat.cmp(raw_lo,raw_half) == Nat.cmp(lo,half) : Cmp}:
  %le : {Nat.cmp(_,raw_half) == Nat.cmp(lo,half) : Cmp}
  %he : {Nat.cmp(Nat.mul(lo,factor),_) == Nat.cmp(lo,half) : Cmp}
  Scale.compare(lo,half,factor,fp)

def move_choice(+q: Nat,+lo: Nat,+half: Nat,+raw_lo: Nat,+raw_half: Nat,+sticky: Bool,
    eq: {Nat.cmp(raw_lo,raw_half) == Nat.cmp(lo,half) : Cmp}) -> {Forward.grid(q,raw_lo,raw_half,sticky) == Forward.grid(q,lo,half,sticky) : Nat}:
  Equal.cong(Cmp,Nat,c => Pick.bumped(q,Even.nearest(c,False{},Cell.odd(q),sticky)),Nat.cmp(raw_lo,raw_half),Nat.cmp(lo,half),eq)

def coarse_source(+q: Nat,+lo: Nat,+half: Nat,+n: Nat,+d: Nat,+r: Nat,
    balance: {Nat.add(Nat.mul(q,Nat.double(half)),lo) == n : Nat}) ->
    {Nat.double(Nat.add(Nat.mul(q,Nat.double(Nat.mul(half,d))),Nat.add(Nat.mul(lo,d),r))) == Nat.double(Nat.add(Nat.mul(n,d),r)) : Nat}:
  +v = Nat.add(Nat.mul(q,Nat.double(Nat.mul(half,d))),Nat.add(Nat.mul(lo,d),r))
  +u = Nat.add(Nat.mul(q,Nat.double(half)),lo)
  +x = Nat.add(Nat.mul(u,d),r)
  Equal.trans(Nat,Nat.double(v),Nat.double(x),Nat.double(Nat.add(Nat.mul(n,d),r)),
    Equal.cong(Nat,Nat,Nat.double,v,x,Grid.centered(q,r,half,lo,d)),
    Equal.cong(Nat,Nat,w => Nat.double(Nat.add(Nat.mul(w,d),r)),u,n,balance))

def span_at(+small: Nat,+whole: Nat,+factor: Nat,+d: Nat,shape: {Nat.mul(small,factor) == whole : Nat}) ->
    {Nat.mul(Nat.double(Nat.mul(small,d)),factor) == Nat.mul(Nat.double(whole),d) : Nat}:
  +x = Nat.double(Nat.mul(small,d))
  +y = Nat.mul(Nat.double(small),d)
  +q = Nat.mul(Nat.double(small),factor)
  +z = Nat.double(whole)
  %Equal.sym(Nat,x,y,N.double_mul(small,d)) : {Nat.mul(_,factor) == Nat.mul(z,d) : Nat}
  %Equal.sym(Nat,Nat.mul(y,factor),Nat.mul(Nat.double(small),Nat.mul(d,factor)),N.mul_assoc(Nat.double(small),d,factor)) : {_ == Nat.mul(z,d) : Nat}
  %Equal.sym(Nat,Nat.mul(d,factor),Nat.mul(factor,d),N.mul_comm(d,factor)) : {Nat.mul(Nat.double(small),_) == Nat.mul(z,d) : Nat}
  %N.mul_assoc(Nat.double(small),factor,d) : {_ == Nat.mul(z,d) : Nat}
  Equal.cong(Nat,Nat,u => Nat.mul(u,d),q,z,Grid.twice_factor(small,factor,whole,shape))

def at_match(+q: Nat,+raw_lo: Nat,+n: Nat,+raw_half: Nat,+half: Nat,+factor: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    hp: N.lt(0n,half),dp: N.lt(0n,d),+fp: N.lt(0n,factor),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +half_shape: {Nat.mul(half,factor) == raw_half : Nat},match_lo: Scale.Matched<q,raw_lo,n,half,factor>) ->
    Cell.Cell(Bool.not(Cell.odd(Forward.grid(q,raw_lo,raw_half,sticky))),Forward.grid(q,raw_lo,raw_half,sticky),
      Nat.double(Nat.mul(Nat.add(Nat.mul(n,d),r),factor)),Nat.mul(Nat.double(raw_half),d)):
  Scale.Matched{+lo,restored,small,split} = match_lo
  +m = Forward.grid(q,lo,half,sticky)
  +raw_m = Forward.grid(q,raw_lo,raw_half,sticky)
  +x = Nat.add(Nat.mul(n,d),r)
  +v = Nat.double(Nat.mul(x,factor))
  +z = Nat.mul(Nat.double(raw_half),d)
  +h = Nat.double(Nat.mul(half,d))
  +src = Nat.double(Nat.add(Nat.mul(q,h),Nat.add(Nat.mul(lo,d),r)))
  +cmp = scaled_cmp(lo,half,factor,raw_lo,raw_half,fp,restored,half_shape)
  +choice = move_choice(q,lo,half,raw_lo,raw_half,sticky,cmp)
  +scale_x = Equal.trans(Nat,Nat.mul(src,factor),Nat.mul(Nat.double(x),factor),v,
    Equal.cong(Nat,Nat,k => Nat.mul(k,factor),src,Nat.double(x),coarse_source(q,lo,half,n,d,r,split)),N.double_mul_sym(x,factor))
  +scale_d = span_at(half,raw_half,factor,d,half_shape)
  %Equal.sym(Nat,raw_m,m,choice) : Cell.Cell(Bool.not(Cell.odd(_)),_,v,z)
  %scale_x : Cell.Cell(Bool.not(Cell.odd(m)),m,_,z)
  %scale_d : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.mul(src,factor),_)
  Grid.scaled(Bool.not(Cell.odd(m)),m,src,h,factor,fp,Forward.exact(q,lo,half,d,r,sticky,dp,hp,small,fit,loss))
