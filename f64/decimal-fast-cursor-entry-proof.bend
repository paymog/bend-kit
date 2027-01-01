import Base
import ./f64.bend as F
import ./decimal-fast-short-cell-proof.bend as Cursor
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-fast-center-entry-proof.bend as Center
import ./decimal-fast-half-proof.bend as Half
import ./decimal-fast-twice-proof.bend as Twice
import ./decimal-fast-initial-window-proof.bend as Init
import ./decimal-fast-nonempty-proof.bend as Nonempty
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-sub-proof.bend as Sub
import ./decimal-fast-div10-proof.bend as D
import ./decimal-retained-proof.bend as Scale
import ./decimal-nearest-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def state(+near: Bool,+even: Bool,+index: U32,+l: F.W2,+h: F.W2,+q: F.W2,+lex: Bool,+hex: Bool,+half: Bool,+exact: Bool) -> Trace.State:
  +lo = F.Fast.inc(Bool.not(Bool.and(lex,even)),l)
  +hi = F.Fast.dec(Bool.and(hex,Bool.not(even)),h)
  +raw = Bool.and(half,Bool.or(Bool.not(exact),F.Fast.odd(q)))
  Trace.Cursor{lo,hi,q,index,near,F.Fast.round.in(near,lo,hi,q,raw),Bool.or(half,Bool.not(exact))}

def render_at(+near: Bool,+even: Bool,+index: U32,l: F.W4,h: F.W4,c: F.W4,+lex: Bool,+hex: Bool,+half: Bool,+exact: Bool,lost: Bool) ->
    {Trace.run(19n,state(near,even,index,F.Fast.low(l),F.Fast.low(h),F.Fast.low(c),lex,hex,half,exact)) ==
      F.Fast.show.center(near,even,index,l,lex,h,hex,half,exact,(c,lost)) : String}:
  {==}

def ready_at(+cap: Nat,+near: Bool,+even: Bool,+index: U32,+l: F.W2,+h: F.W2,+q: F.W2,+lex: Bool,+hex: Bool,+half: Bool,+exact: Bool,
    +a: Nat,+b: Nat,+n: Nat,+d: Nat,pos: N.lt(0n,d),+word: {L.pow2(32n) == cap : Nat},
    rooms: Clamp.HighRoom(cap,l) & Clamp.HighRoom(cap,l),q_room: Clamp.HighRoom(cap,q),
    +h_pos: N.le(1n,W.rank(cap,h)),+gap: N.le(Nat.add(a,Nat.mul(2n,d)),b),
    +lower: N.le(Nat.mul(W.rank(cap,l),d),a),+upper: N.lt(b,Nat.mul(1n+W.rank(cap,h),d)),
    l_floor: Init.Edge<W.rank(cap,l),d,a,lex>,h_floor: Init.Edge<W.rank(cap,h),d,b,hex>,
    center: Center.Center<d,n,W.rank(cap,q),half,exact,F.Fast.odd(q)>,symmetry: {Bool.or(near,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool}) ->
    Cursor.CursorCell<cap,even,a,b,n,d,state(near,even,index,l,h,q,lex,hex,half,exact)>:
  (l_inc,l_room) = rooms
  Center.Center{r,rank,room,tail,side} = center
  +up = Bool.not(Bool.and(lex,even))
  +down = Bool.and(hex,Bool.not(even))
  +ll = F.Fast.inc(up,l)
  +hh = F.Fast.dec(down,h)
  +lv = W.rank(cap,l)
  +hv = W.rank(cap,h)
  +native_lo = Clamp.rank_increment(cap,up,l,ll,Clamp.increment(up,cap,l,Scale.local_width(32n,cap,word),l_inc))
  +native_hi = Init.dec_rank(down,cap,h,word,h_pos)
  +ordered = Nonempty.chosen(lv,hv,W.rank(cap,ll),W.rank(cap,hh),up,down,native_lo,native_hi,Nonempty.floors(lv,hv,d,a,b,gap,lower,upper))
  grid = Init.native(even,a,b,d,cap,l,h,lex,hex,word,pos,l_room,h_pos,l_floor,h_floor)
  Cursor.CursorCell{r,rank,room,tail,grid,Bool.and(half,Bool.or(Bool.not(exact),F.Fast.odd(q))),{==},side,q_room,ordered,symmetry}
