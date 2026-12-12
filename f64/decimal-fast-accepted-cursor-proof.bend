import Base
import ./f64.bend as F
import ./decimal-fast-floor-route-proof.bend as Route
import ./decimal-fast-cursor-entry-proof.bend as Entry
import ./decimal-fast-short-render-proof.bend as Short
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-fast-short-cell-proof.bend as Cursor
import ./decimal-fast-short-budget-proof.bend as Budget
import ./decimal-fast-format-proof.bend as Format
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-fast-geometry-proof.bend as G
import ./decimal-fast-floor-scale-proof.bend as Scale
import ./decimal-fast-center-entry-proof.bend as Center
import ./decimal-fast-twice-proof.bend as Twice
import ./decimal-fast-half-proof.bend as Half
import ./decimal-fast-initial-window-proof.bend as Init
import ./decimal-fast-nonempty-proof.bend as Nonempty
import ./decimal-fast-entry-room-proof.bend as Room
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-render-fallback-proof.bend as Render
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-nearest-proof.bend as W
import ./decimal-fix-proof.bend as Fix
import ./decimal-add-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scale_two(+u: Nat,+d: Nat,+dc: Nat,e: {Nat.mul(2n,dc) == d : Nat}) -> {Nat.mul(2n,Nat.mul(u,dc)) == Nat.mul(u,d) : Nat}:
  Equal.trans(Nat,Nat.mul(2n,Nat.mul(u,dc)),Nat.mul(u,Nat.mul(2n,dc)),Nat.mul(u,d),Scale.factor(2n,u,dc),
    Equal.cong(Nat,Nat,j => Nat.mul(u,j),Nat.mul(2n,dc),d,e))

def exact_two(ex: Bool,+a: Nat,+b: Nat,p: Cell.Endpoint(ex,a,b)) -> Cell.Endpoint(ex,Nat.mul(2n,a),Nat.mul(2n,b)):
  match ex:
    case True{}: Equal.cong(Nat,Nat,j => Nat.mul(2n,j),a,b,p)
    case False{}: Cell.times_right_lt(a,b,2n,{==},p)

def scale_edge(+q: Nat,+d: Nat,+dc: Nat,+mid: Nat,+ex: Bool,+e: {Nat.mul(2n,dc) == d : Nat},
    floor: Init.Edge<q,dc,mid,ex>) -> Init.Edge<q,d,Nat.mul(2n,mid),ex>:
  Init.Edge{low,high,flag} = floor
  +a = Nat.mul(q,dc)
  +b = Nat.mul(1n+q,dc)
  +x = Nat.mul(2n,a)
  +y = Nat.mul(2n,b)
  +n = Nat.mul(2n,mid)
  +l = Nat.mul(q,d)
  +h = Nat.mul(1n+q,d)
  +rank = Equal.sym(Nat,x,l,scale_two(q,d,dc,e))
  Init.Edge{Cell.le_left_at(l,x,n,rank,Cell.times_right_le(a,mid,2n,low)),
    Floor.lt_right_at(n,y,h,scale_two(1n+q,d,dc,e),Cell.times_right_lt(mid,b,2n,{==},high)),
    Floor.endpoint_at(ex,l,x,n,rank,exact_two(ex,a,mid,flag))}

def center_word(+twice: F.W4) -> F.W2: F.Fast.low(Twice.retained(F.W4.shr(twice,1)))

def half_fit(+q: Nat,+t: Nat,+bit: Nat,+lim: Nat,eq: {Nat.add(Nat.mul(q,2n),bit) == t : Nat},fit: N.lt(t,Nat.mul(lim,2n))) -> N.lt(q,lim):
  +a = Nat.mul(q,2n)
  +b = Nat.mul(lim,2n)
  N.lt_of_mul_lt_mul_right(q,lim,2n,N.lt_of_le_of_lt(a,t,b,Cell.le_right_at(a,Nat.add(a,bit),t,eq,N.le_add_right(a,bit)),fit))

def center_at(+q: Nat,+t: Nat,+d: Nat,+mid: Nat,+half: Bool,+ex: Bool,+odd: Bool,pos: N.lt(0n,d),
    split: {D.push(2n,q,Twice.bit_num(half)) == t : Nat},edge: Init.Edge<t,d,Nat.mul(2n,mid),ex>) -> Center.Center<d,Nat.mul(2n,mid),q,half,ex,odd>:
  Init.Edge{l,h,e} = edge
  Center.ready(d,Nat.mul(2n,mid),t,q,half,ex,odd,pos,split,l,h,e)

def bring_edges(+cap: Nat,+hal: Nat,+near: Bool,+even: Bool,+index: U32,+a: Nat,+b: Nat,+mid: Nat,+d: Nat,+l: F.W2,+h: F.W2,+q: F.W2,+lex: Bool,+hex: Bool,+half: Bool,+ex: Bool,
    +word: {L.pow2(32n) == cap : Nat},+double: {Nat.add(hal,hal) == cap : Nat},+pos: N.lt(0n,d),+hp: N.lt(0n,hal),
    l_fit: N.lt(W.rank(cap,l),Nat.mul(hal,cap)),q_room: Clamp.HighRoom(cap,q),+gap: N.le(Nat.add(a,Nat.mul(2n,d)),b),
    lower: Init.Edge<W.rank(cap,l),d,a,lex>,upper: Init.Edge<W.rank(cap,h),d,b,hex>,
    center: Center.Center<d,Nat.mul(2n,mid),W.rank(cap,q),half,ex,F.Fast.odd(q)>,symmetry: {Bool.or(near,Nat.is_eq(Nat.add(a,b),Nat.mul(2n,mid))) == True{} : Bool}) ->
    Cursor.CursorCell<cap,even,a,b,Nat.mul(2n,mid),d,Entry.state(near,even,index,l,h,q,lex,hex,half,ex)>:
  Init.Edge{+ll,lh,le} = lower
  Init.Edge{hl,+hh,he} = upper
  +lv = W.rank(cap,l)
  +hv = W.rank(cap,h)
  +h_pos = N.le_trans(1n,2n+lv,hv,N.le_add_right(1n,1n+lv),Nonempty.floors(lv,hv,d,a,b,gap,ll,hh))
  Entry.ready_at(cap,near,even,index,l,h,q,lex,hex,half,ex,a,b,Nat.mul(2n,mid),d,pos,word,
    Short.copy_room(cap,l,Room.room(cap,hal,l,word,double,l_fit,hp)),q_room,h_pos,gap,ll,hh,Init.Edge{ll,lh,le},Init.Edge{hl,hh,he},center,symmetry)

def Transfer(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+d: Nat,+index: U32,+cell: Sc.Ratio) -> Type:
  @+t: Trace.State -> @+k: Nat -> {Nat.add(U32.to_nat(Trace.cursor(t)),k) == U32.to_nat(index) : Nat} ->
  Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,Trace.picked(t)),Nat.mul(Nat.pow(10n,k),d))) ->
  Mid.rational_at(even,cell,Format.ratio_num(Trace.cursor(t),W.rank(cap,Trace.picked(t))),Format.ratio_den(Trace.cursor(t)))

def shifted_render(+near: Bool,+even: Bool,+index: U32,+l: F.W4,+h: F.W4,+lex: Bool,+hex: Bool,+half: Bool,+ex: Bool,shifted: F.W4 & Bool) ->
    {Trace.run(19n,Entry.state(near,even,index,F.Fast.low(l),F.Fast.low(h),F.Fast.low(Twice.retained(shifted)),lex,hex,half,ex)) ==
      F.Fast.show.center(near,even,index,l,lex,h,hex,half,ex,shifted) : String}:
  (w,lost) = shifted
  Entry.render_at(near,even,index,l,h,w,lex,hex,half,ex,lost)

def width_at(+cap: Nat,+q: F.W2,+s: Trace.State,+upper: Nat,+lim: Nat,center: {Budget.center(s) == q : F.W2},
    fit: N.lt(W.rank(cap,q),lim),small: N.le(lim,upper)) -> N.lt(W.rank(cap,Budget.center(s)),upper):
  %Equal.sym(F.W2,Budget.center(s),q,center) : N.lt(W.rank(cap,_),upper)
  N.lt_of_lt_of_le(W.rank(cap,q),lim,upper,fit,small)

def choose(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+near: Bool,+even: Bool,+index: U32,+cell: Sc.Ratio,+a: Nat,+b: Nat,+d: Nat,+dc: Nat,+mid: Nat,
    +l: F.W4,+h: F.W4,+c: F.W4,+lex: Bool,+hex: Bool,+ex: Bool,
    +word: {L.pow2(32n) == cap : Nat},+double: {Nat.add(hal,hal) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),
    radix: Fix.Radix<base,cap>,add: A.Radix<base,cap>,ten: N.le(10n,base),+cap_pos: N.lt(0n,cap),+hp: N.lt(0n,hal),+d_pos: N.lt(0n,d),
    d_eq: {Nat.mul(2n,dc) == d : Nat},+wide: {Nat.mul(Nat.mul(hal,cap),2n) == Product.block(cap) : Nat},
    small: N.le(Nat.mul(hal,cap),Nat.pow(10n,20n)),i_min: N.le(58n,U32.to_nat(index)),i_max: N.le(U32.to_nat(index),750n),
    lo: Route.Taken<cap,d,a,Nat.mul(hal,cap),F.Floor{l,lex}>,hi: Route.Taken<cap,d,b,Nat.mul(hal,cap),F.Floor{h,hex}>,
    twice: Route.Taken<cap,dc,mid,Product.block(cap),F.Floor{c,ex}>,cell_fit: G.Geometry<near,a,b,mid,d>,transfer: Transfer(cap,even,a,b,d,index,cell)) ->
    Render.Reader<base,sign,F.Fast.show.floors(near,even,index,F.Floor{l,lex},F.Floor{h,hex},F.Floor{c,ex}),even,cell>:
  Route.Taken{lr,lf,ledge} = lo
  Route.Taken{_,_,hedge} = hi
  Route.Taken{cr,+cf,cedge} = twice
  G.Geometry{apos,left,right,gap,symmetry} = cell_fit
  +l0 = F.Fast.low(l)
  +h0 = F.Fast.low(h)
  +q = center_word(c)
  +half = F.Fast.odd(F.Fast.low(c))
  +lim = Nat.mul(hal,cap)
  +rank = Q.rank(c,cap)
  +out = W.rank(cap,q)
  +bits = Twice.exact(cap,c,word,cap_pos,cf)
  +tail = Twice.bit_num(half)
  +split = Equal.trans(Nat,D.push(2n,out,tail),rank,W.rank(cap,F.Fast.low(c)),bits,Equal.sym(Nat,W.rank(cap,F.Fast.low(c)),rank,cr))
  +q_fit = half_fit(out,rank,tail,lim,bits,Floor.lt_right_at(rank,Product.block(cap),Nat.mul(lim,2n),Equal.sym(Nat,Nat.mul(lim,2n),Product.block(cap),wide),cf))
  +state = Entry.state(near,even,index,l0,h0,q,lex,hex,half,ex)
  +text = F.Fast.show.floors(near,even,index,F.Floor{l,lex},F.Floor{h,hex},F.Floor{c,ex})
  +out_eq = Equal.sym(String,Trace.run(19n,state),text,shifted_render(near,even,index,l,h,lex,hex,half,ex,F.W4.shr(c,1)))
  +lower = D.lt_at(W.rank(cap,l0),Q.rank(l,cap),lim,lr,lf)
  start = bring_edges(cap,hal,near,even,index,a,b,mid,d,l0,h0,q,lex,hex,half,ex,word,double,d_pos,hp,
    lower,Room.room(cap,hal,q,word,double,q_fit,hp),gap,ledge,hedge,
    center_at(out,W.rank(cap,F.Fast.low(c)),d,mid,half,ex,F.Fast.odd(q),d_pos,split,scale_edge(W.rank(cap,F.Fast.low(c)),d,dc,mid,ex,d_eq,cedge)),symmetry)
  budget = width_at(cap,q,state,Nat.pow(10n,20n),lim,{==},q_fit,small)
  route : Short.Transfer(cap,even,a,b,d,state,cell) = transfer
  checked : Render.Reader<base,sign,Trace.run(19n,state),even,cell> =
    Short.exact(base,cap,bias,sign,even,a,b,Nat.mul(2n,mid),d,cell,state,word,bias_eq,ascii,radix,add,ten,cap_pos,d_pos,apos,left,right,i_min,i_max,budget,start,route)
  Render.spelling(base,sign,text,Trace.run(19n,state),even,cell,out_eq,checked)

def on_floors(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+near: Bool,+even: Bool,+index: U32,+cell: Sc.Ratio,+a: Nat,+b: Nat,+d: Nat,+dc: Nat,+mid: Nat,
    word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),
    radix: Fix.Radix<base,cap>,add: A.Radix<base,cap>,ten: N.le(10n,base),cap_pos: N.lt(0n,cap),hp: N.lt(0n,hal),d_pos: N.lt(0n,d),
    d_eq: {Nat.mul(2n,dc) == d : Nat},wide: {Nat.mul(Nat.mul(hal,cap),2n) == Product.block(cap) : Nat},
    small: N.le(Nat.mul(hal,cap),Nat.pow(10n,20n)),i_min: N.le(58n,U32.to_nat(index)),i_max: N.le(U32.to_nat(index),750n),
    cell_fit: G.Geometry<near,a,b,mid,d>,transfer: Transfer(cap,even,a,b,d,index,cell),
    l: F.Floor,h: F.Floor,c: F.Floor,lo: Route.Taken<cap,d,a,Nat.mul(hal,cap),l>,hi: Route.Taken<cap,d,b,Nat.mul(hal,cap),h>,
    twice: Route.Taken<cap,dc,mid,Product.block(cap),c>) -> Render.Reader<base,sign,F.Fast.show.floors(near,even,index,l,h,c),even,cell>:
  match l h c:
    case F.Floor{lp,le} F.Floor{hp0,he} F.Floor{cp,ce}:
      choose(base,cap,hal,bias,sign,near,even,index,cell,a,b,d,dc,mid,lp,hp0,cp,le,he,ce,word,double,bias_eq,ascii,radix,add,ten,cap_pos,hp,d_pos,
        d_eq,wide,small,i_min,i_max,lo,hi,twice,cell_fit,transfer)
