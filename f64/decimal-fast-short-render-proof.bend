import Base
import ./f64.bend as F
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-fast-path-copy-proof.bend as Copy
import ./decimal-fast-short-cell-proof.bend as Cursor
import ./decimal-fast-short-budget-proof.bend as Budget
import ./decimal-fast-short-index-proof.bend as Index
import ./decimal-fast-midpoint-side-proof.bend as MidSide
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-fast-grid-proof.bend as Grid
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-nonempty-proof.bend as Nonempty
import ./decimal-fast-length-proof.bend as Length
import ./decimal-fast-format-proof.bend as Format
import ./decimal-render-fallback-proof.bend as Render
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-retained-proof.bend as Scale
import ./decimal-nearest-proof.bend as W
import ./decimal-fix-proof.bend as Fix
import ./decimal-add-proof.bend as Add
import ./decimal-positive-cut-proof.bend as Positive
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def copy_room(+cap: Nat,w: F.W2,proof: Clamp.HighRoom(cap,w)) -> Clamp.HighRoom(cap,w) & Clamp.HighRoom(cap,w):
  match w:
    case F.W2{+h,l}:
      +r : N.lt(1n+U32.to_nat(h),cap) = proof
      (r,r)

def chosen_rank(+cap: Nat,+up: Bool,+q: F.W2,word: {L.pow2(32n) == cap : Nat},fit: Clamp.HighRoom(cap,q)) ->
    N.le(W.rank(cap,F.Fast.inc(up,q)),1n+W.rank(cap,q)):
  +x = W.rank(cap,F.Fast.inc(up,q))
  +y = W.rank(cap,q)
  Nonempty.cap_succ(x,y,up,Clamp.rank_increment(cap,up,q,F.Fast.inc(up,q),Clamp.increment(up,cap,q,Scale.local_width(32n,cap,word),fit)))

def positive(even: Bool,+a: Nat,+b: Nat,+q: Nat,+d: Nat,a_pos: N.lt(0n,a),got: Sym.Symmetric(even,a,b,Nat.mul(q,d))) ->
    N.lt(0n,q) & Sym.Symmetric(even,a,b,Nat.mul(q,d)):
  match even:
    case True{}:
      (+lo,hi) = got
      (N.lt_of_mul_lt_mul_right(0n,q,d,N.lt_of_lt_of_le(0n,a,Nat.mul(q,d),a_pos,lo)),(lo,hi))
    case False{}:
      (+lo,hi) = got
      (N.lt_of_mul_lt_mul_right(0n,q,d,N.lt_of_le_of_lt(0n,a,Nat.mul(q,d),N.le_of_lt(0n,a,a_pos),lo)),(lo,hi))

def picked_rooms(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+l: F.W2,+h: F.W2,+q: F.W2,
    +near: Bool,+up: Bool,+raw: Bool,+r: Nat,+word: {L.pow2(32n) == cap : Nat},a_pos: N.lt(0n,a),
    left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    +rank: {Nat.add(Nat.mul(W.rank(cap,q),Nat.mul(2n,d)),r) == n : Nat},fit: N.lt(r,Nat.mul(2n,d)),
    grid: Grid.ExactWindow<even,a,b,d,W.rank(cap,l),W.rank(cap,h)>,
    decision: {up == F.Fast.round.in(near,l,h,q,raw) : Bool},side: Sym.Side(raw,r,d),
    rooms: Clamp.HighRoom(cap,q) & Clamp.HighRoom(cap,q),nonempty: N.le(W.rank(cap,l),W.rank(cap,h)),
    symmetry: {Bool.or(near,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool}) ->
    N.le(W.rank(cap,F.Fast.inc(up,q)),1n+W.rank(cap,q)) &
    (N.lt(0n,W.rank(cap,F.Fast.inc(up,q))) & Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,F.Fast.inc(up,q)),d))):
  (small,clip) = rooms
  +v = W.rank(cap,q)
  (chosen_rank(cap,up,q,word,small),
    positive(even,a,b,W.rank(cap,F.Fast.inc(up,q)),d,a_pos,
      Cursor.choose_at(cap,even,a,b,n,d,l,h,q,near,up,raw,r,word,decision,side,clip,nonempty,symmetry,rank,grid,
        MidSide.bracket(a,b,v,d,n,r,rank,fit,left,right))))

def picked_at(s: Trace.State,+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,
    +word: {L.pow2(32n) == cap : Nat},a_pos: N.lt(0n,a),left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    proof: Cursor.CursorCell<cap,even,a,b,n,d,s>) ->
    N.le(W.rank(cap,Trace.picked(s)),1n+W.rank(cap,Budget.center(s))) &
    (N.lt(0n,W.rank(cap,Trace.picked(s))) & Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,Trace.picked(s)),d))):
  match s:
    case Trace.Cursor{+l,+h,+q,+i,+near,+up,+live}:
      Cursor.CursorCell{+r,+rank,fit,_,grid,+raw,decision,side,room,nonempty,symmetry} = proof
      picked_rooms(cap,even,a,b,n,d,l,h,q,near,up,raw,r,word,a_pos,left,right,rank,fit,grid,decision,side,copy_room(cap,q,room),nonempty,symmetry)

def Transfer(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+d: Nat,+s: Trace.State,+cell: Sc.Ratio) -> Type:
  @+t: Trace.State -> @+steps: Nat ->
  {Nat.add(U32.to_nat(Trace.cursor(t)),steps) == U32.to_nat(Trace.cursor(s)) : Nat} ->
  Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,Trace.picked(t)),Nat.mul(Nat.pow(10n,steps),d))) ->
  Mid.rational_at(even,cell,Format.ratio_num(Trace.cursor(t),W.rank(cap,Trace.picked(t))),Format.ratio_den(Trace.cursor(t)))

def with_room(+half: Nat,+cap: Nat,+bias: Nat,+sign: Bool,+even: Bool,+cell: Sc.Ratio,+t: Trace.State,
    word: {L.pow2(32n) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<half,cap>,
    add: Add.Radix<half,cap>,ten: N.le(10n,half),live: N.lt(0n,W.rank(cap,Trace.picked(t))),
    room: N.le(U32.to_nat(Trace.cursor(t)),750n) & N.le(Nat.add(Shape.len(Format.digits(Trace.picked(t))),750n),Nat.add(714n,U32.to_nat(Trace.cursor(t)))),
    inside: Mid.rational_at(even,cell,Format.ratio_num(Trace.cursor(t),W.rank(cap,Trace.picked(t))),Format.ratio_den(Trace.cursor(t)))) ->
    Render.Reader<half,sign,Trace.render(t),even,cell>:
  (lo,hi) = room
  Format.exact(half,cap,bias,sign,Trace.cursor(t),Trace.picked(t),even,cell,word,bias_eq,ascii,radix,add,ten,lo,hi,live,inside)

def with_budget(+half: Nat,+cap: Nat,+bias: Nat,+sign: Bool,+even: Bool,+a: Nat,+b: Nat,+d: Nat,+cell: Sc.Ratio,+s: Trace.State,+t: Trace.State,+k: Nat,
    word: {L.pow2(32n) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<half,cap>,
    +add: Add.Radix<half,cap>,+ten: N.le(10n,half),cap_pos: N.lt(0n,cap),
    lo: N.le(57n,U32.to_nat(Trace.cursor(s))),hi: N.le(U32.to_nat(Trace.cursor(s)),750n),
    +index: {Nat.add(U32.to_nat(Trace.cursor(t)),k) == U32.to_nat(Trace.cursor(s)) : Nat},
    budget: Budget.Budget<cap,t,k,20n>,
    selected: N.le(W.rank(cap,Trace.picked(t)),1n+W.rank(cap,Budget.center(t))) &
      (N.lt(0n,W.rank(cap,Trace.picked(t))) & Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,Trace.picked(t)),Nat.mul(Nat.pow(10n,k),d)))),
    transfer: Transfer(cap,even,a,b,d,s,cell)) -> Render.Reader<half,sign,Trace.render(t),even,cell>:
  Budget.Budget{+left,balance,bound} = budget
  (picked,(+live,inside)) = selected
  +w = Trace.picked(t)
  +x = W.rank(cap,w)
  +y = W.rank(cap,Budget.center(t))
  +len = Shape.len(Format.digits(w))
  +lim = Nat.pow(10n,1n+left)
  +limit = N.lt_of_le_of_lt(x,1n+y,lim,picked,Budget.carry_room(y,left,bound))
  +digit_count = Length.bound(20n,1n+left,half,cap,w,Nil{},add,ten,cap_pos,live,limit)
  +at_most = Cell.le_right_at(len,Nat.add(1n+left,0n),1n+left,N.add_zero(1n+left),digit_count)
  +ledger = Equal.cong(Nat,Nat,j => 1n+j,Nat.add(left,k),20n,balance)
  +size = Cell.le_right_at(Nat.add(len,k),Nat.add(1n+left,k),21n,ledger,N.add_le_add_right(len,1n+left,k,at_most))
  with_room(half,cap,bias,sign,even,cell,t,word,bias_eq,ascii,radix,add,ten,live,
    Index.format_room(len,U32.to_nat(Trace.cursor(s)),U32.to_nat(Trace.cursor(t)),k,index,hi,lo,size),transfer(t,k,index,inside))

def with_paths(+out: String,+half: Nat,+cap: Nat,+bias: Nat,+sign: Bool,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+cell: Sc.Ratio,+s: Trace.State,+t: Trace.State,+k: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<half,cap>,
    +add: Add.Radix<half,cap>,+ten: N.le(10n,half),cap_pos: N.lt(0n,cap),+pos: N.lt(0n,d),
    a_pos: N.lt(0n,a),left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    +lo: N.le(58n,U32.to_nat(Trace.cursor(s))),hi: N.le(U32.to_nat(Trace.cursor(s)),750n),
    budget: N.lt(W.rank(cap,Budget.center(s)),Nat.pow(10n,20n)),+fit: N.le(k,19n),text: {out == Trace.render(t) : String},
    prior: Cursor.CursorCell<cap,even,a,b,n,d,s>,paths: Trace.Path<s,t,k> & Trace.Path<s,t,k> & Trace.Path<s,t,k>,
    transfer: Transfer(cap,even,a,b,d,s,cell)) -> Render.Reader<half,sign,out,even,cell>:
  (geometry,digits,index) = paths
  +den = Nat.mul(Nat.pow(10n,k),d)
  +base = U32.to_nat(Trace.cursor(s))
  geometry_at = Cursor.path(19n,s,t,k,cap,half,even,a,b,n,d,geometry,fit,add,ten,pos,prior)
  Render.spelling(half,sign,out,Trace.render(t),even,cell,text,
    with_budget(half,cap,bias,sign,even,a,b,d,cell,s,t,k,word,bias_eq,ascii,radix,add,ten,cap_pos,
      N.le_trans(57n,58n,base,{==},lo),hi,
      Index.path(19n,s,t,k,index,fit,N.le_trans(k,19n,base,fit,N.le_trans(19n,58n,base,{==},lo))),
      Budget.path(19n,20n,s,t,k,cap,half,digits,fit,{==},budget,add,ten),
      picked_at(t,cap,even,a,b,n,den,word,a_pos,left,right,geometry_at),transfer))

def with_run(+out: String,+half: Nat,+cap: Nat,+bias: Nat,+sign: Bool,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+cell: Sc.Ratio,+s: Trace.State,
    word: {L.pow2(32n) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<half,cap>,
    add: Add.Radix<half,cap>,ten: N.le(10n,half),cap_pos: N.lt(0n,cap),pos: N.lt(0n,d),
    a_pos: N.lt(0n,a),left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    lo: N.le(58n,U32.to_nat(Trace.cursor(s))),hi: N.le(U32.to_nat(Trace.cursor(s)),750n),
    budget: N.lt(W.rank(cap,Budget.center(s)),Nat.pow(10n,20n)),
    prior: Cursor.CursorCell<cap,even,a,b,n,d,s>,run: Trace.Ran<19n,s,out>,
    transfer: Transfer(cap,even,a,b,d,s,cell)) -> Render.Reader<half,sign,out,even,cell>:
  Trace.Ran{+t,+k,+fit,path,text} = run
  with_paths(out,half,cap,bias,sign,even,a,b,n,d,cell,s,t,k,word,bias_eq,ascii,radix,add,ten,cap_pos,pos,a_pos,left,right,lo,hi,
    budget,fit,text,prior,Copy.path(19n,s,t,k,path,fit),transfer)

def exact(+half: Nat,+cap: Nat,+bias: Nat,+sign: Bool,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+cell: Sc.Ratio,+s: Trace.State,
    word: {L.pow2(32n) == cap : Nat},bias_eq: {L.pow2(30n) == bias : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<half,cap>,
    add: Add.Radix<half,cap>,ten: N.le(10n,half),cap_pos: N.lt(0n,cap),pos: N.lt(0n,d),
    a_pos: N.lt(0n,a),left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    lo: N.le(58n,U32.to_nat(Trace.cursor(s))),hi: N.le(U32.to_nat(Trace.cursor(s)),750n),
    budget: N.lt(W.rank(cap,Budget.center(s)),Nat.pow(10n,20n)),
    prior: Cursor.CursorCell<cap,even,a,b,n,d,s>,transfer: Transfer(cap,even,a,b,d,s,cell)) ->
    Render.Reader<half,sign,Trace.run(19n,s),even,cell>:
  with_run(Trace.run(19n,s),half,cap,bias,sign,even,a,b,n,d,cell,s,word,bias_eq,ascii,radix,add,ten,cap_pos,pos,
    a_pos,left,right,lo,hi,budget,prior,Trace.go(19n,s),transfer)
