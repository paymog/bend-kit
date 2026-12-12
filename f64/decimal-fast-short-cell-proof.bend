import Base
import ./f64.bend as F
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-fast-short-budget-proof.bend as Budget
import ./decimal-fast-window-proof.bend as Window
import ./decimal-fast-grid-proof.bend as Grid
import ./decimal-fast-center-proof.bend as Center
import ./decimal-fast-midpoint-side-proof.bend as Side
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-fast-order-proof.bend as PackedOrder
import ./decimal-fast-quotient-room-proof.bend as Room
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-nearest-proof.bend as W
import ./decimal-add-proof.bend as Add
import ./decimal-retained-proof.bend as Scale
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def tail(s: Trace.State) -> Bool:
  match s:
    case Trace.Cursor{_,_,_,_,_,_,live}: live

def near(s: Trace.State) -> Bool:
  match s:
    case Trace.Cursor{_,_,_,_,asymmetric,_,_}: asymmetric

def Low(s: Trace.State) -> F.W2:
  match s:
    case Trace.Cursor{lo,_,_,_,_,_,_}: lo

def High(s: Trace.State) -> F.W2:
  match s:
    case Trace.Cursor{_,hi,_,_,_,_,_}: hi

def round(s: Trace.State) -> Bool:
  match s:
    case Trace.Cursor{_,_,_,_,_,up,_}: up

type CursorCell<-cap: Nat,-even: Bool,-a: Nat,-b: Nat,-n: Nat,-d: Nat,-state: Trace.State> is Type:
  CursorCell{r: Nat,center: {D.push(Nat.mul(2n,d),W.rank(cap,Budget.center(state)),r) == n : Nat},
    center_fit: N.lt(r,Nat.mul(2n,d)),sticky: {tail(state) == Nat.is_lt(0n,r) : Bool},
    grid: Grid.ExactWindow<even,a,b,d,W.rank(cap,Low(state)),W.rank(cap,High(state))>,
    raw: Bool,decision: {round(state) == F.Fast.round.in(near(state),Low(state),High(state),Budget.center(state),raw) : Bool},
    side: Sym.Side(raw,r,d),room: Clamp.HighRoom(cap,Budget.center(state)),
    nonempty: N.le(W.rank(cap,Low(state)),W.rank(cap,High(state))),
    symmetric: {Bool.or(near(state),Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool}}

def side_for(nearby: Bool,+up: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+q: Nat,+r: Nat,
    symmetric: {Bool.or(nearby,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool},
    rank: {D.push(Nat.mul(2n,d),q,r) == n : Nat},side: Sym.Side(up,r,d)) -> Grid.SymmetricRound(nearby,up,a,b,q,d):
  match nearby:
    case True{}: Unit{}
    case False{}: Side.symmetric(up,a,b,q,d,n,r,rank,N.eq_of_is_eq(Nat.add(a,b),n,symmetric),side)

def choose_at(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+l: F.W2,+h: F.W2,+q: F.W2,+asymmetric: Bool,+up: Bool,+raw: Bool,+r: Nat,
    word: {L.pow2(32n) == cap : Nat},decision: {up == F.Fast.round.in(asymmetric,l,h,q,raw) : Bool},side: Sym.Side(raw,r,d),
    room: Clamp.HighRoom(cap,q),nonempty: N.le(W.rank(cap,l),W.rank(cap,h)),symmetry: {Bool.or(asymmetric,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool},
    rank: {D.push(Nat.mul(2n,d),W.rank(cap,q),r) == n : Nat},grid: Grid.ExactWindow<even,a,b,d,W.rank(cap,l),W.rank(cap,h)>,
    bounds: N.lt(Nat.mul(W.rank(cap,q),d),b) & N.lt(a,Nat.mul(1n+W.rank(cap,q),d))) ->
    Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,F.Fast.inc(up,q)),d)):
  (below,above) = bounds
  %Equal.sym(Bool,up,F.Fast.round.in(asymmetric,l,h,q,raw),decision) : Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,F.Fast.inc(_,q)),d))
  Grid.selected_cell(asymmetric,even,raw,a,b,d,cap,l,h,q,word,room,nonempty,below,above,
    side_for(asymmetric,raw,a,b,n,d,W.rank(cap,q),r,symmetry,rank,side),grid)

def select_at(s: Trace.State,+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,
    word: {L.pow2(32n) == cap : Nat},left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n)),
    state: CursorCell<cap,even,a,b,n,d,s>) -> Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,Trace.picked(s)),d)):
  match s:
    case Trace.Cursor{+l,+h,+q,_,+asymmetric,+up,_}:
      CursorCell{+r,+rank,fit,_,grid,+raw,decision,side,room,nonempty,symmetry} = state
      choose_at(cap,even,a,b,n,d,l,h,q,asymmetric,up,raw,r,word,decision,side,room,nonempty,symmetry,rank,grid,
        Side.bracket(a,b,W.rank(cap,q),d,n,r,rank,fit,left,right))

def twice_scale(+d: Nat) -> {Nat.mul(10n,Nat.mul(2n,d)) == Nat.mul(2n,Nat.mul(10n,d)) : Nat}:
  +x = Nat.mul(Nat.mul(10n,2n),d)
  +y = Nat.mul(Nat.mul(2n,10n),d)
  Equal.trans(Nat,Nat.mul(10n,Nat.mul(2n,d)),x,Nat.mul(2n,Nat.mul(10n,d)),Equal.sym(Nat,x,Nat.mul(10n,Nat.mul(2n,d)),N.mul_assoc(10n,2n,d)),
    Equal.trans(Nat,x,y,Nat.mul(2n,Nat.mul(10n,d)),{==},N.mul_assoc(2n,10n,d)))

def coarse(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+old: F.W2,+l: F.W2,+h: F.W2,+q: F.W2,+digit: U32,+ix: U32,+asymmetric: Bool,+live: Bool,+r: Nat,
    +pos: N.lt(0n,d),+word: {L.pow2(32n) == cap : Nat},+split: {D.push(10n,W.rank(cap,q),U32.to_nat(digit)) == W.rank(cap,old) : Nat},
    ten: N.lt(U32.to_nat(digit),10n),rank: {D.push(Nat.mul(2n,d),W.rank(cap,old),r) == n : Nat},+fit: N.lt(r,Nat.mul(2n,d)),
    +sticky: {live == Nat.is_lt(0n,r) : Bool},
    grid: Grid.ExactWindow<even,a,b,Nat.mul(10n,d),W.rank(cap,l),W.rank(cap,h)>,
    nonempty: N.le(W.rank(cap,l),W.rank(cap,h)),symmetry: {Bool.or(asymmetric,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool}) ->
    CursorCell<cap,even,a,b,n,Nat.mul(10n,d),Trace.advance(l,h,q,digit,ix,asymmetric,live)>:
  +d2 = Nat.mul(2n,d)
  +scale = Nat.mul(10n,d)
  +next2 = Nat.mul(2n,scale)
  +r0 = D.push(d2,U32.to_nat(digit),r)
  +q0 = W.rank(cap,q)
  +from = D.push(Nat.mul(10n,d2),q0,r0)
  +to = D.push(next2,q0,r0)
  +scale_eq = twice_scale(d)
  +ledger = Equal.trans(Nat,to,from,n,Equal.cong(Nat,Nat,j => D.push(j,q0,r0),next2,Nat.mul(10n,d2),Equal.sym(Nat,Nat.mul(10n,d2),next2,scale_eq)),
    Equal.trans(Nat,from,D.push(d2,W.rank(cap,old),r),n,
      Equal.sym(Nat,D.push(d2,W.rank(cap,old),r),from,Center.recombine(d2,W.rank(cap,old),U32.to_nat(digit),r,q0,split)),rank))
  +new_fit : N.lt(r0,next2) = (%scale_eq : N.lt(r0,_); Center.next_bound(d2,U32.to_nat(digit),r,fit,ten))
  +d2_pos = Scale.scale_strict(0n,2n,d,pos,{==})
  +odd = F.Fast.odd(q)
  +raw = Center.native_round(digit,odd,live)
  side : Sym.Side(raw,r0,scale) = (%Equal.sym(Nat,scale,Nat.mul(5n,d2),N.mul_assoc(5n,2n,d)) : Sym.Side(raw,r0,_);
    Center.coarse_round(digit,r,d2,odd,live,d2_pos,fit,sticky))
  CursorCell{r0,ledger,new_fit,Center.digit_tail(digit,r,d2,live,d2_pos,sticky),grid,raw,{==},side,
    Room.from_parts(cap,old,q,digit,word,split),nonempty,symmetry}

def coarse_parts(+cap: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,+old: F.W2,+l: F.W2,+h: F.W2,+q: F.W2,+digit: U32,+ix: U32,+asymmetric: Bool,+live: Bool,+r: Nat,
    pos: N.lt(0n,d),word: {L.pow2(32n) == cap : Nat},div: D.Exact(cap,old,(q,digit)),rank: {D.push(Nat.mul(2n,d),W.rank(cap,old),r) == n : Nat},
    fit: N.lt(r,Nat.mul(2n,d)),sticky: {live == Nat.is_lt(0n,r) : Bool},
    grid: Grid.ExactWindow<even,a,b,Nat.mul(10n,d),W.rank(cap,l),W.rank(cap,h)>,
    nonempty: N.le(W.rank(cap,l),W.rank(cap,h)),symmetry: {Bool.or(asymmetric,Nat.is_eq(Nat.add(a,b),n)) == True{} : Bool}) ->
    CursorCell<cap,even,a,b,n,Nat.mul(10n,d),Trace.advance(l,h,q,digit,ix,asymmetric,live)>:
  (split,ten) = div
  coarse(cap,even,a,b,n,d,old,l,h,q,digit,ix,asymmetric,live,r,pos,word,split,ten,rank,fit,sticky,grid,nonempty,symmetry)

def move_at(s: Trace.State,+t: Trace.State,+cap: Nat,+half: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,
    +lo: F.W2,+lr: U32,+hi: F.W2,+hr: U32,+q: F.W2,+digit: U32,valid: Trace.Valid(s,t,lo,lr,hi,hr,q,digit),
    +radix: Add.Radix<half,cap>,+ten: N.le(10n,half),pos: N.lt(0n,d),prior: CursorCell<cap,even,a,b,n,d,s>) ->
    CursorCell<cap,even,a,b,n,Nat.mul(10n,d),t>:
  match s:
    case Trace.Cursor{+l,+h,+c,+ix,+asymmetric,_,+live}:
      (l_eq,h_eq,c_eq,ok,advanced) = valid
      Add.Radix{_,+word,_,_} = radix
      CursorCell{r,rank,fit,sticky,grid,_,_,_,_,_,symmetry} = prior
      +ll = Window.Ceiling((lo,lr))
      le = D.exact_on(cap,l,(lo,lr),l_eq,D.exact(half,cap,l,radix,ten))
      he = D.exact_on(cap,h,(hi,hr),h_eq,D.exact(half,cap,h,radix,ten))
      ce = D.exact_on(cap,c,(q,digit),c_eq,D.exact(half,cap,c,radix,ten))
      +nonempty : N.le(W.rank(cap,ll),W.rank(cap,hi)) = (%PackedOrder.ge(cap,hi,ll,word) : {_ == True{} : Bool}; ok)
      %advanced : CursorCell<cap,even,a,b,n,Nat.mul(10n,d),_>
      coarse_parts(cap,even,a,b,n,d,c,ll,hi,q,digit,ix,asymmetric,live,r,pos,word,ce,rank,fit,sticky,
        Grid.packed(even,a,b,d,cap,l,h,(lo,lr),(hi,hr),le,he,word,grid),nonempty,symmetry)

def move(+s: Trace.State,+t: Trace.State,+cap: Nat,+half: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,
    edge: Trace.Move<s,t>,radix: Add.Radix<half,cap>,ten: N.le(10n,half),pos: N.lt(0n,d),
    prior: CursorCell<cap,even,a,b,n,d,s>) -> CursorCell<cap,even,a,b,n,Nat.mul(10n,d),t>:
  Trace.Step{lo,lr,hi,hr,q,digit,valid} = edge
  move_at(s,t,cap,half,even,a,b,n,d,lo,lr,hi,hr,q,digit,valid,radix,ten,pos,prior)

def path(fuel: Nat,+s: Trace.State,+t: Trace.State,+count: Nat,+cap: Nat,+half: Nat,+even: Bool,+a: Nat,+b: Nat,+n: Nat,+d: Nat,
    p: Trace.Path<s,t,count>,fit: N.le(count,fuel),+radix: Add.Radix<half,cap>,+ten: N.le(10n,half),+pos: N.lt(0n,d),
    prior: CursorCell<cap,even,a,b,n,d,s>) -> CursorCell<cap,even,a,b,n,Nat.mul(Nat.pow(10n,count),d),t>:
  match fuel p:
    case _ Trace.ShortStop{same,zero}:
      %Equal.sym(Nat,count,0n,zero) : CursorCell<cap,even,a,b,n,Nat.mul(Nat.pow(10n,_),d),t>
      %Equal.sym(Nat,Nat.mul(1n,d),d,N.one_mul(d)) : CursorCell<cap,even,a,b,n,_,t>
      %same : CursorCell<cap,even,a,b,n,d,_>
      prior
    case 0n Trace.ShortMore{_,+rest,e,_,_}:
      Empty.absurd(CursorCell<cap,even,a,b,n,Nat.mul(Nat.pow(10n,count),d),t>,
        Trunc.false_true(Cell.le_left_at(1n+rest,count,0n,Equal.sym(Nat,count,1n+rest,e),fit)))
    case 1n+ +f Trace.ShortMore{+next,+rest,+e,edge,cont}:
      +smaller = N.le_of_succ_le_succ(rest,f,Cell.le_left_at(1n+rest,count,1n+f,Equal.sym(Nat,count,1n+rest,e),fit))
      +power = Nat.pow(10n,rest)
      +den = Nat.mul(10n,d)
      +from = Nat.mul(power,den)
      +mid = Nat.mul(Nat.mul(power,10n),d)
      +to = Nat.mul(Nat.pow(10n,1n+rest),d)
      +change = Equal.trans(Nat,from,mid,to,Equal.sym(Nat,mid,from,N.mul_assoc(power,10n,d)),
        Equal.cong(Nat,Nat,j => Nat.mul(j,d),Nat.mul(power,10n),Nat.mul(10n,power),N.mul_comm(power,10n)))
      %Equal.sym(Nat,count,1n+rest,e) : CursorCell<cap,even,a,b,n,Nat.mul(Nat.pow(10n,_),d),t>
      %change : CursorCell<cap,even,a,b,n,_,t>
      path(f,next,t,rest,cap,half,even,a,b,n,den,cont,smaller,radix,ten,Scale.scale_strict(0n,10n,d,pos,{==}),
        move(s,next,cap,half,even,a,b,n,d,edge,radix,ten,pos,prior))
