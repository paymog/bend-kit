import Base
import ./f64.bend as F
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-nearest-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-fast-div10-proof.bend as D
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-retained-proof.bend as Order
import ./decimal-cache-product-interval-proof.bend as Cell
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def AsLower(even: Bool,+edge: Nat,+candidate: Nat) -> Type:
  match even:
    case True{}: N.le(edge,candidate)
    case False{}: N.lt(edge,candidate)

def AsUpper(even: Bool,+candidate: Nat,+edge: Nat) -> Type:
  match even:
    case True{}: N.le(candidate,edge)
    case False{}: N.lt(candidate,edge)

def lower_at(even: Bool,+q: Nat,+den: Nat,+edge: Nat,+x: Nat,room: N.le(1n+q,x),h: N.lt(edge,Nat.mul(1n+q,den))) ->
    AsLower(even,edge,Nat.mul(x,den)):
  match even:
    case True{}: N.le_of_lt(edge,Nat.mul(x,den),N.lt_of_lt_of_le(edge,Nat.mul(1n+q,den),Nat.mul(x,den),h,N.mul_le_mul_right(1n+q,x,den,room)))
    case False{}: N.lt_of_lt_of_le(edge,Nat.mul(1n+q,den),Nat.mul(x,den),h,N.mul_le_mul_right(1n+q,x,den,room))

def lower(even: Bool,exact: Bool,+q: Nat,+den: Nat,+edge: Nat,+x: Nat,
    room: N.le(Nat.add(q,Bool.pick(Nat,Bool.and(exact,even),0n,1n)),x),h: N.lt(edge,Nat.mul(1n+q,den)),p: Cell.Endpoint(exact,Nat.mul(q,den),edge)) ->
    AsLower(even,edge,Nat.mul(x,den)):
  match even exact:
    case True{} True{}:
      +test = Cell.le_left_at(q,Nat.add(q,0n),x,N.add_zero_sym(q),room)
      Cell.le_left_at(edge,Nat.mul(q,den),Nat.mul(x,den),Equal.sym(Nat,Nat.mul(q,den),edge,p),N.mul_le_mul_right(q,x,den,test))
    case True{} False{}: lower_at(True{},q,den,edge,x,Cell.le_left_at(1n+q,Nat.add(q,1n),x,N.add_comm(1n,q),room),h)
    case False{} True{}: lower_at(False{},q,den,edge,x,Cell.le_left_at(1n+q,Nat.add(q,1n),x,N.add_comm(1n,q),room),h)
    case False{} False{}: lower_at(False{},q,den,edge,x,Cell.le_left_at(1n+q,Nat.add(q,1n),x,N.add_comm(1n,q),room),h)

def upper(even: Bool,exact: Bool,+q: Nat,+den: Nat,+edge: Nat,+x: Nat,
    room: N.le(x,q),strict: {Bool.and(exact,Bool.not(even)) == True{} : Bool} -> N.lt(x,q),
    pos: N.lt(0n,den),h: N.le(Nat.mul(q,den),edge),p: Cell.Endpoint(exact,Nat.mul(q,den),edge)) -> AsUpper(even,Nat.mul(x,den),edge):
  match even exact:
    case True{} _: N.le_trans(Nat.mul(x,den),Nat.mul(q,den),edge,N.mul_le_mul_right(x,q,den,room),h)
    case False{} False{}: N.lt_of_le_of_lt(Nat.mul(x,den),Nat.mul(q,den),edge,N.mul_le_mul_right(x,q,den,room),p)
    case False{} True{}: N.lt_of_lt_of_le(Nat.mul(x,den),Nat.mul(q,den),edge,Order.scale_strict(x,q,den,pos,strict({==})),h)
def lower_step(+l: Nat,+q: Nat,+r: Nat,+x: Nat,zero: Bool,
    eq: {D.push(10n,q,r) == l : Nat},empty: {zero == Nat.is_eq(r,0n) : Bool},fit: N.lt(r,10n),
    room: N.le(Nat.add(q,Bool.pick(Nat,zero,0n,1n)),x)) -> N.le(l,Nat.mul(x,10n)):
  match zero:
    case True{}:
      +r_eq = N.eq_of_is_eq(r,0n,Equal.sym(Bool,True{},Nat.is_eq(r,0n),empty))
      +p = Nat.mul(q,10n)
      +e = Equal.trans(Nat,l,Nat.add(p,r),p,Equal.sym(Nat,Nat.add(p,r),l,eq),
        Equal.trans(Nat,Nat.add(p,r),Nat.add(p,0n),p,Equal.cong(Nat,Nat,j => Nat.add(p,j),r,0n,r_eq),N.add_zero(p)))
      Cell.le_left_at(l,p,Nat.mul(x,10n),e,N.mul_le_mul_right(q,x,10n,Cell.le_left_at(q,Nat.add(q,0n),x,N.add_zero_sym(q),room)))
    case False{}:
      +u = Nat.mul(1n+q,10n)
      +step = D.lt_at(l,D.push(10n,q,r),u,Equal.sym(Nat,D.push(10n,q,r),l,eq),Rem.rem_lt(10n,q,r,1n+q,N.lt_succ_self(q),fit))
      N.le_of_lt(l,Nat.mul(x,10n),N.lt_of_lt_of_le(l,u,Nat.mul(x,10n),step,
        N.mul_le_mul_right(1n+q,x,10n,Cell.le_left_at(1n+q,Nat.add(q,1n),x,N.add_comm(1n,q),room))))

def upper_step(+h: Nat,+q: Nat,+r: Nat,+x: Nat,eq: {D.push(10n,q,r) == h : Nat},room: N.le(x,q)) -> N.le(Nat.mul(x,10n),h):
  +u = Nat.mul(q,10n)
  N.le_trans(Nat.mul(x,10n),u,h,N.mul_le_mul_right(x,q,10n,room),Cell.le_right_at(u,D.push(10n,q,r),h,eq,N.le_add_right(u,r)))

def force(+a: Nat,+b: Nat,test: Bool,flag: {Nat.is_le(a,b) == test : Bool},no: N.lt(b,a) -> Empty) -> N.le(a,b):
  match test:
    case True{}: flag
    case False{}: Empty.absurd(N.le(a,b),no(N.lt_of_not_le(a,b,flag)))

def upper_back(+q: Nat,+x: Nat,+r: Nat,+h: Nat,split: {D.push(10n,q,r) == h : Nat},+fit: N.lt(r,10n),room: N.le(Nat.mul(x,10n),h)) -> N.le(x,q):
  +v = Nat.mul(x,10n)
  force(x,q,Nat.is_le(x,q),{==},lt =>
    N.lt_irrefl(v)(N.lt_of_le_of_lt(v,h,v,room,
      D.lt_at(h,D.push(10n,q,r),v,Equal.sym(Nat,D.push(10n,q,r),h,split),Rem.rem_lt(10n,q,r,x,lt,fit)))))

def lower_back_zero(+l: Nat,+q: Nat,+x: Nat,split: {D.push(10n,q,0n) == l : Nat},room: N.le(l,Nat.mul(x,10n))) -> N.le(q,x):
  +u = Nat.mul(q,10n)
  +v = Nat.mul(x,10n)
  +rank = Equal.trans(Nat,u,Nat.add(u,0n),l,N.add_zero_sym(u),split)
  force(q,x,Nat.is_le(q,x),{==},lt => N.lt_irrefl(u)(N.lt_of_le_of_lt(u,v,u,Cell.le_left_at(u,l,v,rank,room),
    Order.scale_strict(x,q,10n,{==},lt))))

def lower_back_more(+l: Nat,+q: Nat,+r: Nat,+x: Nat,split: {D.push(10n,q,r) == l : Nat},pos: N.lt(0n,r),room: N.le(l,Nat.mul(x,10n))) -> N.le(1n+q,x):
  +u = Nat.mul(q,10n)
  +v = Nat.mul(x,10n)
  +b = D.push(10n,q,r)
  +step : N.lt(u,l) = (%split : N.lt(u,_); D.lt_at(u,Nat.add(u,0n),b,N.add_zero_sym(u),N.add_lt_add_left(0n,r,u,pos)))
  force(1n+q,x,Nat.is_le(1n+q,x),{==},lt =>
    N.lt_irrefl(v)(N.lt_of_le_of_lt(v,u,v,N.mul_le_mul_right(x,q,10n,N.le_of_lt_succ(x,q,lt)),
      N.lt_of_lt_of_le(u,l,v,step,room))))

def step_bounds(+l: Nat,+h: Nat,+x: Nat,+lo: Nat,+hi: Nat,+lr: Nat,+hr: Nat,zero: Bool,
    split_l: {D.push(10n,lo,lr) == l : Nat},split_h: {D.push(10n,hi,hr) == h : Nat},
    empty: {zero == Nat.is_eq(lr,0n) : Bool},fit: N.lt(lr,10n),
    bound: Clamp.Inside(Clamp.select(Bool.not(zero),lo),x,hi)) -> Clamp.Inside(l,Nat.mul(x,10n),h):
  match zero:
    case True{}:
      (low,high) = bound
      (lower_step(l,lo,lr,x,True{},split_l,empty,fit,Cell.le_left_at(Nat.add(lo,0n),lo,x,N.add_zero(lo),low)),
        upper_step(h,hi,hr,x,split_h,high))
    case False{}:
      (low,high) = bound
      (lower_step(l,lo,lr,x,False{},split_l,empty,fit,Cell.le_left_at(Nat.add(lo,1n),1n+lo,x,N.add_comm(lo,1n),low)),
        upper_step(h,hi,hr,x,split_h,high))

def FastQuot(parts: F.W2 & U32) -> F.W2:
  (q,r) = parts
  q

def Ceiling(parts: F.W2 & U32) -> F.W2:
  (q,r) = parts
  F.Fast.inc(Bool.not(U32.is_zero(r)),q)

def step_native(+cap: Nat,+lower: F.W2,+upper: F.W2,lo: F.W2 & U32,hi: F.W2 & U32,+x: Nat,
    l: D.Exact(cap,lower,lo),h: D.Exact(cap,upper,hi),+word: {L.pow2(32n) == cap : Nat},
    room: Clamp.HighRoom(cap,FastQuot(lo)),bounds: Clamp.Inside(W.rank(cap,Ceiling(lo)),x,W.rank(cap,FastQuot(hi)))) ->
    Clamp.Inside(W.rank(cap,lower),Nat.mul(x,10n),W.rank(cap,upper)):
  (+q,+r) = lo
  (+u,+v) = hi
  (l_split,l_fit) = l
  (h_split,h_fit) = h
  +zero = U32.is_zero(r)
  +up = Bool.not(zero)
  +c = F.Fast.inc(up,q)
  +rank = Clamp.rank_increment(cap,up,q,c,Clamp.increment(up,cap,q,Order.local_width(32n,cap,word),room))
  step_bounds(W.rank(cap,lower),W.rank(cap,upper),x,W.rank(cap,q),W.rank(cap,u),U32.to_nat(r),U32.to_nat(v),zero,
    l_split,h_split,L.u32_is_eq_nat(r,0),l_fit,(%rank : Clamp.Inside(_,x,W.rank(cap,u)); bounds))

def require_after(+x: Nat,+q: Nat,+d: Nat,+edge: Nat,below: N.le(Nat.mul(q,d),edge),inside: N.lt(edge,Nat.mul(x,d))) -> N.le(1n+q,x):
  +p = Nat.mul(x,d)
  +u = Nat.mul(q,d)
  force(1n+q,x,Nat.is_le(1n+q,x),{==},no =>
    N.lt_irrefl(p)(N.lt_of_le_of_lt(p,edge,p,N.le_trans(p,u,edge,N.mul_le_mul_right(x,q,d,N.le_of_lt_succ(x,q,no)),below),inside)))

def require_closed(+x: Nat,+q: Nat,+d: Nat,+edge: Nat,pos: N.lt(0n,d),below: N.le(Nat.mul(q,d),edge),inside: N.le(edge,Nat.mul(x,d))) -> N.le(q,x):
  +p = Nat.mul(x,d)
  +u = Nat.mul(q,d)
  force(q,x,Nat.is_le(q,x),{==},no =>
    N.lt_irrefl(p)(N.lt_of_lt_of_le(p,u,p,Order.scale_strict(x,q,d,pos,no),N.le_trans(u,edge,p,below,inside))))

def require_lower(even: Bool,exact: Bool,+x: Nat,+q: Nat,+d: Nat,+edge: Nat,pos: N.lt(0n,d),below: N.le(Nat.mul(q,d),edge),
    endpoint: Cell.Endpoint(exact,Nat.mul(q,d),edge),inside: AsLower(even,edge,Nat.mul(x,d))) ->
    N.le(Clamp.select(Bool.not(Bool.and(exact,even)),q),x):
  match even exact:
    case True{} True{}: require_closed(x,q,d,edge,pos,below,inside)
    case True{} False{}:
      +p = Nat.mul(x,d)
      +u = Nat.mul(q,d)
      force(1n+q,x,Nat.is_le(1n+q,x),{==},no =>
        N.lt_irrefl(p)(N.lt_of_le_of_lt(p,u,p,N.mul_le_mul_right(x,q,d,N.le_of_lt_succ(x,q,no)),N.lt_of_lt_of_le(u,edge,p,endpoint,inside))))
    case False{} True{}: require_after(x,q,d,edge,below,inside)
    case False{} False{}: require_after(x,q,d,edge,below,inside)

def upper_le(even: Bool,+a: Nat,+b: Nat,h: AsUpper(even,a,b)) -> N.le(a,b):
  match even:
    case True{}: h
    case False{}: N.le_of_lt(a,b,h)

def require_upper(+even: Bool,+x: Nat,+q: Nat,+d: Nat,+edge: Nat,above: N.lt(edge,Nat.mul(1n+q,d)),inside: AsUpper(even,Nat.mul(x,d),edge)) -> N.le(x,q):
  +p = Nat.mul(x,d)
  +u = Nat.mul(1n+q,d)
  force(x,q,Nat.is_le(x,q),{==},no =>
    N.lt_irrefl(p)(N.lt_of_le_of_lt(p,edge,p,upper_le(even,p,edge,inside),
      N.lt_of_lt_of_le(edge,u,p,above,N.mul_le_mul_right(1n+q,x,d,N.succ_le_of_lt(q,x,no))))))

def lower_back(zero: Bool,+l: Nat,+q: Nat,+r: Nat,+x: Nat,split: {D.push(10n,q,r) == l : Nat},
    z: {zero == Nat.is_eq(r,0n) : Bool},room: N.le(l,Nat.mul(x,10n))) -> N.le(Clamp.select(Bool.not(zero),q),x):
  match zero:
    case True{}:
      +e = N.eq_of_is_eq(r,0n,Equal.sym(Bool,True{},Nat.is_eq(r,0n),z))
      lower_back_zero(l,q,x,(%e : {D.push(10n,q,_) == l : Nat}; split),room)
    case False{}:
      +pos = Equal.sym(Bool,True{},Nat.is_lt(0n,r),Equal.trans(Bool,True{},Bool.not(Nat.is_eq(r,0n)),Nat.is_lt(0n,r),
        Equal.cong(Bool,Bool,Bool.not,False{},Nat.is_eq(r,0n),z),Whole.nonzero(r)))
      lower_back_more(l,q,r,x,split,pos,room)

def inverse_native(+cap: Nat,+lower: F.W2,+upper: F.W2,lo: F.W2 & U32,hi: F.W2 & U32,+x: Nat,
    l: D.Exact(cap,lower,lo),h: D.Exact(cap,upper,hi),word: {L.pow2(32n) == cap : Nat},
    room: Clamp.HighRoom(cap,FastQuot(lo)),bounds: Clamp.Inside(W.rank(cap,lower),Nat.mul(x,10n),W.rank(cap,upper))) ->
    Clamp.Inside(W.rank(cap,Ceiling(lo)),x,W.rank(cap,FastQuot(hi))):
  (+q,+r) = lo
  (+u,+v) = hi
  (l_split,_) = l
  (h_split,h_fit) = h
  (low,high) = bounds
  +zero = U32.is_zero(r)
  +up = Bool.not(zero)
  +c = F.Fast.inc(up,q)
  +rank = Clamp.rank_increment(cap,up,q,c,Clamp.increment(up,cap,q,Order.local_width(32n,cap,word),room))
  +lower_fit : N.le(W.rank(cap,c),x) = (%Equal.sym(Nat,W.rank(cap,c),Clamp.select(up,W.rank(cap,q)),rank) : N.le(_,x);
    lower_back(zero,W.rank(cap,lower),W.rank(cap,q),U32.to_nat(r),x,l_split,L.u32_is_eq_nat(r,0),low))
  (lower_fit,upper_back(W.rank(cap,u),x,U32.to_nat(v),W.rank(cap,upper),h_split,h_fit,high))
