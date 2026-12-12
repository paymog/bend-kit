import Base
import ./f64.bend as F
import ./decimal-cache-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-div10-proof.bend as D
import ./decimal-quotient-word-proof.bend as W
import ./decimal-retained-proof.bend as Order
import ./decimal-wide-add-proof.bend as Sum
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type RationalFloor<-base: Nat,-den: Nat,-num: Nat,-out: Maybe<&2,F.Floor>> is Type:
  Fallback{choice: {out == None{} : Maybe<&2,F.Floor>}}
  Accepted{q: F.W4,exact: Bool,choice: {out == Some{F.Floor{q,exact}} : Maybe<&2,F.Floor>},
    lower: N.le(Nat.mul(W.rank(q,base),den),num),upper: N.lt(num,Nat.mul(1n+W.rank(q,base),den)),
    endpoint: Cell.Endpoint(exact,Nat.mul(W.rank(q,base),den),num)}

def endpoint_at(e: Bool,+a: Nat,+b: Nat,+n: Nat,rank: {a == b : Nat},h: Cell.Endpoint(e,b,n)) -> Cell.Endpoint(e,a,n):
  match e:
    case True{}: Equal.trans(Nat,a,b,n,rank,h)
    case False{}: D.lt_at(a,b,n,rank,h)

def lt_right_at(+a: Nat,+b: Nat,+c: Nat,e: {b == c : Nat},bound: N.lt(a,b)) -> N.lt(a,c):
  %e : N.lt(a,_)
  bound
def compose_endpoint(cached: Bool,lost: Bool,+a: Nat,+lo: Nat,+num: Nat,+k: Nat,+r: Nat,
    split: {Nat.add(a,r) == lo : Nat},flag: {lost == Nat.is_lt(0n,r) : Bool},pos: N.lt(0n,k),
    h: Cell.Endpoint(cached,Nat.mul(lo,k),num)) -> Cell.Endpoint(Bool.and(cached,Bool.not(lost)),Nat.mul(a,k),num):
  match cached lost:
    case False{} _:
      +lo_le = Cell.le_right_at(a,Nat.add(a,r),lo,split,N.le_add_right(a,r))
      N.lt_of_le_of_lt(Nat.mul(a,k),Nat.mul(lo,k),num,N.mul_le_mul_right(a,lo,k,lo_le),h)
    case True{} False{}:
      +z = N.le_of_not_lt(0n,r,Equal.sym(Bool,False{},Nat.is_lt(0n,r),flag))
      +r_eq = N.le_antisymm(0n,r,N.zero_le(r),z)
      +a_eq = Equal.trans(Nat,a,Nat.add(a,0n),lo,N.add_zero_sym(a),
        Equal.trans(Nat,Nat.add(a,0n),Nat.add(a,r),lo,Equal.cong(Nat,Nat,j => Nat.add(a,j),0n,r,r_eq),split))
      Equal.trans(Nat,Nat.mul(a,k),Nat.mul(lo,k),num,Equal.cong(Nat,Nat,j => Nat.mul(j,k),a,lo,a_eq),h)
    case True{} True{}:
      +r_pos = Equal.sym(Bool,True{},Nat.is_lt(0n,r),flag)
      +a_lt = lt_right_at(a,Nat.add(a,r),lo,split,
        D.lt_at(a,Nat.add(a,0n),Nat.add(a,r),N.add_zero_sym(a),N.add_lt_add_left(0n,r,a,r_pos)))
      lt_right_at(Nat.mul(a,k),Nat.mul(lo,k),num,h,Order.scale_strict(a,lo,k,pos,a_lt))

def accepted(+base: Nat,+s: Nat,+lo: Nat,+hi: Nat,+k: Nat,+num: Nat,+cached: Bool,+out: Maybe<&2,F.Floor>,+q: F.W4,
    +exact: Bool,+lost: Bool,+r: Nat,choice: {out == Some{F.Floor{q,exact}} : Maybe<&2,F.Floor>},
    lo_le: N.le(Nat.mul(W.rank(q,base),s),lo),hi_lt: N.lt(hi,Nat.mul(1n+W.rank(q,base),s)),
    split: {Nat.add(Nat.mul(W.rank(q,base),s),r) == lo : Nat},flag: {lost == Nat.is_lt(0n,r) : Bool},
    exact_flag: {exact == Bool.and(cached,Bool.not(lost)) : Bool},+pos: N.lt(0n,k),
    at_le: N.le(Nat.mul(lo,k),num),at_lt: N.lt(num,Nat.mul(hi,k)),end: Cell.Endpoint(cached,Nat.mul(lo,k),num)) ->
    RationalFloor<base,Nat.mul(s,k),num,out>:
  +x = W.rank(q,base)
  +a = Nat.mul(x,s)
  +b = Nat.mul(1n+x,s)
  +ap = Nat.mul(a,k)
  +bp = Nat.mul(b,k)
  +p = Nat.mul(x,Nat.mul(s,k))
  +n = Nat.mul(1n+x,Nat.mul(s,k))
  +ae = Equal.sym(Nat,ap,p,N.mul_assoc(x,s,k))
  +low = Cell.le_left_at(p,ap,num,ae,N.le_trans(ap,Nat.mul(lo,k),num,N.mul_le_mul_right(a,lo,k,lo_le),at_le))
  +high = lt_right_at(num,bp,n,N.mul_assoc(1n+x,s,k),
    N.lt_trans(num,Nat.mul(hi,k),bp,at_lt,Order.scale_strict(hi,b,k,pos,hi_lt)))
  endpoint = endpoint_at(Bool.and(cached,Bool.not(lost)),p,ap,num,ae,compose_endpoint(cached,lost,a,lo,num,k,r,split,flag,pos,end))
  Accepted{q,exact,choice,low,high,(%Equal.sym(Bool,exact,Bool.and(cached,Bool.not(lost)),exact_flag) : Cell.Endpoint(_,p,num); endpoint)}

def combine(+base: Nat,+s: Nat,+lo: Nat,+hi: Nat,+k: Nat,+num: Nat,+cached: Bool,+out: Maybe<&2,F.Floor>,
    floor: Floor.Certified<base,s,lo,hi,cached,out>,pos: N.lt(0n,k),low: N.le(Nat.mul(lo,k),num),high: N.lt(num,Nat.mul(hi,k)),
    end: Cell.Endpoint(cached,Nat.mul(lo,k),num)) -> RationalFloor<base,Nat.mul(s,k),num,out>:
  match floor:
    case Floor.Ambiguous{choice}: Fallback{choice}
    case Floor.Accepted{q,exact,choice,l,h,r,lost,split,flag,exact_flag}:
      accepted(base,s,lo,hi,k,num,cached,out,q,exact,lost,r,choice,l,h,split,flag,exact_flag,pos,low,high,end)

def scaled(+base: Nat,+shift: U32,+w: F.W4,+cached: Bool,+den: Nat,+num: Nat,
    +word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),k_pos: N.lt(0n,Nat.mul(Product.block(base),den)),
    room: N.lt(Nat.add(W.rank(w,base),2n),Sum.capacity(base)),
    cell: Cell.ProductCell<Product.block(base),W.rank(w,base),den,num,cached>) ->
    RationalFloor<base,Nat.mul(L.pow2(U32.to_nat(shift)),Nat.mul(Product.block(base),den)),num,F.Fast.floor(shift,F.Cached{w,cached})>:
  Cell.ProductCell{low,high,endpoint} = cell
  +lo = W.rank(w,base)
  +two : F.W4 = F.W4{0,0,0,2}
  +hi = W.rank(F.W4.add(w,two),base)
  +k = Nat.mul(Product.block(base),den)
  +s = L.pow2(U32.to_nat(shift))
  +rank = Equal.trans(Nat,hi,Nat.add(lo,2n),2n+lo,Sum.exact(base,w,two,word,room),N.add_comm(lo,2n))
  +high_eq = Equal.trans(Nat,Cell.high(Product.block(base),lo,den),Nat.mul(2n+lo,k),Nat.mul(hi,k),
    N.mul_assoc(2n+lo,Product.block(base),den),Equal.cong(Nat,Nat,j => Nat.mul(j,k),2n+lo,hi,Equal.sym(Nat,hi,2n+lo,rank)))
  +lower_eq = N.mul_assoc(lo,Product.block(base),den)
  combine(base,s,lo,hi,k,num,cached,F.Fast.floor(shift,F.Cached{w,cached}),Floor.certified(base,shift,w,cached,word,pos),k_pos,
    Cell.le_left_at(Nat.mul(lo,k),Cell.low(Product.block(base),lo,den),num,
      Equal.sym(Nat,Cell.low(Product.block(base),lo,den),Nat.mul(lo,k),lower_eq),low),
    lt_right_at(num,Cell.high(Product.block(base),lo,den),Nat.mul(hi,k),high_eq,high),
    endpoint_at(cached,Nat.mul(lo,k),Cell.low(Product.block(base),lo,den),num,
      Equal.sym(Nat,Cell.low(Product.block(base),lo,den),Nat.mul(lo,k),lower_eq),endpoint))

def native(+base: Nat,+shift: U32,+packed: F.Cached,+den: Nat,+num: Nat,word: {L.pow2(32n) == base : Nat},
    pos: N.lt(0n,base),k_pos: N.lt(0n,Nat.mul(Product.block(base),den)),payload: Product.CachedCell<base,num,den,packed>) ->
    RationalFloor<base,Nat.mul(L.pow2(U32.to_nat(shift)),Nat.mul(Product.block(base),den)),num,F.Fast.floor(shift,packed)>:
  Product.Certified{w,e,raw,room,cell} = payload
  %Equal.sym(F.Cached,packed,F.Cached{w,e},raw) : RationalFloor<base,Nat.mul(L.pow2(U32.to_nat(shift)),Nat.mul(Product.block(base),den)),num,F.Fast.floor(shift,_)>
  scaled(base,shift,w,e,den,num,word,pos,k_pos,room,cell)
