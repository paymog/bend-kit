import Base
import ./f64.bend as F
import ./decimal-fast-window-proof.bend as Window
import ./decimal-fast-grid-proof.bend as Grid
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-sub-proof.bend as Sub
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-nearest-proof.bend as W
import ./decimal-retained-proof.bend as Scale
import ./decimal-printer-band-proof.bend as Index
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Edge<-q: Nat,-d: Nat,-n: Nat,-exact: Bool> is Type:
  Edge{lower: N.le(Nat.mul(q,d),n),upper: N.lt(n,Nat.mul(1n+q,d)),endpoint: Cell.Endpoint(exact,Nat.mul(q,d),n)}

def upper_at(even: Bool,exact: Bool,+d: Nat,+edge: Nat,+q: Nat,+r: Nat,+x: Nat,
    dec: {Nat.add(r,Bool.pick(Nat,Bool.and(exact,Bool.not(even)),1n,0n)) == q : Nat},pos: N.lt(0n,d),
    proof: Edge<q,d,edge,exact>,fit: N.le(x,r)) -> Window.AsUpper(even,Nat.mul(x,d),edge):
  match even exact:
    case True{} False{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      N.le_trans(Nat.mul(x,d),Nat.mul(q,d),edge,N.mul_le_mul_right(x,q,d,Cell.le_right_at(x,r,q,q_eq,fit)),l)
    case True{} True{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      N.le_trans(Nat.mul(x,d),Nat.mul(q,d),edge,N.mul_le_mul_right(x,q,d,Cell.le_right_at(x,r,q,q_eq,fit)),l)
    case False{} False{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      N.lt_of_le_of_lt(Nat.mul(x,d),Nat.mul(q,d),edge,N.mul_le_mul_right(x,q,d,Cell.le_right_at(x,r,q,q_eq,fit)),end)
    case False{} True{}:
      Edge{l,h,end} = proof
      +lt = N.lt_succ_of_le(x,r,fit)
      +rank = Equal.trans(Nat,1n+r,Nat.add(r,1n),q,N.add_comm(1n,r),dec)
      N.lt_of_lt_of_le(Nat.mul(x,d),Nat.mul(q,d),edge,Scale.scale_strict(x,q,d,pos,Floor.lt_right_at(x,1n+r,q,rank,lt)),l)

def upper_from(even: Bool,exact: Bool,+d: Nat,+edge: Nat,+q: Nat,+r: Nat,+x: Nat,
    dec: {Nat.add(r,Bool.pick(Nat,Bool.and(exact,Bool.not(even)),1n,0n)) == q : Nat},
    proof: Edge<q,d,edge,exact>,inside: Window.AsUpper(even,Nat.mul(x,d),edge)) -> N.le(x,r):
  match even exact:
    case True{} False{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      Cell.le_right_at(x,q,r,Equal.sym(Nat,r,q,q_eq),Window.require_upper(True{},x,q,d,edge,h,inside))
    case True{} True{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      Cell.le_right_at(x,q,r,Equal.sym(Nat,r,q,q_eq),Window.require_upper(True{},x,q,d,edge,h,inside))
    case False{} False{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,r,Nat.add(r,0n),q,N.add_zero_sym(r),dec)
      Cell.le_right_at(x,q,r,Equal.sym(Nat,r,q,q_eq),Window.require_upper(False{},x,q,d,edge,h,inside))
    case False{} True{}:
      Edge{l,h,end} = proof
      +q_eq = Equal.trans(Nat,1n+r,Nat.add(r,1n),q,N.add_comm(1n,r),dec)
      N.le_of_lt_succ(x,r,Floor.lt_right_at(x,q,1n+r,Equal.sym(Nat,1n+r,q,q_eq),
        N.lt_of_mul_lt_mul_right(x,q,d,Floor.lt_right_at(Nat.mul(x,d),edge,Nat.mul(q,d),Equal.sym(Nat,Nat.mul(q,d),edge,end),inside))))

def lower_fit(even: Bool,exact: Bool,+lo: Nat,+x: Nat,le: N.le(Clamp.select(Bool.not(Bool.and(exact,even)),lo),x)) ->
    N.le(Nat.add(lo,Bool.pick(Nat,Bool.and(exact,even),0n,1n)),x):
  match even exact:
    case True{} True{}: Cell.le_left_at(Nat.add(lo,0n),lo,x,N.add_zero(lo),le)
    case True{} False{}: Cell.le_left_at(Nat.add(lo,1n),1n+lo,x,N.add_comm(lo,1n),le)
    case False{} True{}: Cell.le_left_at(Nat.add(lo,1n),1n+lo,x,N.add_comm(lo,1n),le)
    case False{} False{}: Cell.le_left_at(Nat.add(lo,1n),1n+lo,x,N.add_comm(lo,1n),le)

def unequal(same: Bool,+a: Nat,+b: Nat,h: {Nat.is_eq(a,b) == same : Bool},lt: N.lt(a,b)) -> {False{} == same : Bool}:
  match same:
    case False{}: {==}
    case True{}:
      Empty.absurd({False{} == True{} : Bool},N.lt_irrefl(a)(Floor.lt_right_at(a,b,a,Equal.sym(Nat,a,b,N.eq_of_is_eq(a,b,h)),lt)))

def flag(exact: Bool,+a: Nat,+b: Nat,e: Cell.Endpoint(exact,a,b)) -> {exact == Nat.is_eq(a,b) : Bool}:
  match exact:
    case True{}:
      %e : {True{} == Nat.is_eq(a,_) : Bool}
      Equal.sym(Bool,Nat.is_eq(a,a),True{},N.is_eq_refl(a))
    case False{}: unequal(Nat.is_eq(a,b),a,b,{==},e)

def strict_case(under: Bool,+a: Nat,+b: Nat,h: {Nat.is_lt(a,b) == under : Bool},lo: N.le(a,b),e: {False{} == Nat.is_eq(a,b) : Bool}) -> N.lt(a,b):
  match under:
    case True{}: h
    case False{}:
      +eq = N.le_antisymm(a,b,lo,N.le_of_not_lt(a,b,h))
      +test = Equal.trans(Bool,False{},Nat.is_eq(a,b),Nat.is_eq(a,a),e,
        Equal.cong(Nat,Bool,j => Nat.is_eq(a,j),b,a,Equal.sym(Nat,a,b,eq)))
      Empty.absurd(N.lt(a,b),Trunc.false_true(Equal.trans(Bool,False{},Nat.is_eq(a,a),True{},test,N.is_eq_refl(a))))

def endpoint(exact: Bool,+a: Nat,+b: Nat,lo: N.le(a,b),e: {exact == Nat.is_eq(a,b) : Bool}) -> Cell.Endpoint(exact,a,b):
  match exact:
    case True{}: N.eq_of_is_eq(a,b,Equal.sym(Bool,True{},Nat.is_eq(a,b),e))
    case False{}: strict_case(Nat.is_lt(a,b),a,b,{==},lo,e)

def grid(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+l: Nat,+h: Nat,+lo: Nat,+hi: Nat,+lex: Bool,+hex: Bool,+pos: N.lt(0n,d),
    +l_le: N.le(Nat.mul(l,d),a),+l_lt: N.lt(a,Nat.mul(1n+l,d)),+l_eq: {lex == Nat.is_eq(Nat.mul(l,d),a) : Bool},
    +h_le: N.le(Nat.mul(h,d),b),+h_lt: N.lt(b,Nat.mul(1n+h,d)),+h_eq: {hex == Nat.is_eq(Nat.mul(h,d),b) : Bool},
    +dec: {Nat.add(hi,Bool.pick(Nat,Bool.and(hex,Bool.not(even)),1n,0n)) == h : Nat},
    +inc: {lo == Clamp.select(Bool.not(Bool.and(lex,even)),l) : Nat}) -> Grid.ExactWindow<even,a,b,d,lo,hi>:
  Grid.ExactWindow{
    +x => le => Window.lower(even,lex,l,d,a,x,lower_fit(even,lex,l,x,Cell.le_left_at(Clamp.select(Bool.not(Bool.and(lex,even)),l),lo,x,
      Equal.sym(Nat,lo,Clamp.select(Bool.not(Bool.and(lex,even)),l),inc),le)),l_lt,endpoint(lex,Nat.mul(l,d),a,l_le,l_eq)),
    +x => le => upper_at(even,hex,d,b,h,hi,x,dec,pos,Edge{h_le,h_lt,endpoint(hex,Nat.mul(h,d),b,h_le,h_eq)},le),
    +x => inside => Cell.le_left_at(lo,Clamp.select(Bool.not(Bool.and(lex,even)),l),x,inc,
      Window.require_lower(even,lex,x,l,d,a,pos,l_le,endpoint(lex,Nat.mul(l,d),a,l_le,l_eq),inside)),
    +x => inside => upper_from(even,hex,d,b,h,hi,x,dec,Edge{h_le,h_lt,endpoint(hex,Nat.mul(h,d),b,h_le,h_eq)},inside)}

def dec_rank(yes: Bool,+cap: Nat,+w: F.W2,+word: {L.pow2(32n) == cap : Nat},pos: N.le(1n,W.rank(cap,w))) ->
    {Nat.add(W.rank(cap,F.Fast.dec(yes,w)),Bool.pick(Nat,yes,1n,0n)) == W.rank(cap,w) : Nat}:
  match yes:
    case False{}: N.add_zero(W.rank(cap,w))
    case True{}: Sub.native(cap,w,1,word,pos,N.le_of_lt(1n,cap,Index.word_fit(1n,cap,word,{==})))

def native(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+cap: Nat,+l: F.W2,+h: F.W2,+lex: Bool,+hex: Bool,+word: {L.pow2(32n) == cap : Nat},
    pos: N.lt(0n,d),l_room: Clamp.HighRoom(cap,l),h_pos: N.le(1n,W.rank(cap,h)),
    l_floor: Edge<W.rank(cap,l),d,a,lex>,h_floor: Edge<W.rank(cap,h),d,b,hex>) ->
    Grid.ExactWindow<even,a,b,d,W.rank(cap,F.Fast.inc(Bool.not(Bool.and(lex,even)),l)),W.rank(cap,F.Fast.dec(Bool.and(hex,Bool.not(even)),h))>:
  Edge{l_le,l_lt,l_end} = l_floor
  Edge{h_le,h_lt,h_end} = h_floor
  +up = Bool.not(Bool.and(lex,even))
  +down = Bool.and(hex,Bool.not(even))
  +l0 = W.rank(cap,l)
  +h0 = W.rank(cap,h)
  +ll = F.Fast.inc(up,l)
  +hh = F.Fast.dec(down,h)
  grid(even,a,b,d,l0,h0,W.rank(cap,ll),W.rank(cap,hh),lex,hex,pos,
    l_le,l_lt,flag(lex,Nat.mul(l0,d),a,l_end),h_le,h_lt,flag(hex,Nat.mul(h0,d),b,h_end),
    dec_rank(down,cap,h,word,h_pos),Clamp.rank_increment(cap,up,l,ll,Clamp.increment(up,cap,l,Scale.local_width(32n,cap,word),l_room)))
