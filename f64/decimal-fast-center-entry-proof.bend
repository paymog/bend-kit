import Base
import ./f64.bend as F
import ./decimal-fast-half-proof.bend as Half
import ./decimal-fast-twice-proof.bend as Twice
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-fast-floor-proof.bend as Floor
import bend-mathlib@0.8.0.0/nat.bend as N

def rest(+half: Bool,+d: Nat,+r: Nat) -> Nat: Nat.add(Bool.pick(Nat,half,d,0n),r)

def twice(+d: Nat) -> {Nat.mul(2n,d) == Nat.add(d,d) : Nat}:
  Equal.cong(Nat,Nat,j => Nat.add(d,j),Nat.mul(1n,d),d,N.one_mul(d))

def half_room(half: Bool,+d: Nat,+r: Nat,fit: N.lt(r,d)) -> N.lt(rest(half,d,r),Nat.mul(2n,d)):
  match half:
    case True{}:
      Floor.lt_right_at(rest(True{},d,r),Nat.add(d,d),Nat.mul(2n,d),Equal.sym(Nat,Nat.mul(2n,d),Nat.add(d,d),twice(d)),N.add_lt_add_left(r,d,d,fit))
    case False{}:
      N.lt_of_lt_of_le(r,d,Nat.mul(2n,d),fit,Cell.le_right_at(d,Nat.add(d,d),Nat.mul(2n,d),Equal.sym(Nat,Nat.mul(2n,d),Nat.add(d,d),twice(d)),N.le_add_right(d,d)))

def live(half: Bool,+exact: Bool,+d: Nat,+r: Nat,pos: N.lt(0n,d),tail: {Bool.not(exact) == Nat.is_lt(0n,r) : Bool}) ->
    {Bool.or(half,Bool.not(exact)) == Nat.is_lt(0n,rest(half,d,r)) : Bool}:
  match half:
    case False{}: tail
    case True{}:
      Equal.sym(Bool,Nat.is_lt(0n,rest(True{},d,r)),True{},N.lt_of_lt_of_le(0n,d,rest(True{},d,r),pos,N.le_add_right(d,r)))

def bit_times(half: Bool,+d: Nat) -> {Nat.mul(Twice.bit_num(half),d) == Bool.pick(Nat,half,d,0n) : Nat}:
  match half:
    case False{}: {==}
    case True{}: N.one_mul(d)

def compose(+d: Nat,+n: Nat,+t: Nat,+q: Nat,+r: Nat,+half: Bool,
    outer: {D.push(d,t,r) == n : Nat},inner: {D.push(2n,q,Twice.bit_num(half)) == t : Nat}) ->
    {D.push(Nat.mul(2n,d),q,rest(half,d,r)) == n : Nat}:
  +a = Nat.mul(q,Nat.mul(2n,d))
  +b = Nat.mul(Nat.mul(q,2n),d)
  +c = Nat.mul(Twice.bit_num(half),d)
  +p = Bool.pick(Nat,half,d,0n)
  +m = Nat.add(a,Nat.add(p,r))
  +k = Nat.add(Nat.add(b,c),r)
  +join = Equal.trans(Nat,m,Nat.add(b,Nat.add(p,r)),k,
    Equal.cong(Nat,Nat,j => Nat.add(j,Nat.add(p,r)),a,b,Equal.sym(Nat,b,a,N.mul_assoc(q,2n,d))),
    Equal.trans(Nat,Nat.add(b,Nat.add(p,r)),Nat.add(b,Nat.add(c,r)),k,
      Equal.cong(Nat,Nat,j => Nat.add(b,Nat.add(j,r)),p,c,Equal.sym(Nat,c,p,bit_times(half,d))),
      Equal.sym(Nat,k,Nat.add(b,Nat.add(c,r)),N.add_assoc(b,c,r))))
  +s = D.push(2n,q,Twice.bit_num(half))
  Equal.trans(Nat,m,k,n,join,Equal.trans(Nat,k,D.push(d,s,r),n,
    Equal.cong(Nat,Nat,j => Nat.add(j,r),Nat.add(b,c),Nat.mul(s,d),Equal.sym(Nat,Nat.mul(s,d),Nat.add(b,c),N.add_mul(Nat.mul(q,2n),Twice.bit_num(half),d))),
    Equal.trans(Nat,D.push(d,s,r),D.push(d,t,r),n,Equal.cong(Nat,Nat,j => D.push(d,j,r),s,t,inner),outer)))

type Center<-d: Nat,-n: Nat,-q: Nat,-half: Bool,-exact: Bool,-odd: Bool> is Type:
  Center{r: Nat,rank: {D.push(Nat.mul(2n,d),q,r) == n : Nat},room: N.lt(r,Nat.mul(2n,d)),
    tail: {Bool.or(half,Bool.not(exact)) == Nat.is_lt(0n,r) : Bool},side: Sym.Side(Bool.and(half,Bool.or(Bool.not(exact),odd)),r,d)}

def ready_at(+d: Nat,+n: Nat,+t: Nat,+q: Nat,+half: Bool,+exact: Bool,+odd: Bool,pos: N.lt(0n,d),
    split: {D.push(2n,q,Twice.bit_num(half)) == t : Nat},+r: Nat,+outer: {D.push(d,t,r) == n : Nat},+room: N.lt(r,d),
    endpoint: Cell.Endpoint(exact,Nat.mul(t,d),n)) -> Center<d,n,q,half,exact,odd>:
  +tail = Half.exact_tail(exact,n,Nat.mul(t,d),r,outer,endpoint)
  Center{rest(half,d,r),compose(d,n,t,q,r,half,outer,split),half_room(half,d,r,room),live(half,exact,d,r,pos,tail),Half.first_round(half,exact,d,r,odd,room,tail)}

def ready_pair(+d: Nat,+n: Nat,+t: Nat,+q: Nat,+half: Bool,+exact: Bool,+odd: Bool,pos: N.lt(0n,d),
    split: {D.push(2n,q,Twice.bit_num(half)) == t : Nat},+r: Nat,
    division: {D.push(d,t,r) == n : Nat} & N.lt(r,d),endpoint: Cell.Endpoint(exact,Nat.mul(t,d),n)) -> Center<d,n,q,half,exact,odd>:
  (rank,room) = division
  ready_at(d,n,t,q,half,exact,odd,pos,split,r,rank,room,endpoint)

def ready(+d: Nat,+n: Nat,+t: Nat,+q: Nat,+half: Bool,+exact: Bool,+odd: Bool,pos: N.lt(0n,d),
    split: {D.push(2n,q,Twice.bit_num(half)) == t : Nat},lo: N.le(Nat.mul(t,d),n),hi: N.lt(n,Nat.mul(1n+t,d)),
    endpoint: Cell.Endpoint(exact,Nat.mul(t,d),n)) -> Center<d,n,q,half,exact,odd>:
  ready_pair(d,n,t,q,half,exact,odd,pos,split,Nat.sub(n,Nat.mul(t,d)),Half.residue(d,t,n,lo,hi),endpoint)
