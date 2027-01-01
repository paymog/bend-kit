import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-opposite-guard-proof.bend as Gate
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-row-diagonal-proof.bend as D
import ./myers-word-parity-proof.bend as Bit
import ../lemmas/perfect.bend as P
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def delta(+g: T.Geo) -> U32: U32.sub(T.geo.n(g),T.geo.m(g))
def opposite(+g: T.Geo,+k: U32) -> U32: U32.sub(delta(g),k)
def num(+g: T.Geo,+k: U32,+p: U32) -> U32: U32.add(U32.sub(k,delta(g)),p)

def same_low(+x: U32,+y: U32) -> {Bit.low(U32.sub(x,y)) == Bit.low(U32.add(x,y)) : Bool}:
  Equal.trans(Bool,Bit.low(U32.sub(x,y)),Bit.xor(Bit.low(x),Bit.low(y)),Bit.low(U32.add(x,y)),Bit.sub(x,y),
    Equal.sym(Bool,Bit.low(U32.add(x,y)),Bit.xor(Bit.low(x),Bit.low(y)),Bit.add(x,y)))

def cancel(x: Bool,y: Bool) -> {Bit.xor(Bit.xor(x,y),Bit.xor(y,x)) == False{} : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def even_num(+g: T.Geo,+k: U32,+p: U32,e: {Bit.low(p) == Bit.xor(Bit.low(delta(g)),Bit.low(k)) : Bool}) ->
  {Bit.low(num(g,k,p)) == False{} : Bool}:
  %Equal.sym(Bool,Bit.low(num(g,k,p)),Bit.xor(Bit.low(U32.sub(k,delta(g))),Bit.low(p)),Bit.add(U32.sub(k,delta(g)),p)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Bit.low(U32.sub(k,delta(g))),Bit.xor(Bit.low(k),Bit.low(delta(g))),Bit.sub(k,delta(g))) : {Bit.xor(_,Bit.low(p)) == False{} : Bool}
  %Equal.sym(Bool,Bit.low(p),Bit.xor(Bit.low(delta(g)),Bit.low(k)),e) : {Bit.xor(Bit.xor(Bit.low(k),Bit.low(delta(g))),_) == False{} : Bool}
  cancel(Bit.low(k),Bit.low(delta(g)))

def flip(+p: U32) -> {Bit.low(U32.sub(p,1)) == Bool.not(Bit.low(p)) : Bool}:
  Equal.trans(Bool,Bit.low(U32.sub(p,1)),Bit.xor(Bit.low(p),True{}),Bool.not(Bit.low(p)),Bit.sub(p,1),Bit.xor_one(Bit.low(p)))

def even_from_not(a: Bool,h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},P.ft(h))

def parity(+g: T.Geo,rev: Bool,+r: U32,+k: U32,e: {Bit.low(k) == Bit.low(r) : Bool},on: {C.on(rev,g,r,k) == True{} : Bool}) ->
  {Bit.low(Slot.radius(rev,r)) == Bit.xor(Bit.low(delta(g)),Bit.low(k)) : Bool}:
  match rev:
    case False{}:
      +odd = Gate.parity(g)
      +nz = U32.is_ne(r,0)
      +room = U32.is_le(U32.sub(U32.add(U32.sub(k,delta(g)),r),1),U32.sub(U32.add(r,r),2))
      +h = Slot.left(odd,nz,Slot.left(Bool.and(odd,nz),room,on))
      +b = Equal.trans(Bool,Bit.low(delta(g)),odd,True{},Equal.sym(Bool,odd,Bit.low(delta(g)),Bit.is_odd(delta(g))),h)
      %Equal.sym(Bool,Bit.low(delta(g)),True{},b) : {Bit.low(U32.sub(r,1)) == Bit.xor(_,Bit.low(k)) : Bool}
      %Equal.sym(Bool,Bit.low(k),Bit.low(r),e) : {Bit.low(U32.sub(r,1)) == Bool.not(_) : Bool}
      flip(r)
    case True{}:
      +odd = Gate.parity(g)
      +h = Slot.left(Bool.not(odd),Slot.within(g,k,r),on)
      +b = even_from_not(odd,h)
      +low = Equal.trans(Bool,Bit.low(delta(g)),odd,False{},Equal.sym(Bool,odd,Bit.low(delta(g)),Bit.is_odd(delta(g))),b)
      %Equal.sym(Bool,Bit.low(delta(g)),False{},low) : {Bit.low(r) == Bit.xor(_,Bit.low(k)) : Bool}
      Equal.sym(Bool,Bit.low(k),Bit.low(r),e)

def recover(+p: U32,+q: U32) -> {U32.sub(p,U32.sub(p,q)) == q : U32}:
  +x = U32.sub(p,q)
  K.restore(q,p,x,Equal.trans(U32,U32.add(q,x),U32.add(x,q),p,U32.add_comm(q,x),W.u32_sub_add(p,q)))

type Opposite<-p: U32,-k: U32> is Data:
  Counts{d: Nat,i: Nat,radius: {U32.to_nat(p) == Nat.add(d,i) : Nat},diagonal: {k == U32.sub(U32.from_nat(d),U32.from_nat(i)) : U32}}

def decode(+p: U32,+q: U32,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(U32.to_nat(p),U32.to_nat(p)),cap),
  +range: {U32.is_le(U32.sub(p,q),U32.add(p,p)) == True{} : Bool},even: {Bit.low(U32.sub(p,q)) == False{} : Bool}) -> Opposite<p,q>:
  +r = U32.to_nat(p)
  +u = U32.sub(p,q)
  +i = Bit.width_half(u)
  +twice = Nat.add(r,r)
  +ue = Equal.trans(Nat,U32.to_nat(u),Nat.double(i),Nat.add(i,i),Bit.even(u,even),P.double_eq_add(i))
  +top = L.u32_add_nat(p,p,(%pow : N.lt(twice,_); fit))
  +bound : N.le(U32.to_nat(u),twice) = (%top : N.le(U32.to_nat(u),_); %L.u32_is_le_nat(u,U32.add(p,p)) : {_ == True{} : Bool}; range)
  +ci : N.le(i,r) = P.le_dd(i,r,(%Equal.sym(Nat,Nat.double(i),Nat.add(i,i),P.double_eq_add(i)) : N.le(_,Nat.double(r));
    %Equal.sym(Nat,Nat.double(r),twice,P.double_eq_add(r)) : N.le(Nat.add(i,i),_);
    %ue : N.le(_,twice); bound))
  +d = Nat.sub(r,i)
  +e = Equal.sym(Nat,Nat.add(d,i),r,N.sub_add_cancel(r,i,ci))
  +short = N.lt_of_le_of_lt(r,twice,cap,N.le_add_right(r,r),fit)
  +eqr = D.radius(p,d,i,cap,e,pow,(%e : N.lt(_,cap); short))
  +dw = U32.from_nat(d)
  +iw = U32.from_nat(i)
  +z = U32.sub(dw,iw)
  +b = N.lt_of_le_of_lt(Nat.add(i,i),twice,cap,N.add_le_add(i,i,r,r,ci,ci),fit)
  +ie = D.width(i,cap,pow,N.lt_of_le_of_lt(i,r,cap,ci,short))
  +ve : {U32.to_nat(U32.sub(p,z)) == Nat.add(i,i) : Nat} = (
    %Equal.sym(U32,p,U32.add(dw,iw),eqr) : {U32.to_nat(U32.sub(_,z)) == Nat.add(i,i) : Nat};
    %Equal.sym(U32,U32.sub(U32.add(dw,iw),z),U32.add(iw,iw),K.shift(dw,iw,iw)) : {U32.to_nat(_) == Nat.add(i,i) : Nat};
    %ie : {U32.to_nat(U32.add(iw,iw)) == Nat.add(_,_ ) : Nat};
    L.u32_add_nat(iw,iw,(%Equal.sym(Nat,U32.to_nat(iw),i,ie) : N.lt(Nat.add(_,_),L.pow2(32n)); %pow : N.lt(Nat.add(i,i),_); b)))
  +same = L.u32_to_nat_inj(u,U32.sub(p,z),Equal.trans(Nat,U32.to_nat(u),Nat.add(i,i),U32.to_nat(U32.sub(p,z)),ue,Equal.sym(Nat,U32.to_nat(U32.sub(p,z)),Nat.add(i,i),ve)))
  +diag : {q == z : U32} = (%recover(p,q) : {_ == z : U32}; %Equal.sym(U32,u,U32.sub(p,z),same) : {U32.sub(p,_) == z : U32}; recover(p,z))
  Counts{d,i,e,diag}

def unpack_range(+g: T.Geo,+rev: Bool,+r: U32,+k: U32,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+on: {C.on(rev,g,r,k) == True{} : Bool},
  +low: {Bit.low(k) == Bit.low(r) : Bool},+fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap),
  enabled: Slot.Range<Slot.radius(rev,r),r,g,k>) -> Opposite<Slot.radius(rev,r),opposite(g,k)>:
  Slot.Range{+le,gate} = enabled
  +p = Slot.radius(rev,r)
  +q = opposite(g,k)
  +eqn = Gate.numerator(k,delta(g),p)
  decode(p,q,cap,pow,N.lt_of_le_of_lt(Nat.add(U32.to_nat(p),U32.to_nat(p)),Nat.add(U32.to_nat(r),U32.to_nat(r)),cap,
    N.add_le_add(U32.to_nat(p),U32.to_nat(p),U32.to_nat(r),U32.to_nat(r),le,le),fit),
    (%eqn : {U32.is_le(_,U32.add(p,p)) == True{} : Bool}; gate),
    (%eqn : {Bit.low(_) == False{} : Bool}; even_num(g,k,p,parity(g,rev,r,k,low,on))))

def unpack(+g: T.Geo,+rev: Bool,+r: U32,+k: U32,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+on: {C.on(rev,g,r,k) == True{} : Bool},
  low: {Bit.low(k) == Bit.low(r) : Bool},fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap)) -> Opposite<Slot.radius(rev,r),opposite(g,k)>:
  unpack_range(g,rev,r,k,cap,pow,on,low,fit,Slot.active(rev,g,r,k,on))
