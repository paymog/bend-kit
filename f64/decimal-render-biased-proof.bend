import Base
import ./f64.bend as F
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-reader-align-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-render-balance-proof.bend as Balance
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-estimate-slope-proof.bend as Binary
import ../bits/field-proof.bend as Field
def positive(+n: U32,+frac: U32,+bias: U32,+b: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    bias_rank: {U32.to_nat(bias) == b : Nat},+fit: N.lt(Nat.add(b,U32.to_nat(n)),cap),
    room: N.le(U32.to_nat(frac),Nat.add(b,U32.to_nat(n)))) ->
    {Nat.add(U32.to_nat(U32.sub(U32.add(bias,n),frac)),U32.to_nat(frac)) == Nat.add(b,U32.to_nat(n)) : Nat}:
  +a = U32.add(bias,n)
  +m = U32.to_nat(n)
  +f = U32.to_nat(frac)
  +v = Nat.add(b,m)
  +rank : {U32.to_nat(a) == v : Nat} = Word.add_width(bias,n,b,m,cap,word,bias_rank,{==},fit)
  +subtract_fit : N.le(f,U32.to_nat(a)) = (%Equal.sym(Nat,U32.to_nat(a),v,rank) : N.le(f,_); room)
  Equal.trans(Nat,Nat.add(U32.to_nat(U32.sub(a,frac)),f),U32.to_nat(a),v,Offset.difference(a,frac,subtract_fit),rank)

def negative(+n: U32,+frac: U32,+bias: U32,+b: Nat,+lo: Nat,
    bias_rank: {U32.to_nat(bias) == b : Nat},lower_rank: {U32.to_nat(U32.sub(bias,n)) == lo : Nat},
    take_n: N.le(U32.to_nat(n),U32.to_nat(bias)),take_frac: N.le(U32.to_nat(frac),lo)) ->
    {Nat.add(U32.to_nat(U32.sub(U32.sub(bias,n),frac)),Nat.add(U32.to_nat(frac),U32.to_nat(n))) == b : Nat}:
  +a = U32.sub(bias,n)
  +r = U32.to_nat(U32.sub(a,frac))
  +f = U32.to_nat(frac)
  +e = U32.to_nat(n)
  +fit : N.le(f,U32.to_nat(a)) = (%Equal.sym(Nat,U32.to_nat(a),lo,lower_rank) : N.le(f,_); take_frac)
  +s = Nat.add(r,Nat.add(f,e))
  +t = Nat.add(Nat.add(r,f),e)
  +u = Nat.add(U32.to_nat(a),e)
  Equal.trans(Nat,s,t,b,Equal.sym(Nat,t,s,N.add_assoc(r,f,e)),
    Equal.trans(Nat,t,u,b,Equal.cong(Nat,Nat,x => Nat.add(x,e),Nat.add(r,f),U32.to_nat(a),Offset.difference(a,frac,fit)),
      Equal.trans(Nat,u,U32.to_nat(bias),b,Offset.difference(bias,n,take_n),bias_rank)))

def down(+n: U32,+frac: U32,+bias: U32,+b: Nat,+bias_rank: {U32.to_nat(bias) == b : Nat},
    +room: N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),b)) ->
    {Nat.add(U32.to_nat(U32.sub(U32.sub(bias,n),frac)),Nat.add(U32.to_nat(frac),U32.to_nat(n))) == b : Nat}:
  +e = U32.to_nat(n)
  +f = U32.to_nat(frac)
  +l = Nat.add(f,e)
  +v = U32.to_nat(bias)
  +fit : N.le(e,v) = (%Equal.sym(Nat,v,b,bias_rank) : N.le(e,_); N.le_trans(e,l,b,N.le_add_left(e,f),room))
  +rank : {U32.to_nat(U32.sub(bias,n)) == Nat.sub(b,e) : Nat} = Equal.trans(Nat,U32.to_nat(U32.sub(bias,n)),Nat.sub(v,e),Nat.sub(b,e),
    L.u32_sub_nat(bias,n,fit),Equal.cong(Nat,Nat,x => Nat.sub(x,e),v,b,bias_rank))
  +last : N.le(f,Nat.sub(b,e)) = Equal.trans(Bool,Nat.is_le(f,Nat.sub(b,e)),Nat.is_le(Nat.sub(l,e),Nat.sub(b,e)),True{},
    Equal.cong(Nat,Bool,t => Nat.is_le(t,Nat.sub(b,e)),f,Nat.sub(l,e),Equal.sym(Nat,Nat.sub(l,e),f,N.add_sub_cancel(f,e))),
    N.sub_le_sub_right(l,b,room,e))
  negative(n,frac,bias,b,Nat.sub(b,e),bias_rank,rank,fit,last)

def above(+eb: U32,+bias: U32,+a: Nat,+b: Nat,
    eq: {Nat.add(U32.to_nat(eb),b) == Nat.add(U32.to_nat(bias),a) : Nat},
    place: Offset.Offset<eb,bias,U32.is_ge(eb,bias)>) ->
    {Nat.add(Offset.plus(eb,bias),b) == Nat.add(a,Offset.minus(eb,bias)) : Nat}:
  Offset.Offset{offset,_,_} = place
  +e = U32.to_nat(eb)
  +z = U32.to_nat(bias)
  +p = Offset.plus(eb,bias)
  +n = Offset.minus(eb,bias)
  +signed = Equal.trans(Nat,Nat.add(a,z),Nat.add(z,a),Nat.add(b,e),N.add_comm(a,z),
    Equal.trans(Nat,Nat.add(z,a),Nat.add(e,b),Nat.add(b,e),Equal.sym(Nat,Nat.add(e,b),Nat.add(z,a),eq),N.add_comm(e,b)))
  +swap = Balance.balance_at(n,p,a,b,e,z,offset,signed)
  Equal.trans(Nat,Nat.add(p,b),Nat.add(b,p),Nat.add(a,n),N.add_comm(p,b),
    Equal.trans(Nat,Nat.add(b,p),Nat.add(n,a),Nat.add(a,n),Equal.sym(Nat,Nat.add(n,a),Nat.add(b,p),swap),N.add_comm(n,a)))

def prefix(neg: Bool,+n: U32) -> Nat:
  match neg:
    case True{}: 0n
    case False{}: U32.to_nat(n)

def suffix(neg: Bool,+n: U32,+frac: U32) -> Nat:
  match neg:
    case True{}: Nat.add(U32.to_nat(frac),U32.to_nat(n))
    case False{}: U32.to_nat(frac)

def done(neg: Bool,+n: U32,+frac: U32,+b: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    bias_rank: {U32.to_nat(1073741824) == b : Nat},fit: N.lt(Nat.add(b,U32.to_nat(n)),cap),
    room: N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),b)) ->
    {Nat.add(U32.to_nat(F.Rd.done.eb(neg,n,frac)),suffix(neg,n,frac)) == Nat.add(b,prefix(neg,n)) : Nat}:
  match neg:
    case True{}:
      +e = F.Rd.done.eb(True{},n,frac)
      Equal.trans(Nat,Nat.add(U32.to_nat(e),suffix(True{},n,frac)),b,Nat.add(b,0n),
        down(n,frac,1073741824,b,bias_rank,room),N.add_zero_sym(b))
    case False{}:
      +f = U32.to_nat(frac)
      +e = U32.to_nat(n)
      +l = Nat.add(f,e)
      +room1 = N.le_trans(f,l,b,N.le_add_right(f,e),room)
      positive(n,frac,1073741824,b,cap,word,bias_rank,fit,N.le_trans(f,b,Nat.add(b,e),room1,N.le_add_right(b,e)))

def small_room(+n: U32,+frac: U32,+b: Nat,+cap: Nat,low: N.lt(2099n,b),upper: N.lt(Nat.add(b,b),cap),
    max: N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),2099n)) ->
    N.lt(Nat.add(b,U32.to_nat(n)),cap) & N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),b):
  +m = U32.to_nat(n)
  +f = U32.to_nat(frac)
  +sum = Nat.add(f,m)
  +lo = N.le_of_lt(sum,b,N.lt_of_le_of_lt(sum,2099n,b,max,low))
  +m_fit = N.le_trans(m,sum,b,N.le_add_left(m,f),lo)
  (N.lt_of_le_of_lt(Nat.add(b,m),Nat.add(b,b),cap,N.add_le_add_left(m,b,b,m_fit),upper),lo)

def lt_at(+x: Nat,+y: Nat,+z: Nat,+w: Nat,left: {x == z : Nat},right: {y == w : Nat},h: N.lt(x,y)) -> N.lt(z,w):
  %left : N.lt(_,w)
  %right : N.lt(x,_)
  h

def double_at(+k: Nat) -> {Nat.add(L.pow2(k),L.pow2(k)) == L.pow2(1n+k) : Nat}:
  N.double_eq_add_sym(L.pow2(k))

def span(+b: Nat,+top: Nat,+cap: Nat,+w0: Nat,b_eq: {w0 == b : Nat},c_eq: {L.pow2(32n) == cap : Nat},
    twice: {Nat.add(w0,w0) == top : Nat},big: N.lt(top,L.pow2(32n))) -> N.lt(Nat.add(b,b),cap):
  lt_at(top,L.pow2(32n),Nat.add(b,b),cap,Equal.trans(Nat,top,Nat.add(w0,w0),Nat.add(b,b),Equal.sym(Nat,Nat.add(w0,w0),top,twice),
    Equal.cong(Nat,Nat,j => Nat.add(j,j),w0,b,b_eq)),c_eq,big)

def checked_with(+neg: Bool,+n:U32,+frac:U32,+b: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    pow: {L.pow2(30n) == b : Nat},
    room: N.lt(Nat.add(b,U32.to_nat(n)),cap) & N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),b)) ->
    {Nat.add(U32.to_nat(F.Rd.done.eb(neg,n,frac)),suffix(neg,n,frac)) == Nat.add(U32.to_nat(1073741824),prefix(neg,n)) : Nat}:
  (fit,lower) = room
  +r = U32.to_nat(1073741824)
  +rank = Equal.trans(Nat,r,L.pow2(30n),b,Binary.shifted(30n,1073741824,{==},{==}),pow)
  +p = prefix(neg,n)
  +e = F.Rd.done.eb(neg,n,frac)
  Equal.trans(Nat,Nat.add(U32.to_nat(e),suffix(neg,n,frac)),Nat.add(b,p),Nat.add(r,p),
    done(neg,n,frac,b,cap,word,rank,fit,lower),Equal.cong(Nat,Nat,x => Nat.add(x,p),b,r,Equal.sym(Nat,r,b,rank)))

def checked(+neg: Bool,+n: U32,+frac: U32,+b: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +pow: {L.pow2(30n) == b : Nat},max: N.le(Nat.add(U32.to_nat(frac),U32.to_nat(n)),2099n)) ->
    {Nat.add(U32.to_nat(F.Rd.done.eb(neg,n,frac)),suffix(neg,n,frac)) == Nat.add(U32.to_nat(1073741824),prefix(neg,n)) : Nat}:
  checked_with(neg,n,frac,b,cap,word,pow,small_room(n,frac,b,cap,
    lt_at(2099n,L.pow2(30n),2099n,b,{==},pow,N.lt_trans(2099n,L.pow2(12n),L.pow2(30n),{==},Field.pow2_lt(12n,30n,{==}))),
    span(b,L.pow2(31n),cap,L.pow2(30n),pow,word,double_at(30n),Field.pow2_lt(31n,32n,{==})),max))
