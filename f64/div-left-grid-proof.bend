import Base
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-print-interval-proof.bend as End
import ./decimal-estimate-room-proof.bend as Powers
import ./decimal-retained-proof.bend as Strict
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def order(even: Bool,+a: Nat,+b: Nat,+f: Nat,pos: N.lt(0n,f),bound: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,Nat.mul(a,f),Nat.mul(b,f)) == True{} : Bool}:
  match even:
    case True{}: N.mul_le_mul_right(a,b,f,bound)
    case False{}: Strict.scale_strict(a,b,f,pos,bound)

def center(+m: Nat,+d: Nat,+f: Nat) -> {Cell.center(m,Nat.mul(d,f)) == Nat.mul(Cell.center(m,d),f) : Nat}:
  +p = Nat.mul(d,f)
  +s = Nat.add(d,d)
  +prod = Nat.mul(s,f)
  %N.add_mul(d,d,f) : {Nat.mul(m,_) == Nat.mul(Cell.center(m,d),f) : Nat}
  Equal.sym(Nat,Nat.mul(Cell.center(m,d),f),Nat.mul(m,prod),N.mul_assoc(m,s,f))

def upper(+m: Nat,+d: Nat,+f: Nat) -> {Cell.midpoint(m,Nat.mul(d,f)) == Nat.mul(Cell.midpoint(m,d),f) : Nat}:
  +first = Cell.center(m,d)
  +last = Nat.mul(first,f)
  %Equal.sym(Nat,Cell.center(m,Nat.mul(d,f)),last,center(m,d,f)) : {Nat.add(_,Nat.mul(d,f)) == Nat.mul(Cell.midpoint(m,d),f) : Nat}
  Equal.sym(Nat,Nat.mul(Cell.midpoint(m,d),f),Nat.add(last,Nat.mul(d,f)),N.add_mul(first,d,f))

def scaled(+even: Bool,+m: Nat,+x: Nat,+span: Nat,+factor: Nat,+pos: N.lt(0n,factor),cell: Cell.Cell(even,m,x,span)) ->
    Cell.Cell(even,m,Nat.mul(x,factor),Nat.mul(span,factor)):
  (lo,hi) = cell
  +d = Nat.mul(span,factor)
  +u = Nat.mul(x,factor)
  ((%Equal.sym(Nat,Cell.center(m,d),Nat.mul(Cell.center(m,span),factor),center(m,span,factor)) : {End.below(even,_,Nat.add(u,d)) == True{} : Bool};
    %N.add_mul(x,span,factor) : {End.below(even,Nat.mul(Cell.center(m,span),factor),_) == True{} : Bool};
    order(even,Cell.center(m,span),Nat.add(x,span),factor,pos,lo)),
   (%Equal.sym(Nat,Cell.midpoint(m,d),Nat.mul(Cell.midpoint(m,span),factor),upper(m,span,factor)) : {End.below(even,u,_) == True{} : Bool};
    order(even,x,Cell.midpoint(m,span),factor,pos,hi)))

def centered(+q: Nat,+r: Nat,+h: Nat,+lo: Nat,+d: Nat) ->
    {Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(Nat.mul(lo,d),r)) == Nat.add(Nat.mul(Nat.add(Nat.mul(q,Nat.double(h)),lo),d),r) : Nat}:
  +span = Nat.double(h)
  +x = Nat.mul(q,span)
  %N.double_mul_sym(h,d) : {Nat.add(Nat.mul(q,_),Nat.add(Nat.mul(lo,d),r)) == Nat.add(Nat.mul(Nat.add(x,lo),d),r) : Nat}
  %N.mul_assoc(q,span,d) : {Nat.add(_,Nat.add(Nat.mul(lo,d),r)) == Nat.add(Nat.mul(Nat.add(x,lo),d),r) : Nat}
  %N.add_assoc(Nat.mul(x,d),Nat.mul(lo,d),r) : {_ == Nat.add(Nat.mul(Nat.add(x,lo),d),r) : Nat}
  %N.add_mul(x,lo,d) : {Nat.add(_,r) == Nat.add(Nat.mul(Nat.add(x,lo),d),r) : Nat}
  {==}

def factor(+k: Nat,+g: Nat,+h: Nat,exp: {Nat.add(g,k) == 63n : Nat},half: {L.pow2(63n) == h : Nat}) ->
    {Nat.mul(L.pow2(g),L.pow2(k)) == h : Nat}:
  Equal.trans(Nat,Nat.mul(L.pow2(g),L.pow2(k)),L.pow2(63n),h,Powers.split_power(g,k,63n,exp),half)

def twice_factor(+g: Nat,+f: Nat,+h: Nat,power: {Nat.mul(g,f) == h : Nat}) -> {Nat.mul(Nat.double(g),f) == Nat.double(h) : Nat}:
  Equal.trans(Nat,Nat.mul(Nat.double(g),f),Nat.double(Nat.mul(g,f)),Nat.double(h),N.double_mul_sym(g,f),
    Equal.cong(Nat,Nat,Nat.double,Nat.mul(g,f),h,power))
