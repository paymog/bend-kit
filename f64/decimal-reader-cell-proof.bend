import Base
import ./decimal-print-interval-proof.bend as End
import ./round-even-proof.bend as Even
import ./decimal-neighbors-proof.bend as Sides
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def weak(even: Bool,+a: Nat,+b: Nat,p: {End.below(even,a,b) == True{} : Bool}) -> N.le(a,b):
  match even:
    case True{}: p
    case False{}: N.le_of_lt(a,b,p)

def center(+q: Nat,+den: Nat) -> Nat:
  Nat.mul(q,Nat.add(den,den))

def midpoint(+q: Nat,+den: Nat) -> Nat:
  Nat.add(center(q,den),den)

def Cell(+even: Bool,+m: Nat,+x: Nat,+den: Nat) -> Data:
  +Sigma<{End.below(even,center(m,den),Nat.add(x,den)) == True{} : Bool},
    _ => {End.below(even,x,midpoint(m,den)) == True{} : Bool}>

def next_center(+q: Nat,+d: Nat) -> {center(1n+q,d) == Nat.add(midpoint(q,d),d) : Nat}:
  +c = center(q,d)
  +p = Nat.add(d,d)
  Equal.trans(Nat,center(1n+q,d),Nat.add(c,p),Nat.add(Nat.add(c,d),d),
    N.add_comm(p,c),Equal.sym(Nat,Nat.add(Nat.add(c,d),d),Nat.add(c,p),N.add_assoc(c,d,d)))

def below_center(+d: Nat,+q: Nat,pos: N.lt(0n,d)) -> N.lt(midpoint(q,d),center(1n+q,d)):
  +y = midpoint(q,d)
  %Equal.sym(Nat,center(1n+q,d),Nat.add(y,d),next_center(q,d)) : N.lt(y,_)
  N.lt_of_le_of_lt(y,Nat.add(y,0n),Nat.add(y,d),
    (%N.add_zero_sym(y) : N.le(y,_); N.le_refl(y)),N.add_lt_add_left(0n,d,y,pos))

def upper_excludes(bad: Bool,+q: Nat,+m: Nat,+x: Nat,+d: Nat,+pos: N.lt(0n,d),
    floor: N.le(center(q,d),x),upper: N.le(x,midpoint(m,d)),test: {Nat.is_lt(m,q) == bad : Bool}) -> N.le(q,m):
  match bad:
    case False{}: N.le_of_not_lt(m,q,test)
    case True{}:
      +fit = N.mul_le_mul_right(1n+m,q,Nat.add(d,d),N.succ_le_of_lt(m,q,test))
      +small = N.lt_of_le_of_lt(x,midpoint(m,d),center(1n+m,d),upper,below_center(d,m,pos))
      +smaller = N.lt_of_lt_of_le(x,center(1n+m,d),center(q,d),small,fit)
      Empty.absurd(N.le(q,m),N.lt_irrefl(x)(N.lt_of_lt_of_le(x,center(q,d),x,smaller,floor)))

def lower_excludes(bad: Bool,+q: Nat,+m: Nat,+x: Nat,+d: Nat,+pos: N.lt(0n,d),
    ceil: N.lt(x,center(1n+q,d)),lower: N.le(center(m,d),Nat.add(x,d)),test: {Nat.is_lt(1n+q,m) == bad : Bool}) -> N.le(m,1n+q):
  match bad:
    case False{}: N.le_of_not_lt(1n+q,m,test)
    case True{}:
      +v = Nat.add(x,d)
      +hi = midpoint(1n+q,d)
      +two = center(2n+q,d)
      +fit = N.mul_le_mul_right(2n+q,m,Nat.add(d,d),N.succ_le_of_lt(1n+q,m,test))
      +small = N.lt_trans(v,hi,two,N.add_lt_add_right(x,center(1n+q,d),d,ceil),below_center(d,1n+q,pos))
      +smaller = N.lt_of_lt_of_le(v,two,center(m,d),small,fit)
      Empty.absurd(N.le(m,1n+q),N.lt_irrefl(v)(N.lt_of_lt_of_le(v,center(m,d),v,smaller,lower)))

def between(+even: Bool,+q: Nat,+m: Nat,+x: Nat,+d: Nat,+pos: N.lt(0n,d),
    floor: N.le(center(q,d),x),ceil: N.lt(x,center(1n+q,d)),inside: Cell(even,m,x,d)) -> N.le(q,m) & N.le(m,1n+q):
  (lower,upper) = inside
  (upper_excludes(Nat.is_lt(m,q),q,m,x,d,pos,floor,weak(even,x,midpoint(m,d),upper),{==}),
    lower_excludes(Nat.is_lt(1n+q,m),q,m,x,d,pos,ceil,weak(even,center(m,d),Nat.add(x,d),lower),{==}))

def round_down(c: Cmp,even: Bool,+a: Nat,+b: Nat,test: {Nat.cmp(a,b) == c : Cmp},h: {End.below(even,a,b) == True{} : Bool}) ->
    {Even.nearest(c,False{},Bool.not(even),False{}) == False{} : Bool}:
  match c even:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}:
      Empty.absurd({True{} == False{} : Bool},B.false_ne_true()(
        (%test : {Cmp.is_lt(_) == True{} : Bool}; h)))
    case GT{} True{}:
      Empty.absurd({True{} == False{} : Bool},B.false_ne_true()(
        (%test : {Cmp.is_le(_) == True{} : Bool}; h)))
    case GT{} False{}:
      Empty.absurd({True{} == False{} : Bool},B.false_ne_true()(
        (%test : {Cmp.is_lt(_) == True{} : Bool}; h)))

def round_up(c: Cmp,even: Bool,+a: Nat,+b: Nat,test: {Nat.cmp(a,b) == c : Cmp},h: {End.above(even,a,b) == True{} : Bool}) ->
    {Even.nearest(c,False{},even,False{}) == True{} : Bool}:
  match c even:
    case GT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}:
      %test : {Cmp.is_gt(_) == True{} : Bool}
      h
    case LT{} True{}:
      %test : {Cmp.is_ge(_) == True{} : Bool}
      h
    case LT{} False{}:
      %test : {Cmp.is_gt(_) == True{} : Bool}
      h

def drop_le(bad: Bool,+a: Nat,+b: Nat,+d: Nat,test: {Nat.is_lt(b,a) == bad : Bool},
    h: N.le(Nat.add(a,d),Nat.add(b,d))) -> N.le(a,b):
  match bad:
    case False{}: N.le_of_not_lt(b,a,test)
    case True{}:
      Empty.absurd(N.le(a,b),B.false_ne_true()(Equal.trans(Bool,False{},Nat.is_lt(Nat.add(b,d),Nat.add(a,d)),True{},
        Equal.sym(Bool,Nat.is_lt(Nat.add(b,d),Nat.add(a,d)),False{},N.not_lt_of_le(Nat.add(a,d),Nat.add(b,d),h)),
        N.add_lt_add_right(b,a,d,test))))

def drop_add(even: Bool,+a: Nat,+b: Nat,+d: Nat,h: {End.below(even,Nat.add(a,d),Nat.add(b,d)) == True{} : Bool}) ->
    {End.below(even,a,b) == True{} : Bool}:
  match even:
    case True{}: drop_le(Nat.is_lt(b,a),a,b,d,{==},h)
    case False{}: N.lt_of_add_lt_add_right(a,b,d,h)

def odd(+q: Nat) -> Bool:
  Nat.is_eq(Nat.mod(q,2n),1n)

def flip_mod(r: Nat,fit: N.lt(r,2n)) ->
    {Nat.is_eq(Nat.mod(1n+r,2n),1n) == Bool.not(Nat.is_eq(r,1n)) : Bool}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n+k: Empty.absurd({Nat.is_eq(Nat.mod(3n+k,2n),1n) == Bool.not(Nat.is_eq(2n+k,1n)) : Bool},N.lt_zero(k,fit))

def odd_succ(+q: Nat) -> {odd(1n+q) == Bool.not(odd(q)) : Bool}:
  %L.mod_add_right(1n,q,2n) : {Nat.is_eq(_,1n) == Bool.not(odd(q)) : Bool}
  flip_mod(Nat.mod(q,2n),N.mod_lt(q,1n))

def even_succ(+q: Nat) -> {Bool.not(odd(1n+q)) == odd(q) : Bool}:
  %Equal.sym(Bool,odd(1n+q),Bool.not(odd(q)),odd_succ(q)) : {Bool.not(_) == odd(q) : Bool}
  B.not_not(odd(q))

def decision(+q: Nat,+x: Nat,+d: Nat) -> Bool:
  Even.nearest(Nat.cmp(x,midpoint(q,d)),False{},odd(q),False{})

def keep(+q: Nat,+x: Nat,+d: Nat,cell: Cell(Bool.not(odd(q)),q,x,d)) -> {decision(q,x,d) == False{} : Bool}:
  (lower,upper) = cell
  %B.not_not(odd(q)) : {Even.nearest(Nat.cmp(x,midpoint(q,d)),False{},_,False{}) == False{} : Bool}
  round_down(Nat.cmp(x,midpoint(q,d)),Bool.not(odd(q)),x,midpoint(q,d),{==},upper)

def bump(+q: Nat,+x: Nat,+d: Nat,cell: Cell(Bool.not(odd(1n+q)),1n+q,x,d)) -> {decision(q,x,d) == True{} : Bool}:
  (lower,upper) = cell
  +c = midpoint(q,d)
  +good : {End.below(odd(q),Nat.add(c,d),Nat.add(x,d)) == True{} : Bool} = (
    %even_succ(q) : {End.below(_,Nat.add(c,d),Nat.add(x,d)) == True{} : Bool}
    %next_center(q,d) : {End.below(Bool.not(odd(1n+q)),_,Nat.add(x,d)) == True{} : Bool}
    lower)
  round_up(Nat.cmp(x,c),odd(q),x,c,{==},
    (%Equal.sym(Bool,End.above(odd(q),x,c),End.below(odd(q),c,x),Sides.reversed(x,c,odd(q))) :
      {_ == True{} : Bool}; drop_add(odd(q),c,x,d,good)))

def choose_at(next: Bool,+q: Nat,+m: Nat,+x: Nat,+d: Nat,low: N.le(q,m),high: N.le(m,1n+q),test: {Nat.is_lt(q,m) == next : Bool},
    cell: Cell(Bool.not(odd(m)),m,x,d)) -> {Nat.add(q,L.scale(decision(q,x,d),1n)) == m : Nat}:
  match next:
    case False{}:
      +same = N.le_antisymm(q,m,low,N.le_of_not_lt(q,m,test))
      %same : {Nat.add(q,L.scale(decision(q,x,d),1n)) == _ : Nat}
      %Equal.sym(Bool,decision(q,x,d),False{},keep(q,x,d,(%Equal.sym(Nat,q,m,same) : Cell(Bool.not(odd(_)),_,x,d); cell))) :
        {Nat.add(q,L.scale(_,1n)) == q : Nat}
      N.add_zero(q)
    case True{}:
      +same = N.le_antisymm(1n+q,m,N.succ_le_of_lt(q,m,test),high)
      %same : {Nat.add(q,L.scale(decision(q,x,d),1n)) == _ : Nat}
      %Equal.sym(Bool,decision(q,x,d),True{},bump(q,x,d,(%Equal.sym(Nat,1n+q,m,same) : Cell(Bool.not(odd(_)),_,x,d); cell))) :
        {Nat.add(q,L.scale(_,1n)) == 1n+q : Nat}
      N.add_comm(q,1n)

def choose_bounded(+q: Nat,+m: Nat,+x: Nat,+d: Nat,neighbors: N.le(q,m) & N.le(m,1n+q),
    cell: Cell(Bool.not(odd(m)),m,x,d)) -> {Nat.add(q,L.scale(decision(q,x,d),1n)) == m : Nat}:
  (lo,hi) = neighbors
  choose_at(Nat.is_lt(q,m),q,m,x,d,lo,hi,{==},cell)

def choose(+q: Nat,+m: Nat,+x: Nat,+d: Nat,pos: N.lt(0n,d),floor: N.le(center(q,d),x),ceil: N.lt(x,center(1n+q,d)),
    +cell: Cell(Bool.not(odd(m)),m,x,d)) -> {Nat.add(q,L.scale(decision(q,x,d),1n)) == m : Nat}:
  choose_bounded(q,m,x,d,between(Bool.not(odd(m)),q,m,x,d,pos,floor,ceil,cell),cell)
