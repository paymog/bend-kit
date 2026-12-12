import Base
import ./decimal-reader-cell-proof.bend as Grid
import ./decimal-print-interval-proof.bend as End
import ./decimal-neighbors-proof.bend as Sides
import ./round-even-proof.bend as Even
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Side<-odd: Bool,-x: Nat,-m: Nat,-up: Bool> is Data:
  Down{choice: {False{} == up : Bool},below: {End.below(Bool.not(odd),x,m) == True{} : Bool}}
  Up{choice: {True{} == up : Bool},above: {End.above(odd,x,m) == True{} : Bool}}

def below_cmp(odd: Bool,c: Cmp,+x: Nat,+m: Nat,rank: {Nat.cmp(x,m) == c : Cmp},strict: {Cmp.is_lt(c) == True{} : Bool}) ->
    {End.below(Bool.not(odd),x,m) == True{} : Bool}:
  match odd:
    case True{}:
      Equal.trans(Bool,Cmp.is_lt(Nat.cmp(x,m)),Cmp.is_lt(c),True{},Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(x,m),c,rank),strict)
    case False{}:
      N.le_of_lt(x,m,Equal.trans(Bool,Cmp.is_lt(Nat.cmp(x,m)),Cmp.is_lt(c),True{},Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(x,m),c,rank),strict))

def at(c: Cmp,odd: Bool,+x: Nat,+m: Nat,rank: {Nat.cmp(x,m) == c : Cmp}) -> Side<odd,x,m,Even.nearest(c,False{},odd,False{})>:
  match c odd:
    case LT{} False{}: Down{{==},below_cmp(False{},LT{},x,m,rank,{==})}
    case LT{} True{}: Down{{==},below_cmp(True{},LT{},x,m,rank,{==})}
    case EQ{} False{}: Down{{==},Equal.cong(Cmp,Bool,Cmp.is_le,Nat.cmp(x,m),EQ{},rank)}
    case EQ{} True{}: Up{{==},Equal.cong(Cmp,Bool,Cmp.is_ge,Nat.cmp(x,m),EQ{},rank)}
    case GT{} False{}: Up{{==},Equal.cong(Cmp,Bool,Cmp.is_gt,Nat.cmp(x,m),GT{},rank)}
    case GT{} True{}: Up{{==},Equal.cong(Cmp,Bool,Cmp.is_ge,Nat.cmp(x,m),GT{},rank)}

def weak_at(even: Bool,+x: Nat,+y: Nat,lt: N.lt(x,y)) -> {End.below(even,x,y) == True{} : Bool}:
  match even:
    case True{}: N.le_of_lt(x,y,lt)
    case False{}: lt

def add_d(even: Bool,+a: Nat,+b: Nat,+d: Nat,e: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,Nat.add(a,d),Nat.add(b,d)) == True{} : Bool}:
  match even:
    case True{}: N.add_le_add_right(a,b,d,e)
    case False{}: N.add_lt_add_right(a,b,d,e)

def plus_pos(+x: Nat,+d: Nat,pos: N.lt(0n,d)) -> N.lt(x,Nat.add(x,d)):
  %N.add_zero(x) : N.lt(_,Nat.add(x,d))
  N.add_lt_add_left(0n,d,x,pos)

def bumped(+q: Nat,+up: Bool) -> Nat: Nat.add(q,L.scale(up,1n))

def selected(+q: Nat,+x: Nat,+d: Nat,+up: Bool,+pos: N.lt(0n,d),
    floor: N.le(Grid.center(q,d),x),ceil: N.lt(x,Grid.center(1n+q,d)),
    side: Side<Grid.odd(q),x,Grid.midpoint(q,d),up>) -> Grid.Cell(Bool.not(Grid.odd(bumped(q,up))),bumped(q,up),x,d):
  match side:
    case Down{choice,keep}:
      %choice : Grid.Cell(Bool.not(Grid.odd(bumped(q,_))),bumped(q,_),x,d)
      %N.add_zero_sym(q) : Grid.Cell(Bool.not(Grid.odd(_)),_,x,d)
      (weak_at(Bool.not(Grid.odd(q)),Grid.center(q,d),Nat.add(x,d),N.lt_of_le_of_lt(Grid.center(q,d),x,Nat.add(x,d),floor,plus_pos(x,d,pos))),keep)
    case Up{choice,bump}:
      +y = Grid.midpoint(q,d)
      +z = Grid.center(1n+q,d)
      +h = Grid.midpoint(1n+q,d)
      +c = Grid.odd(q)
      +lb : {End.below(c,y,x) == True{} : Bool} = (%Sides.reversed(x,y,c) : {_ == True{} : Bool}; bump)
      +lo : {End.below(Bool.not(Grid.odd(1n+q)),z,Nat.add(x,d)) == True{} : Bool} = (
        %Equal.sym(Bool,Bool.not(Grid.odd(1n+q)),c,Grid.even_succ(q)) : {End.below(_,z,Nat.add(x,d)) == True{} : Bool}
        %Equal.sym(Nat,z,Nat.add(y,d),Grid.next_center(q,d)) : {End.below(c,_,Nat.add(x,d)) == True{} : Bool}
        add_d(c,y,x,d,lb))
      %choice : Grid.Cell(Bool.not(Grid.odd(bumped(q,_))),bumped(q,_),x,d)
      %Equal.sym(Nat,Nat.add(q,1n),1n+q,N.add_comm(q,1n)) : Grid.Cell(Bool.not(Grid.odd(_)),_,x,d)
      (lo,weak_at(Bool.not(Grid.odd(1n+q)),x,h,N.lt_trans(x,z,h,ceil,plus_pos(z,d,pos))))

def exact(+q: Nat,+x: Nat,+d: Nat,pos: N.lt(0n,d),floor: N.le(Grid.center(q,d),x),ceil: N.lt(x,Grid.center(1n+q,d))) ->
    Grid.Cell(Bool.not(Grid.odd(bumped(q,Grid.decision(q,x,d)))),bumped(q,Grid.decision(q,x,d)),x,d):
  selected(q,x,d,Grid.decision(q,x,d),pos,floor,ceil,at(Nat.cmp(x,Grid.midpoint(q,d)),Grid.odd(q),x,Grid.midpoint(q,d),{==}))
