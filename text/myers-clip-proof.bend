import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N

def clip(es: List<&2,T.Edit<Char>>,a: Nat,b: Nat) -> List<&2,T.Edit<Char>>:
  match es a b:
    case Nil{} _ _: Nil{}
    case Con{T.Del{x},t} 0n _: T.Del{x} <> clip(t,0n,b)
    case Con{T.Del{_},t} 1n+p _: clip(t,p,b)
    case Con{T.Ins{x},t} _ 0n: T.Ins{x} <> clip(t,a,0n)
    case Con{T.Ins{_},t} _ 1n+q: clip(t,a,q)
    case Con{T.Same{x,y},t} 0n 0n: T.Same{x,y} <> clip(t,0n,0n)
    case Con{T.Same{_,y},t} 1n+p 0n: T.Ins{y} <> clip(t,p,0n)
    case Con{T.Same{x,_},t} 0n 1n+q: T.Del{x} <> clip(t,0n,q)
    case Con{T.Same{_,_},t} 1n+p 1n+q: clip(t,p,q)

def gap(a: Nat,b: Nat) -> Nat:
  match a b:
    case 0n _: b
    case 1n+p 0n: 1n+p
    case 1n+p 1n+q: gap(p,q)

def gap_zero(a: Nat) -> {gap(a,0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: {==}

def gap_left(a: Nat,b: Nat) -> N.le(gap(a,b),1n+gap(1n+a,b)):
  match a b:
    case 0n 0n: {==}
    case 1n+ +p 0n: N.le_add_left(1n+p,2n)
    case 0n 1n+q: N.le_refl(1n+q)
    case 1n+p 1n+q: gap_left(p,q)

def gap_right(a: Nat,b: Nat) -> N.le(gap(a,b),1n+gap(a,1n+b)):
  match a b:
    case 0n +q: N.le_add_left(q,2n)
    case 1n+ +p 0n:
      %Equal.sym(Nat,gap(p,0n),p,gap_zero(p)) : N.le(1n+p,1n+_)
      N.le_refl(1n+p)
    case 1n+p 1n+q: gap_right(p,q)

def gap_diag(n: Nat) -> {gap(n,n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: gap_diag(p)

def bump(+a: Nat,+b: Nat) -> {Nat.add(a,1n+b) == 1n+Nat.add(a,b) : Nat}:
  Equal.trans(Nat,Nat.add(a,1n+b),Nat.add(Nat.add(a,1n),b),1n+Nat.add(a,b),
    Equal.sym(Nat,Nat.add(Nat.add(a,1n),b),Nat.add(a,1n+b),N.add_assoc(a,1n,b)),
    Equal.cong(Nat,Nat,c => Nat.add(c,b),Nat.add(a,1n),1n+a,N.add_comm(a,1n)))

def spend(+n: Nat,+c: Nat,+low: Nat,+high: Nat,h: N.le(n,Nat.add(c,low)),g: N.le(low,1n+high)) -> N.le(n,1n+Nat.add(c,high)):
  %bump(c,high) : N.le(n,_)
  N.le_trans(n,Nat.add(c,low),Nat.add(c,1n+high),h,N.add_le_add_left(low,1n+high,c,g))

def grow(+n: Nat,+c: Nat,+b: Nat,h: N.le(n,Nat.add(c,b))) -> N.le(1n+n,Nat.add(c,1n+b)):
  +sum = Nat.add(c,b)
  Equal.trans(Bool,Nat.is_le(1n+n,Nat.add(c,1n+b)),Nat.is_le(1n+n,1n+sum),True{},
    Equal.cong(Nat,Bool,v => Nat.is_le(1n+n,v),Nat.add(c,1n+b),1n+sum,bump(c,b)),N.succ_le_succ(n,sum,h))

def priced(+es: List<&2,T.Edit<Char>>,+a: Nat,+b: Nat) -> N.le(I.price(clip(es,a,b)),Nat.add(I.price(es),gap(a,b))):
  match es a b:
    case Nil{} _ _: N.zero_le(gap(a,b))
    case Con{T.Del{_},+t} 0n _:
      N.succ_le_succ(I.price(clip(t,0n,b)),Nat.add(I.price(t),gap(0n,b)),priced(t,0n,b))
    case Con{T.Del{_},+t} 1n+ +p _:
      spend(I.price(clip(t,p,b)),I.price(t),gap(p,b),gap(1n+p,b),priced(t,p,b),gap_left(p,b))
    case Con{T.Ins{_},+t} _ 0n:
      N.succ_le_succ(I.price(clip(t,a,0n)),Nat.add(I.price(t),gap(a,0n)),priced(t,a,0n))
    case Con{T.Ins{_},+t} _ 1n+ +q:
      spend(I.price(clip(t,a,q)),I.price(t),gap(a,q),gap(a,1n+q),priced(t,a,q),gap_right(a,q))
    case Con{T.Same{_,_},t} 0n 0n: priced(t,0n,0n)
    case Con{T.Same{_,_},+t} 1n+ +p 0n:
      grow(I.price(clip(t,p,0n)),I.price(t),p,
        (%gap_zero(p) : N.le(I.price(clip(t,p,0n)),Nat.add(I.price(t),_)); priced(t,p,0n)))
    case Con{T.Same{_,_},+t} 0n 1n+ +q:
      grow(I.price(clip(t,0n,q)),I.price(t),q,priced(t,0n,q))
    case Con{T.Same{_,_},t} 1n+p 1n+q: priced(t,p,q)

def diagonal(+es: List<&2,T.Edit<Char>>,+n: Nat) -> N.le(I.price(clip(es,n,n)),I.price(es)):
  %N.add_zero(I.price(es)) : N.le(I.price(clip(es,n,n)),_)
  %gap_diag(n) : N.le(I.price(clip(es,n,n)),Nat.add(I.price(es),_))
  priced(es,n,n)

def Edits() -> Data: List<&2,T.Edit<Char>>
def Chars() -> Data: List<&2,Char>

def drop_zero(xs: Chars()) -> {List.drop(&2,Char,xs,0n) == xs : Chars()}:
  match xs:
    case Nil{}: {==}
    case Con{_,_}: {==}

def keep(+x: Char,+xs: Chars(),+ys: Chars(),e: {xs == List.drop(&2,Char,ys,0n) : Chars()}) ->
  {x <> xs == x <> ys : Chars()}:
  %drop_zero(ys) : {x <> xs == x <> _ : Chars()}
  Equal.cong(Chars(),Chars(),v => x <> v,xs,List.drop(&2,Char,ys,0n),e)

def before(+es: Edits(),+a: Nat,+b: Nat) ->
  {T.before(Char,clip(es,a,b)) == List.drop(&2,Char,T.before(Char,es),a) : Chars()}:
  match es a b:
    case Nil{} _ _: {==}
    case Con{T.Del{+x},+t} 0n _: keep(x,T.before(Char,clip(t,0n,b)),T.before(Char,t),before(t,0n,b))
    case Con{T.Del{_},+t} 1n+p _: before(t,p,b)
    case Con{T.Ins{+x},+t} _ 0n: before(t,a,0n)
    case Con{T.Ins{_},+t} _ 1n+q: before(t,a,q)
    case Con{T.Same{+x,+y},+t} 0n 0n: keep(x,T.before(Char,clip(t,0n,0n)),T.before(Char,t),before(t,0n,0n))
    case Con{T.Same{_,+y},+t} 1n+p 0n: before(t,p,0n)
    case Con{T.Same{+x,_},+t} 0n 1n+q: keep(x,T.before(Char,clip(t,0n,q)),T.before(Char,t),before(t,0n,q))
    case Con{T.Same{_,_},+t} 1n+p 1n+q: before(t,p,q)

def after(+es: Edits(),+a: Nat,+b: Nat) ->
  {T.after(Char,clip(es,a,b)) == List.drop(&2,Char,T.after(Char,es),b) : Chars()}:
  match es a b:
    case Nil{} _ _: {==}
    case Con{T.Del{+x},+t} 0n _: after(t,0n,b)
    case Con{T.Del{_},+t} 1n+p _: after(t,p,b)
    case Con{T.Ins{+x},+t} _ 0n: keep(x,T.after(Char,clip(t,a,0n)),T.after(Char,t),after(t,a,0n))
    case Con{T.Ins{_},+t} _ 1n+q: after(t,a,q)
    case Con{T.Same{+x,+y},+t} 0n 0n: keep(y,T.after(Char,clip(t,0n,0n)),T.after(Char,t),after(t,0n,0n))
    case Con{T.Same{_,+y},+t} 1n+p 0n: keep(y,T.after(Char,clip(t,p,0n)),T.after(Char,t),after(t,p,0n))
    case Con{T.Same{+x,_},+t} 0n 1n+q: after(t,0n,q)
    case Con{T.Same{_,_},+t} 1n+p 1n+q: after(t,p,q)

def aligned(+es: Edits(),+a: Nat,+b: Nat,h: I.Aligned(es)) -> I.Aligned(clip(es,a,b)):
  match es a b:
    case Nil{} _ _: Unit{}
    case Con{T.Del{_},t} 0n _: aligned(t,0n,b,h)
    case Con{T.Del{_},t} 1n+p _: aligned(t,p,b,h)
    case Con{T.Ins{_},t} _ 0n: aligned(t,a,0n,h)
    case Con{T.Ins{_},t} _ 1n+q: aligned(t,a,q,h)
    case Con{T.Same{x,y},t} 0n 0n:
      (eq,tail) = h
      (eq,aligned(t,0n,0n,tail))
    case Con{T.Same{_,_},t} 1n+p 0n:
      (_,tail) = h
      aligned(t,p,0n,tail)
    case Con{T.Same{_,_},t} 0n 1n+q:
      (_,tail) = h
      aligned(t,0n,q,tail)
    case Con{T.Same{_,_},t} 1n+p 1n+q:
      (_,tail) = h
      aligned(t,p,q,tail)

