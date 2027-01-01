import Base
import ./f64.bend as F
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-cache-product-interval-proof.bend as Cell
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def triple_at(+ll: F.W2,+hh: F.W2,+cc: F.W2,+i: U32,+near: Bool,+up: Bool,+live: Bool,+t: Trace.State,
    +l: F.W2,+lr: U32,+h: F.W2,+hr: U32,+c: F.W2,+d: U32,
    +a: {F.Fast.div10(ll) == (l,lr) : F.W2 & U32},+b: {F.Fast.div10(hh) == (h,hr) : F.W2 & U32},
    +e: {F.Fast.div10(cc) == (c,d) : F.W2 & U32},
    +g: {F.W2.ge(h,F.Fast.inc(Bool.not(U32.is_zero(lr)),l)) == True{} : Bool},
    +n: {Trace.advance(F.Fast.inc(Bool.not(U32.is_zero(lr)),l),h,c,d,i,near,live) == t : Trace.State}) ->
    Trace.Move<Trace.Cursor{ll,hh,cc,i,near,up,live},t> & Trace.Move<Trace.Cursor{ll,hh,cc,i,near,up,live},t> & Trace.Move<Trace.Cursor{ll,hh,cc,i,near,up,live},t>:
  (Trace.Step{l,lr,h,hr,c,d,(a,b,e,g,n)},Trace.Step{l,lr,h,hr,c,d,(a,b,e,g,n)},Trace.Step{l,lr,h,hr,c,d,(a,b,e,g,n)})

def copies_at(s: Trace.State,+t: Trace.State,+l: F.W2,+lr: U32,+h: F.W2,+hr: U32,+c: F.W2,+d: U32,
    v: Trace.Valid(s,t,l,lr,h,hr,c,d)) -> Trace.Move<s,t> & Trace.Move<s,t> & Trace.Move<s,t>:
  match s:
    case Trace.Cursor{+ll,+hh,+cc,+i,+near,+up,+live}:
      (a,b,e,g,n) = v
      triple_at(ll,hh,cc,i,near,up,live,t,l,lr,h,hr,c,d,a,b,e,g,n)

def step(+s: Trace.State,+t: Trace.State,m: Trace.Move<s,t>) -> Trace.Move<s,t> & Trace.Move<s,t> & Trace.Move<s,t>:
  Trace.Step{l,lr,h,hr,c,d,v} = m
  copies_at(s,t,l,lr,h,hr,c,d,v)

def prepend(+s: Trace.State,+t: Trace.State,+u: Trace.State,+i: Nat,+j: Nat,+n: {i == 1n+j : Nat},
    edges: Trace.Move<s,t> & Trace.Move<s,t> & Trace.Move<s,t>,tails: Trace.Path<t,u,j> & Trace.Path<t,u,j> & Trace.Path<t,u,j>) ->
    Trace.Path<s,u,i> & Trace.Path<s,u,i> & Trace.Path<s,u,i>:
  (a,b,c) = edges
  (x,y,z) = tails
  (Trace.ShortMore{t,j,n,a,x},Trace.ShortMore{t,j,n,b,y},Trace.ShortMore{t,j,n,c,z})

def path(fuel: Nat,+s: Trace.State,+t: Trace.State,+i: Nat,p: Trace.Path<s,t,i>,fit: N.le(i,fuel)) ->
    Trace.Path<s,t,i> & Trace.Path<s,t,i> & Trace.Path<s,t,i>:
  match fuel p:
    case _ Trace.ShortStop{+same,+n}:
      (Trace.ShortStop{same,n},Trace.ShortStop{same,n},Trace.ShortStop{same,n})
    case 0n Trace.ShortMore{_,+j,n,_,_}:
      +bad = Cell.le_left_at(1n+j,i,0n,Equal.sym(Nat,i,1n+j,n),fit)
      Empty.absurd(Trace.Path<s,t,i> & Trace.Path<s,t,i> & Trace.Path<s,t,i>,Trunc.false_true(bad))
    case 1n+ +f Trace.ShortMore{+u,+j,+n,m,tail}:
      +room = Cell.le_left_at(1n+j,i,1n+f,Equal.sym(Nat,i,1n+j,n),fit)
      prepend(s,u,t,i,j,n,step(s,u,m),path(f,u,t,j,tail,N.le_of_succ_le_succ(j,f,room)))
