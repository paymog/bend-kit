import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/nat.bend as N

def append(x: C.Edits(),y: C.Edits()) -> C.Edits(): List.append(&2,T.Edit<Char>,x,y)

def cons(+x: Char,+a: C.Chars(),+b: C.Chars(),e: {a == b : C.Chars()}) -> {x <> a == x <> b : C.Chars()}:
  Equal.cong(C.Chars(),C.Chars(),t => x <> t,a,b,e)

def before(x: C.Edits(),+y: C.Edits()) -> {T.before(Char,append(x,y)) == Trim.cat(T.before(Char,x),T.before(Char,y)) : C.Chars()}:
  match x:
    case Nil{}: {==}
    case Con{T.Del{+a},+t}: cons(a,T.before(Char,append(t,y)),Trim.cat(T.before(Char,t),T.before(Char,y)),before(t,y))
    case Con{T.Ins{_},t}: before(t,y)
    case Con{T.Same{+a,_},+t}: cons(a,T.before(Char,append(t,y)),Trim.cat(T.before(Char,t),T.before(Char,y)),before(t,y))

def after(x: C.Edits(),+y: C.Edits()) -> {T.after(Char,append(x,y)) == Trim.cat(T.after(Char,x),T.after(Char,y)) : C.Chars()}:
  match x:
    case Nil{}: {==}
    case Con{T.Del{_},t}: after(t,y)
    case Con{T.Ins{+b},+t}: cons(b,T.after(Char,append(t,y)),Trim.cat(T.after(Char,t),T.after(Char,y)),after(t,y))
    case Con{T.Same{_,+b},+t}: cons(b,T.after(Char,append(t,y)),Trim.cat(T.after(Char,t),T.after(Char,y)),after(t,y))

def aligned(x: C.Edits(),+y: C.Edits(),h: I.Aligned(x),k: I.Aligned(y)) -> I.Aligned(append(x,y)):
  match x:
    case Nil{}: k
    case Con{T.Del{_},t}: aligned(t,y,h,k)
    case Con{T.Ins{_},t}: aligned(t,y,h,k)
    case Con{T.Same{_,_},t}:
      (e,rest) = h
      (e,aligned(t,y,rest,k))

def price(x: C.Edits(),+y: C.Edits()) -> {I.price(append(x,y)) == Nat.add(I.price(x),I.price(y)) : Nat}:
  match x:
    case Nil{}: {==}
    case Con{T.Same{_,_},t}: price(t,y)
    case Con{T.Del{_},+t}:
      Equal.cong(Nat,Nat,n => 1n+n,I.price(append(t,y)),Nat.add(I.price(t),I.price(y)),price(t,y))
    case Con{T.Ins{_},+t}:
      Equal.cong(Nat,Nat,n => 1n+n,I.price(append(t,y)),Nat.add(I.price(t),I.price(y)),price(t,y))

def projection(+p: C.Chars(),+q: C.Chars(),+x: C.Chars(),+y: C.Chars(),+z: C.Chars(),ex: {p == x : C.Chars()},ey: {q == y : C.Chars()},
  ez: {z == Trim.cat(p,q) : C.Chars()}) -> {z == Trim.cat(x,y) : C.Chars()}:
  %ex : {z == Trim.cat(_,y) : C.Chars()}
  %ey : {z == Trim.cat(p,_) : C.Chars()}
  ez

def witnesses(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+nx: Nat,+ny: Nat,
  lx: I.Witness(a,b,nx),ly: I.Witness(c,d,ny)) ->
  I.Witness(Trim.cat(a,c),Trim.cat(b,d),Nat.add(nx,ny)):
  match lx ly:
    case Tuple{+x,Tuple{ea,Tuple{eb,Tuple{ex,hx}}}} Tuple{+y,Tuple{ec,Tuple{ed,Tuple{ey,hy}}}}:
      +out = append(x,y)
      +e0 = projection(T.before(Char,x),T.before(Char,y),a,c,T.before(Char,out),ea,ec,before(x,y))
      +e1 = projection(T.after(Char,x),T.after(Char,y),b,d,T.after(Char,out),eb,ed,after(x,y))
      +px = I.price(x)
      +py = I.price(y)
      +e2 = Equal.trans(Nat,I.price(out),Nat.add(px,py),Nat.add(nx,ny),price(x,y),
        (%Equal.sym(Nat,px,nx,ex) : {Nat.add(_,py) == Nat.add(nx,ny) : Nat};
         Equal.cong(Nat,Nat,v => Nat.add(nx,v),py,ny,ey)))
      (out,(e0,(e1,(e2,aligned(x,y,hx,hy)))))

def Budget(+a: C.Chars(),+b: C.Chars(),+lim: Nat) -> Type:
  &n: Nat -> N.le(n,lim) & I.Witness(a,b,n)

def both(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+nx: Nat,+ny: Nat,
  lx: Budget(a,b,nx),ly: Budget(c,d,ny)) ->
  Budget(Trim.cat(a,c),Trim.cat(b,d),Nat.add(nx,ny)):
  match lx ly:
    case Tuple{+i,Tuple{fi,x}} Tuple{+j,Tuple{fj,y}}:
      (Nat.add(i,j),(N.add_le_add(i,j,nx,ny,fi,fj),witnesses(a,b,c,d,i,j,x,y)))

def bounded(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+x: C.Edits(),+y: C.Edits(),+lim: Nat,
  hx: I.Aligned(x),hy: I.Aligned(y),ea: {T.before(Char,x) == a : C.Chars()},eb: {T.after(Char,x) == b : C.Chars()},
  ec: {T.before(Char,y) == c : C.Chars()},ed: {T.after(Char,y) == d : C.Chars()},room: N.le(Nat.add(I.price(x),I.price(y)),lim)) ->
  N.le(I.optimal(Trim.cat(a,c),Trim.cat(b,d)),lim):
  +out = append(x,y)
  Trim.pointwise(Trim.cat(a,c),Trim.cat(b,d),out,lim,aligned(x,y,hx,hy),
    projection(T.before(Char,x),T.before(Char,y),a,c,T.before(Char,out),ea,ec,before(x,y)),
    projection(T.after(Char,x),T.after(Char,y),b,d,T.after(Char,out),eb,ed,after(x,y)),
    (%Equal.sym(Nat,I.price(out),Nat.add(I.price(x),I.price(y)),price(x,y)) : N.le(_,lim); room))

def splice(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+skip_old: C.Chars(),+skip_new: C.Chars(),
  +x: C.Edits(),+y: C.Edits(),hx: I.Aligned(x),hy: I.Aligned(y),
  ea: {T.before(Char,x) == a : C.Chars()},eb: {T.after(Char,x) == b : C.Chars()},
  ec: {T.before(Char,y) == Trim.cat(skip_old,c) : C.Chars()},ed: {T.after(Char,y) == Trim.cat(skip_new,d) : C.Chars()},
  gap: {Trim.size(skip_old) == Trim.size(skip_new) : Nat}) ->
  N.le(I.optimal(Trim.cat(a,c),Trim.cat(b,d)),Nat.add(I.price(x),I.price(y))):
  +n = Trim.size(skip_old)
  +cut = C.clip(y,n,n)
  bounded(a,b,c,d,x,cut,Nat.add(I.price(x),I.price(y)),hx,C.aligned(y,n,n,hy),ea,eb,
    Trim.endpoint(skip_old,c,T.before(Char,cut),T.before(Char,y),C.before(y,n,n),ec),
    Trim.endpoint(skip_new,d,T.after(Char,cut),T.after(Char,y),
      (%gap : {T.after(Char,cut) == List.drop(&2,Char,T.after(Char,y),_) : C.Chars()}; C.after(y,n,n)),ed),
    N.add_le_add_left(I.price(cut),I.price(y),I.price(x),C.diagonal(y,n)))
