import Base
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as I
import ./myers-reverse-proof.bend as R
import ./myers-trim-proof.bend as T
import ../collections/vec-list-model.bend as V
import bend-mathlib@0.8.0.0/list.bend as ListL
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/perfect.bend as P

def get(+seed: Char,+xs: C.Chars(),+n: Nat) -> Char: V.at(Char,seed,xs,n)

def prefix(n: Nat,a: C.Chars(),+b: C.Chars(),+seed: Char,h: N.lt(n,I.width(a))) ->
  {get(seed,T.cat(a,b),n) == get(seed,a,n) : Char}:
  match n a:
    case 0n Nil{}: Empty.absurd({get(seed,T.cat(Nil{},b),0n) == get(seed,Nil{},0n) : Char},P.ft(h))
    case 1n+m Nil{}: Empty.absurd({get(seed,T.cat(Nil{},b),1n+m) == get(seed,Nil{},1n+m) : Char},P.ft(h))
    case 0n Con{_,_}: {==}
    case 1n+m Con{_,t}: prefix(m,t,b,seed,h)

def suffix(a: C.Chars(),+b: C.Chars(),+n: Nat,+seed: Char) ->
  {get(seed,T.cat(a,b),Nat.add(I.width(a),n)) == get(seed,b,n) : Char}:
  match a:
    case Nil{}: {==}
    case Con{_,t}: suffix(t,b,n,seed)

def rev(+xs: C.Chars()) -> C.Chars(): R.rev(Char,xs)

def rev_cons(+x: Char,+t: C.Chars()) -> {rev(x <> t) == T.cat(rev(t),x <> Nil{}) : C.Chars()}:
  R.reverse_cat(x <> Nil{},t)

def rev_width(xs: C.Chars()) -> {I.width(rev(xs)) == I.width(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      %Equal.sym(C.Chars(),rev(x <> t),T.cat(rev(t),x <> Nil{}),rev_cons(x,t)) : {I.width(_) == 1n+I.width(t) : Nat}
      %Equal.sym(Nat,I.width(T.cat(rev(t),x <> Nil{})),Nat.add(I.width(rev(t)),1n),ListL.length_append(&2,Char,rev(t),x <> Nil{})) : {_ == 1n+I.width(t) : Nat}
      %Equal.sym(Nat,Nat.add(I.width(rev(t)),1n),Nat.add(1n,I.width(rev(t))),N.add_comm(I.width(rev(t)),1n)) : {_ == 1n+I.width(t) : Nat}
      Equal.cong(Nat,Nat,v => 1n+v,I.width(rev(t)),I.width(t),rev_width(t))

def sub_step(m: Nat,n: Nat,h: N.lt(n,m)) -> {Nat.sub(m,n) == 1n+Nat.sub(m,1n+n) : Nat}:
  match m n:
    case 0n 0n: Empty.absurd({Nat.sub(0n,0n) == 1n+Nat.sub(0n,1n) : Nat},P.ft(h))
    case 0n 1n+k: Empty.absurd({Nat.sub(0n,1n+k) == 1n+Nat.sub(0n,2n+k) : Nat},P.ft(h))
    case 1n+ +p 0n: Equal.cong(Nat,Nat,v => 1n+v,p,Nat.sub(p,0n),P.sub_zero(p))
    case 1n+p 1n+k: sub_step(p,k,h)

def reverse_one(in_prefix: Bool,+x: Char,+t: C.Chars(),+n: Nat,+seed: Char,+flag: {Nat.is_lt(n,I.width(t)) == in_prefix : Bool},fit: N.lt(n,1n+I.width(t)),
  further: N.lt(n,I.width(t)) -> {get(seed,rev(t),n) == get(seed,t,Nat.sub(I.width(t),1n+n)) : Char}) ->
  {get(seed,rev(x <> t),n) == get(seed,x <> t,Nat.sub(I.width(t),n)) : Char}:
  match in_prefix:
    case True{}:
      %Equal.sym(C.Chars(),rev(x <> t),T.cat(rev(t),x <> Nil{}),rev_cons(x,t)) : {get(seed,_,n) == get(seed,x <> t,Nat.sub(I.width(t),n)) : Char}
      %Equal.sym(Nat,Nat.sub(I.width(t),n),1n+Nat.sub(I.width(t),1n+n),sub_step(I.width(t),n,flag)) :
        {get(seed,T.cat(rev(t),x <> Nil{}),n) == get(seed,x <> t,_) : Char}
      Equal.trans(Char,get(seed,T.cat(rev(t),x <> Nil{}),n),get(seed,rev(t),n),get(seed,t,Nat.sub(I.width(t),1n+n)),
        prefix(n,rev(t),x <> Nil{},seed,(%Equal.sym(Nat,I.width(rev(t)),I.width(t),rev_width(t)) : N.lt(n,_); flag)),further(flag))
    case False{}:
      +w = I.width(t)
      +eq = N.le_antisymm(n,w,N.le_of_lt_succ(n,w,fit),N.le_of_not_lt(n,w,flag))
      %Equal.sym(Nat,n,w,eq) : {get(seed,rev(x <> t),_) == get(seed,x <> t,Nat.sub(w,_)) : Char}
      %Equal.sym(Nat,Nat.sub(w,w),0n,N.sub_self(w)) : {get(seed,rev(x <> t),w) == get(seed,x <> t,_) : Char}
      %Equal.sym(C.Chars(),rev(x <> t),T.cat(rev(t),x <> Nil{}),rev_cons(x,t)) : {get(seed,_,w) == x : Char}
      %rev_width(t) : {get(seed,T.cat(rev(t),x <> Nil{}),_) == x : Char}
      %N.add_zero(I.width(rev(t))) : {get(seed,T.cat(rev(t),x <> Nil{}),_) == x : Char}
      suffix(rev(t),x <> Nil{},0n,seed)

def reverse_at(xs: C.Chars(),+n: Nat,+seed: Char,fit: N.lt(n,I.width(xs))) ->
  {get(seed,rev(xs),n) == get(seed,xs,Nat.sub(I.width(xs),1n+n)) : Char}:
  match xs:
    case Nil{}: Empty.absurd({get(seed,rev(Nil{}),n) == get(seed,Nil{},Nat.sub(0n,1n+n)) : Char},N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,n,0n,N.zero_le(n),fit)))
    case Con{+x,+t}: reverse_one(Nat.is_lt(n,I.width(t)),x,t,n,seed,{==},fit,h => reverse_at(t,n,seed,h))

def orient(rev: Bool,xs: C.Chars()) -> C.Chars():
  match rev:
    case False{}: xs
    case True{}: R.rev(Char,xs)

def orient_width(rev: Bool,+xs: C.Chars()) -> {I.width(orient(rev,xs)) == I.width(xs) : Nat}:
  match rev:
    case False{}: {==}
    case True{}: rev_width(xs)

def local_index(+rev: Bool,+xs: C.Chars(),+x: Nat) -> Nat:
  Bool.pick(Nat,rev,Nat.sub(I.width(xs),1n+x),x)

def local_fits(rev: Bool,+xs: C.Chars(),+x: Nat,h: N.lt(x,I.width(xs))) -> N.lt(local_index(rev,xs,x),I.width(xs)):
  match rev:
    case False{}: h
    case True{}:
      +n = I.width(xs)
      +room = N.succ_le_of_lt(x,n,h)
      +r = Nat.sub(n,1n+x)
      %N.sub_add_cancel(n,1n+x,room) : N.lt(r,_)
      %Equal.sym(Nat,Nat.add(r,1n+x),1n+Nat.add(r,x),N.add_succ(r,x)) : N.lt(r,_)
      N.lt_of_le_of_lt(r,Nat.add(r,x),1n+Nat.add(r,x),N.le_add_right(r,x),N.lt_succ_self(Nat.add(r,x)))

def get_oriented(rev: Bool,+xs: C.Chars(),+x: Nat,+seed: Char,fit: N.lt(x,I.width(xs))) ->
  {get(seed,orient(rev,xs),x) == get(seed,xs,local_index(rev,xs,x)) : Char}:
  match rev:
    case False{}: {==}
    case True{}: reverse_at(xs,x,seed,fit)

def region(+pre: C.Chars(),+part: C.Chars(),+post: C.Chars(),+rev: Bool,+x: Nat,+seed: Char,+fit: N.lt(x,I.width(part))) ->
  {get(seed,T.cat(pre,T.cat(part,post)),Nat.add(I.width(pre),local_index(rev,part,x))) ==
    get(seed,orient(rev,part),x) : Char}:
  +y = local_index(rev,part,x)
  +z = get(seed,part,y)
  %Equal.sym(Char,get(seed,T.cat(pre,T.cat(part,post)),Nat.add(I.width(pre),y)),get(seed,T.cat(part,post),y),suffix(pre,T.cat(part,post),y,seed)) :
    {_ == get(seed,orient(rev,part),x) : Char}
  Equal.trans(Char,get(seed,T.cat(part,post),y),z,get(seed,orient(rev,part),x),prefix(y,part,post,seed,local_fits(rev,part,x,fit)),
    Equal.sym(Char,get(seed,orient(rev,part),x),z,get_oriented(rev,part,x,seed,fit)))

def seed_independent(n: Nat,xs: C.Chars(),+a: Char,+b: Char,h: N.lt(n,I.width(xs))) ->
  {get(a,xs,n) == get(b,xs,n) : Char}:
  match n xs:
    case 0n Nil{}: Empty.absurd({a == b : Char},P.ft(h))
    case 1n+p Nil{}: Empty.absurd({a == b : Char},P.ft(h))
    case 0n Con{_,_}: {==}
    case 1n+p Con{_,t}: seed_independent(p,t,a,b,h)

def region_fits(+pre: C.Chars(),+part: C.Chars(),+post: C.Chars(),+rev: Bool,+x: Nat,fit: N.lt(x,I.width(part))) ->
  N.lt(Nat.add(I.width(pre),local_index(rev,part,x)),I.width(T.cat(pre,T.cat(part,post)))):
  +a = I.width(pre)
  +b = I.width(part)
  +q = local_index(rev,part,x)
  +tail = T.cat(part,post)
  %Equal.sym(Nat,I.width(T.cat(pre,tail)),Nat.add(a,I.width(tail)),ListL.length_append(&2,Char,pre,tail)) : N.lt(Nat.add(a,q),_)
  %Equal.sym(Nat,I.width(tail),Nat.add(b,I.width(post)),ListL.length_append(&2,Char,part,post)) : N.lt(Nat.add(a,q),Nat.add(a,_))
  N.lt_of_lt_of_le(Nat.add(a,q),Nat.add(a,b),Nat.add(a,Nat.add(b,I.width(post))),
    N.add_lt_add_left(q,b,a,local_fits(rev,part,x,fit)),N.add_le_add_left(b,Nat.add(b,I.width(post)),a,N.le_add_right(b,I.width(post))))
