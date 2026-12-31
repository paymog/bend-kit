import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap-slots-proof.bend as S

def after(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2, T>, +i: Nat, +x: T, n: Nat, +h: N.lt(n, i)) ->
    {S.mass(~T, ~w, s, M.write(T, s, i, xs, x), n) == S.mass(~T, ~w, s, xs, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +ys = M.write(T, s, i, xs, x)
      %Equal.sym(T, M.at(T, s, ys, 1n+k), M.at(T, s, xs, 1n+k), S.other(T, s, xs, i, 1n+k, x, S.neq.gt(i, 1n+k, h))) :
        {Nat.add(w(_), S.mass(~T, ~w, s, ys, k)) == S.mass(~T, ~w, s, xs, 1n+k) : Nat}
      Equal.cong(Nat, Nat, a => Nat.add(w(M.at(T, s, xs, 1n+k)), a), S.mass(~T, ~w, s, ys, k), S.mass(~T, ~w, s, xs, k),
        after(~T, ~w, s, xs, i, x, k, N.lt_trans(k, 1n+k, i, N.lt_succ_self(k), h)))

def top(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2, T>, +k: Nat, +x: T) ->
    {S.mass(~T, ~w, s, M.write(T, s, 1n+k, xs, x), 1n+k) == Nat.add(w(x), S.mass(~T, ~w, s, xs, k)) : Nat}:
  +ys = M.write(T, s, 1n+k, xs, x)
  %Equal.sym(T, M.at(T, s, ys, 1n+k), x, S.same(T, s, xs, 1n+k, x)) :
    {Nat.add(w(_), S.mass(~T, ~w, s, ys, k)) == Nat.add(w(x), S.mass(~T, ~w, s, xs, k)) : Nat}
  Equal.cong(Nat, Nat, a => Nat.add(w(x), a), S.mass(~T, ~w, s, ys, k), S.mass(~T, ~w, s, xs, k),
    after(~T, ~w, s, xs, 1n+k, x, k, N.lt_succ_self(k)))

def swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  N.add_left_comm(a, b, c)

def shift(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, h: {Nat.add(a,b) == Nat.add(c,d) : Nat}) ->
    {Nat.add(a, Nat.add(e,b)) == Nat.add(c, Nat.add(e,d)) : Nat}:
  %Equal.sym(Nat, Nat.add(a, Nat.add(e,b)), Nat.add(e, Nat.add(a,b)), swap(a,e,b)) : {_ == Nat.add(c, Nat.add(e,d)) : Nat}
  %Equal.sym(Nat,Nat.add(a,b),Nat.add(c,d),h) : {Nat.add(e,_) == Nat.add(c,Nat.add(e,d)) : Nat}
  swap(e,c,d)

def split(-P: Data, b: Bool, yes: @+e: {b == True{} : Bool} -> P, no: @+e: {b == False{} : Bool} -> P) -> P:
  match b:
    case True{}:
      yes({==})
    case False{}:
      no({==})

def change(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2, T>, +i: Nat, +x: T, n: Nat, +lo: N.lt(0n,i), +hi: N.le(i,n)) ->
    {Nat.add(w(M.at(T,s,xs,i)), S.mass(~T,~w,s,M.write(T,s,i,xs,x),n)) == Nat.add(w(x), S.mass(~T,~w,s,xs,n)) : Nat}:
  match n:
    case 0n:
      Empty.absurd({Nat.add(w(M.at(T,s,xs,i)),0n) == Nat.add(w(x),0n) : Nat}, N.lt_zero(0n)(N.lt_of_lt_of_le(0n,i,0n,lo,hi)))
    case 1n+ +k:
      +ys = M.write(T,s,i,xs,x)
      +a = w(M.at(T,s,xs,i))
      +b = w(M.at(T,s,xs,1n+k))
      split({Nat.add(a,S.mass(~T,~w,s,ys,1n+k)) == Nat.add(w(x),S.mass(~T,~w,s,xs,1n+k)) : Nat}, Nat.is_lt(i,1n+k),
        +e => (%Equal.sym(T,M.at(T,s,ys,1n+k),M.at(T,s,xs,1n+k),S.other(T,s,xs,i,1n+k,x,S.neq.lt(i,1n+k,e))) :
          {Nat.add(a,Nat.add(w(_),S.mass(~T,~w,s,ys,k))) == Nat.add(w(x),S.mass(~T,~w,s,xs,1n+k)) : Nat}
          shift(a,S.mass(~T,~w,s,ys,k),w(x),S.mass(~T,~w,s,xs,k),b,change(~T,~w,s,xs,i,x,k,lo,N.le_of_lt_succ(i,k,e)))),
        +e => (%Equal.sym(Nat,i,1n+k,N.le_antisymm(i,1n+k,hi,N.le_of_not_lt(i,1n+k,e))) :
          {Nat.add(w(M.at(T,s,xs,_)),S.mass(~T,~w,s,M.write(T,s,_,xs,x),1n+k)) == Nat.add(w(x),S.mass(~T,~w,s,xs,1n+k)) : Nat}
          %Equal.sym(Nat,S.mass(~T,~w,s,M.write(T,s,1n+k,xs,x),1n+k),Nat.add(w(x),S.mass(~T,~w,s,xs,k)),top(~T,~w,s,xs,k,x)) :
            {Nat.add(b,_) == Nat.add(w(x),S.mass(~T,~w,s,xs,1n+k)) : Nat}
          swap(b,w(x),S.mass(~T,~w,s,xs,k))))

def Balance(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2,T>, n: Nat, i: Nat, x: T, m: Nat) -> Data:
  {Nat.add(w(M.at(T,s,xs,i)),m) == Nat.add(w(x),S.mass(~T,~w,s,xs,n)) : Nat}

def carry(+a: Nat, +b: Nat, +x: Nat, +m: Nat, +p: Nat, +q: Nat,
    eq: {Nat.add(a,m) == Nat.add(x,p) : Nat}, set: {Nat.add(a,q) == Nat.add(b,p) : Nat}) ->
    {Nat.add(b,m) == Nat.add(x,q) : Nat}:
  N.add_left_cancel(a,Nat.add(b,m),Nat.add(x,q),
    (%Equal.sym(Nat,Nat.add(a,Nat.add(b,m)),Nat.add(b,Nat.add(a,m)),swap(a,b,m)) : {_ == Nat.add(a,Nat.add(x,q)) : Nat}
     %Equal.sym(Nat,Nat.add(a,Nat.add(x,q)),Nat.add(x,Nat.add(a,q)),swap(a,x,q)) : {Nat.add(b,Nat.add(a,m)) == _ : Nat}
     %Equal.sym(Nat,Nat.add(a,m),Nat.add(x,p),eq) : {Nat.add(b,_) == Nat.add(x,Nat.add(a,q)) : Nat}
     %Equal.sym(Nat,Nat.add(a,q),Nat.add(b,p),set) : {Nat.add(b,Nat.add(x,p)) == Nat.add(x,_) : Nat}
     swap(b,x,p)))

def move(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat, +x: T, +m: Nat,
    lo: N.lt(0n,i), hi: N.le(i,n), ne: {Nat.is_eq(i,j) == False{} : Bool}, h: Balance(~T,~w,s,xs,n,i,x,m)) ->
    Balance(~T,~w,s,M.write(T,s,i,xs,M.at(T,s,xs,j)),n,j,x,m):
  +y = M.at(T,s,xs,j)
  +ys = M.write(T,s,i,xs,y)
  %Equal.sym(T,M.at(T,s,ys,j),y,S.other(T,s,xs,i,j,y,ne)) :
    {Nat.add(w(_),m) == Nat.add(w(x),S.mass(~T,~w,s,ys,n)) : Nat}
  carry(w(M.at(T,s,xs,i)),w(y),w(x),m,S.mass(~T,~w,s,xs,n),S.mass(~T,~w,s,ys,n),h,change(~T,~w,s,xs,i,y,n,lo,hi))

def close(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat,
    lo: N.lt(0n,i), hi: N.le(i,n), h: Balance(~T,~w,s,xs,n,i,x,m)) ->
    {S.mass(~T,~w,s,M.write(T,s,i,xs,x),n) == m : Nat}:
  +a = w(M.at(T,s,xs,i))
  +b = S.mass(~T,~w,s,M.write(T,s,i,xs,x),n)
  N.add_left_cancel(a,b,m,Equal.trans(Nat,Nat.add(a,b),Nat.add(w(x),S.mass(~T,~w,s,xs,n)),Nat.add(a,m),
    change(~T,~w,s,xs,i,x,n,lo,hi),Equal.sym(Nat,Nat.add(a,m),Nat.add(w(x),S.mass(~T,~w,s,xs,n)),h)))
