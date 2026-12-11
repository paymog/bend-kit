import Base
import ./text.bend as T
import ../collections/vec-list-model.bend as M
import ../collections/vec-array-proof.bend as V
import ../lemmas/lemmas.bend as L
import bend-kit-lemmas@0.1.5.1/lemmas.bend as H
import ./patch-apply-proof.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def extend(-A: Data,+seed: A,xs: List<&2,A>,+x: A) ->
  {M.write(A,seed,List.length(&2,A,xs),xs,x) == List.append(&2,A,xs,x <> Nil{}) : List<&2,A>}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      Equal.cong(List<&2,A>,List<&2,A>,z => h <> z,M.write(A,seed,List.length(&2,A,t),t,x),List.append(&2,A,t,x <> Nil{}),extend(A,seed,t,x))

def snoc_length(-A: Data,xs: List<&2,A>,+x: A) ->
  {List.length(&2,A,List.append(&2,A,xs,x <> Nil{})) == 1n+List.length(&2,A,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_,+t}:
      Equal.cong(Nat,Nat,n => 1n+n,List.length(&2,A,List.append(&2,A,t,x <> Nil{})),1n+List.length(&2,A,t),snoc_length(A,t,x))

def snoc_append(-A: Data,pre: List<&2,A>,+x: A,+tail: List<&2,A>) ->
  {List.append(&2,A,List.append(&2,A,pre,x <> Nil{}),tail) == List.append(&2,A,pre,x <> tail) : List<&2,A>}:
  match pre:
    case Nil{}: {==}
    case Con{+h,+t}:
      Equal.cong(List<&2,A>,List<&2,A>,z => h <> z,List.append(&2,A,List.append(&2,A,t,x <> Nil{}),tail),List.append(&2,A,t,x <> tail),snoc_append(A,t,x,tail))

def append_nil(-A: Data,xs: List<&2,A>) -> {List.append(&2,A,xs,Nil{}) == xs : List<&2,A>}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      Equal.cong(List<&2,A>,List<&2,A>,z => h <> z,List.append(&2,A,t,Nil{}),t,append_nil(A,t))

def write_end(-A: Data,+d: Nat,+seed: A,+pre: List<&2,A>,+j: U32,+x: A,+hd: N.lt(d,32n),
  ej: {U32.to_nat(j) == List.length(&2,A,pre) : Nat},hj: N.lt(U32.to_nat(j),H.pow2(d))) ->
  {Array.set(A,M.build(A,d,seed,pre),j,x) == M.build(A,d,seed,List.append(&2,A,pre,x <> Nil{})) : Array<A>}:
  %extend(A,seed,pre,x) :
    {Array.set(A,M.build(A,d,seed,pre),j,x) == M.build(A,d,seed,_) : Array<A>}
  %ej : {Array.set(A,M.build(A,d,seed,pre),j,x) == M.build(A,d,seed,M.write(A,seed,_,pre,x)) : Array<A>}
  V.set(A,d,seed,pre,j,x,hd,hj)

def next_index(+j: U32,+n: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  e: {U32.to_nat(j) == n : Nat},h: N.lt(1n+n,cap)) -> {U32.to_nat(U32.add(j,1)) == 1n+n : Nat}:
  fit : N.lt(1n+n,L.pow2(32n)) = (%ec : N.lt(1n+n,_); h)
  %Equal.sym(U32,U32.add(j,1),U32.add(1,j),U32.add_comm(j,1)) : {U32.to_nat(_) == 1n+n : Nat}
  P.add_value(1,j,1n+n,Equal.cong(Nat,Nat,k => 1n+k,U32.to_nat(j),n,e),fit)

def fill_at(~A: Data,xs: List<&2,A>,+d: Nat,+seed: A,+pre: List<&2,A>,+j: U32,+cap: Nat,
  +ec: {cap == L.pow2(32n) : Nat},+hd: {Nat.is_lt(d,32n) == True{} : Bool},+hc: {Nat.is_le(H.pow2(d),cap) == True{} : Bool},
  +ej: {U32.to_nat(j) == List.length(&2,A,pre) : Nat},
  +space: {Nat.is_lt(Nat.add(List.length(&2,A,pre),List.length(&2,A,xs)),H.pow2(d)) == True{} : Bool}) ->
  {T.fill(~A,xs,M.build(A,d,seed,pre),j) == M.build(A,d,seed,List.append(&2,A,pre,xs)) : Array<A>}:
  match xs:
    case Nil{}:
      %Equal.sym(List<&2,A>,List.append(&2,A,pre,Nil{}),pre,append_nil(A,pre)) :
        {M.build(A,d,seed,pre) == M.build(A,d,seed,_) : Array<A>}
      {==}
    case Con{+x,+t}:
      +n = List.length(&2,A,pre)
      +m = List.length(&2,A,t)
      +bound = H.pow2(d)
      +p2 : List<&2,A> = List.append(&2,A,pre,x <> Nil{})
      +total = Nat.add(n,1n+m)
      +fit1 : {Nat.is_lt(1n+n,bound) == True{} : Bool} = N.lt_of_le_of_lt(1n+n,total,bound,
        (%Equal.sym(Nat,total,1n+Nat.add(n,m),N.add_succ(n,m)) : N.le(1n+n,_); N.succ_le_succ(n,Nat.add(n,m),N.le_add_right(n,m))),space)
      hj : N.lt(U32.to_nat(j),bound) = (%Equal.sym(Nat,U32.to_nat(j),n,ej) : N.lt(_,bound);
        N.lt_of_le_of_lt(n,1n+n,bound,N.le_of_lt(n,1n+n,N.lt_succ_self(n)),fit1))
      +e2 = Equal.trans(Nat,U32.to_nat(U32.add(j,1)),1n+n,List.length(&2,A,p2),
        next_index(j,n,cap,ec,ej,N.lt_of_lt_of_le(1n+n,bound,cap,fit1,hc)),
        Equal.sym(Nat,List.length(&2,A,p2),1n+n,snoc_length(A,pre,x)))
      +sum2 = Nat.add(List.length(&2,A,p2),m)
      +successor : Nat = 1n+Nat.add(n,m)
      +from_left = Equal.trans(Nat,Nat.add(1n+n,m),Nat.add(m,1n+n),successor,N.add_comm(1n+n,m),
        Equal.trans(Nat,Nat.add(m,1n+n),1n+Nat.add(m,n),successor,N.add_succ(m,n),
          Equal.cong(Nat,Nat,z => 1n+z,Nat.add(m,n),Nat.add(n,m),N.add_comm(m,n))))
      total_eq = Equal.trans(Nat,sum2,Nat.add(1n+n,m),total,
        Equal.cong(Nat,Nat,z => Nat.add(z,m),List.length(&2,A,p2),1n+n,snoc_length(A,pre,x)),
        Equal.trans(Nat,Nat.add(1n+n,m),successor,total,from_left,Equal.sym(Nat,total,successor,N.add_succ(n,m))))
      fit2 : N.lt(sum2,bound) = (%Equal.sym(Nat,sum2,total,total_eq) : N.lt(_,bound); space)
      %Equal.sym(Array<A>,Array.set(A,M.build(A,d,seed,pre),j,x),M.build(A,d,seed,p2),write_end(A,d,seed,pre,j,x,hd,ej,hj)) :
        {T.fill(~A,t,_,U32.add(j,1)) == M.build(A,d,seed,List.append(&2,A,pre,x <> t)) : Array<A>}
      %snoc_append(A,pre,x,t) : {T.fill(~A,t,M.build(A,d,seed,p2),U32.add(j,1)) == M.build(A,d,seed,_) : Array<A>}
      fill_at(~A,t,d,seed,p2,U32.add(j,1),cap,ec,hd,hc,e2,fit2)

def new_empty(-A: Data,d: Nat,+seed: A) -> {Array.new(A,d,seed) == M.build(A,d,seed,Nil{}) : Array<A>}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(List<&2,A>,M.drop(A,H.pow2(p),Nil{}),Nil{},M.drop_nil(A,H.pow2(p))) : {Array.new(A,1n+p,seed) == ANode{M.build(A,p,seed,Nil{}),M.build(A,p,seed,_)} : Array<A>}
      %new_empty(A,p,seed) : {ANode{Array.new(A,p,seed),Array.new(A,p,seed)} == ANode{_,_} : Array<A>}
      {==}

def filled(~A: Data,+xs: List<&2,A>,+d: Nat,+seed: A,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  hd: N.lt(d,32n),hc: N.le(H.pow2(d),cap),space: N.lt(List.length(&2,A,xs),H.pow2(d))) ->
  {T.fill(~A,xs,Array.new(A,d,seed),0) == M.build(A,d,seed,xs) : Array<A>}:
  %Equal.sym(Array<A>,Array.new(A,d,seed),M.build(A,d,seed,Nil{}),new_empty(A,d,seed)) :
    {T.fill(~A,xs,_,0) == M.build(A,d,seed,xs) : Array<A>}
  fill_at(~A,xs,d,seed,Nil{},0,cap,ec,hd,hc,{==},space)
