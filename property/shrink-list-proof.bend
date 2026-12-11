import Base
import ./shrink.bend as S
import ./shrink-order-proof.bend as O
import bend-mathlib@0.8.0.0/nat.bend as N

def rank(~A: Data,~weight: A -> Nat,xs: List<&2,A>) -> Nat:
  match xs:
    case Nil{}: 0n
    case h <> t: Nat.add(1n+weight(h),rank(~A,~weight,t))

def append.below(~A: Data,~weight: A -> Nat,+n: Nat,xs: List<&1,A>,-ys: List<&1,A>,
  hx: O.Below(~A,~weight,n,xs),hy: O.Below(~A,~weight,n,ys)) -> O.Below(~A,~weight,n,List.append(&1,A,xs,ys)):
  match xs:
    case Nil{}: hy
    case x <> t:
      (head,tail) = hx
      (head,append.below(~A,~weight,n,t,ys,tail,hy))

def drop.le(~A: Data,~weight: A -> Nat,+xs: List<&2,A>,k: Nat) ->
  N.le(rank(~A,~weight,List.drop(&2,A,xs,k)),rank(~A,~weight,xs)):
  match xs k:
    case Nil{} _: {==}
    case h <> t 0n: N.le_refl(rank(~A,~weight,h <> t))
    case +h <> +t 1n+ +p:
      +tail = rank(~A,~weight,t)
      N.le_trans(rank(~A,~weight,List.drop(&2,A,t,p)),tail,Nat.add(1n+weight(h),tail),drop.le(~A,~weight,t,p),N.le_add_left(tail,1n+weight(h)))

def drop.lt(~A: Data,~weight: A -> Nat,+h: A,+t: List<&2,A>,k: Nat,pos: N.lt(0n,k)) ->
  N.lt(rank(~A,~weight,List.drop(&2,A,h <> t,k)),rank(~A,~weight,h <> t)):
  match k:
    case 0n: Empty.absurd(N.lt(rank(~A,~weight,h <> t),rank(~A,~weight,h <> t)),N.lt_zero(0n)(pos))
    case 1n+ +p:
      +tail = rank(~A,~weight,t)
      +w = weight(h)
      N.lt_of_le_of_lt(rank(~A,~weight,List.drop(&2,A,t,p)),tail,1n+Nat.add(w,tail),drop.le(~A,~weight,t,p),
        N.lt_of_le_of_lt(tail,Nat.add(w,tail),1n+Nat.add(w,tail),N.le_add_left(tail,w),N.lt_succ_self(Nat.add(w,tail))))

def cut(~A: Data,~weight: A -> Nat,+xs: List<&2,A>,o: Nat,+k: Nat,pos: N.lt(0n,k),room: N.lt(o,List.length(&2,A,xs))) ->
  N.lt(rank(~A,~weight,List.append(&2,A,List.take(&2,A,xs,o),List.drop(&2,A,xs,Nat.add(o,k)))),rank(~A,~weight,xs)):
  match xs o:
    case Nil{} p: Empty.absurd(N.lt(0n,0n),N.lt_zero(p)(room))
    case +h <> +t 0n: drop.lt(~A,~weight,h,t,k,pos)
    case +h <> +t 1n+ +p:
      +cs = List.append(&2,A,List.take(&2,A,t,p),List.drop(&2,A,t,Nat.add(p,k)))
      N.add_lt_add_left(rank(~A,~weight,cs),rank(~A,~weight,t),1n+weight(h),cut(~A,~weight,t,p,k,pos,room))

def room(+o: Nat,+k: Nat,+n: Nat,pos: N.lt(0n,k),fit: {Nat.is_gt(Nat.add(o,k),n) == False{} : Bool}) -> N.lt(o,n):
  +end = Nat.add(o,k)
  +span : N.lt(o,end) = (%N.add_zero(o) : N.lt(_,end); N.add_lt_add_left(0n,k,o,pos))
  +ok = Equal.trans(Bool,Nat.is_lt(n,end),Nat.is_gt(end,n),False{},N.is_gt_eq_is_lt_sym(end,n),fit)
  N.lt_of_lt_of_le(o,end,n,span,N.le_of_not_lt(n,end,ok))

def chunks(~A: Data,~weight: A -> Nat,f: Nat,stop: Bool,+o: Nat,+k: Nat,+xs: List<&2,A>,+pos: N.lt(0n,k),
  fit: {Nat.is_gt(Nat.add(o,k),List.length(&2,A,xs)) == stop : Bool}) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list.chunks(A,f,stop,o,k,List.length(&2,A,xs),xs)):
  match f stop:
    case 0n _: Unit{}
    case 1n+p True{}: Unit{}
    case 1n+ +p False{}:
      +end = Nat.add(o,k)
      (cut(~A,~weight,xs,o,k,pos,room(o,k,List.length(&2,A,xs),pos,fit)),
       chunks(~A,~weight,p,Nat.is_gt(Nat.add(end,k),List.length(&2,A,xs)),end,k,xs,pos,{==}))

def deletions(~A: Data,~weight: A -> Nat,f: Nat,stop: Bool,+k: Nat,+xs: List<&2,A>,nz: {Nat.is_eq(k,0n) == stop : Bool}) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list.dels(A,f,stop,k,List.length(&2,A,xs),xs)):
  match f stop:
    case 0n _: Unit{}
    case 1n+p True{}: Unit{}
    case 1n+ +p False{}:
      +n = List.length(&2,A,xs)
      +h = Nat.div(k,2n)
      append.below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list.chunks(A,n,Nat.is_gt(k,n),0n,k,n,xs),S.list.dels(A,p,Nat.is_eq(h,0n),h,n,xs),
        chunks(~A,~weight,n,Nat.is_gt(k,n),0n,k,xs,O.positive(k,nz),{==}),
        deletions(~A,~weight,p,Nat.is_eq(h,0n),h,xs,{==}))

def heads(~A: Data,~weight: A -> Nat,+h: A,+t: List<&2,A>,cs: List<&1,A>,proof: O.Below(~A,~weight,weight(h),cs)) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,h <> t),S.list.heads(A,cs,t)):
  match cs:
    case Nil{}: Unit{}
    case +c <> rest:
      (single,others) = proof
      (N.add_lt_add_right(1n+weight(c),1n+weight(h),rank(~A,~weight,t),single),heads(~A,~weight,h,t,rest,others))

def tails(~A: Data,~weight: A -> Nat,+h: A,+t: List<&2,A>,cs: List<&1,List<&2,A>>,proof: O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,t),cs)) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,h <> t),S.list.cons(A,h,cs)):
  match cs:
    case Nil{}: Unit{}
    case +c <> rest:
      (single,others) = proof
      (N.add_lt_add_left(rank(~A,~weight,c),rank(~A,~weight,t),1n+weight(h),single),tails(~A,~weight,h,t,rest,others))

def ElementOrder(~A: Data,~weight: A -> Nat,~shrink: A -> List<&1,A>,xs: List<&2,A>) -> Data:
  match xs:
    case Nil{}: Unit
    case +x <> t: +Sigma<O.Below(~A,~weight,weight(x),shrink(x)), _ => ElementOrder(~A,~weight,~shrink,t)>

def ones(~A: Data,~weight: A -> Nat,~shrink: A -> List<&1,A>,+xs: List<&2,A>,less: ElementOrder(~A,~weight,~shrink,xs)) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list.ones(~A,~shrink,xs)):
  match xs:
    case Nil{}: Unit{}
    case +h <> +t:
      (head,tail) = less
      append.below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,h <> t),S.list.heads(A,shrink(h),t),S.list.cons(A,h,S.list.ones(~A,~shrink,t)),
        heads(~A,~weight,h,t,shrink(h),head),
        tails(~A,~weight,h,t,S.list.ones(~A,~shrink,t),ones(~A,~weight,~shrink,t,tail)))

def run(~A: Data,~weight: A -> Nat,~shrink: A -> List<&1,A>,+xs: List<&2,A>,less: ElementOrder(~A,~weight,~shrink,xs)) ->
  O.Below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list(~A,~shrink,xs)):
  +n = List.length(&2,A,xs)
  append.below(~List<&2,A>,~rank(~A,~weight),rank(~A,~weight,xs),S.list.dels(A,n,Nat.is_eq(n,0n),n,n,xs),S.list.ones(~A,~shrink,xs),
    deletions(~A,~weight,n,Nat.is_eq(n,0n),n,xs,{==}),ones(~A,~weight,~shrink,xs,less))

def zero(~A: Data,x: A) -> Nat: 0n

def length(~A: Data,xs: List<&2,A>) -> Nat: List.length(&2,A,xs)

def zero.length(~A: Data,+xs: List<&2,A>) -> {rank(~A,~zero(~A),xs) == length(~A,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> +t:
      Equal.cong(Nat,Nat,n => 1n+n,rank(~A,~zero(~A),t),length(~A,t),zero.length(~A,t))

def head.length(~A: Data,+tail: List<&2,A>,xs: List<&1,A>) ->
  O.Below(~List<&2,A>,~length(~A),2n+length(~A,tail),S.list.heads(A,xs,tail)):
  match xs:
    case Nil{}: Unit{}
    case c <> t:
      (N.lt_succ_self(1n+length(~A,tail)),head.length(~A,tail,t))

def tail.length(~A: Data,+x: A,+n: Nat,xs: List<&1,List<&2,A>>,h: O.Below(~List<&2,A>,~length(~A),1n+n,xs)) ->
  O.Below(~List<&2,A>,~length(~A),2n+n,S.list.cons(A,x,xs)):
  match xs:
    case Nil{}: Unit{}
    case y <> t:
      (one,rest) = h
      (one,tail.length(~A,x,n,t,rest))

def ones.length(~A: Data,~shrink: A -> List<&1,A>,+xs: List<&2,A>) ->
  O.Below(~List<&2,A>,~length(~A),1n+length(~A,xs),S.list.ones(~A,~shrink,xs)):
  match xs:
    case Nil{}: Unit{}
    case +h <> +t:
      +n = length(~A,t)
      append.below(~List<&2,A>,~length(~A),2n+n,S.list.heads(A,shrink(h),t),S.list.cons(A,h,S.list.ones(~A,~shrink,t)),
        head.length(~A,t,shrink(h)),tail.length(~A,h,n,S.list.ones(~A,~shrink,t),ones.length(~A,~shrink,t)))

def deletions.length(~A: Data,+n: Nat,xs: List<&1,List<&2,A>>,h: O.Below(~List<&2,A>,~rank(~A,~zero(~A)),n,xs)) ->
  O.Below(~List<&2,A>,~length(~A),1n+n,xs):
  match xs:
    case Nil{}: Unit{}
    case +x <> t:
      (one,rest) = h
      (N.lt_trans(length(~A,x),n,1n+n,(%zero.length(~A,x) : N.lt(_,n); one),N.lt_succ_self(n)),deletions.length(~A,n,t,rest))

def not_longer(~A: Data,~shrink: A -> List<&1,A>,+xs: List<&2,A>) ->
  O.Below(~List<&2,A>,~length(~A),1n+length(~A,xs),S.list(~A,~shrink,xs)):
  +n = length(~A,xs)
  append.below(~List<&2,A>,~length(~A),1n+n,S.list.dels(A,n,Nat.is_eq(n,0n),n,n,xs),S.list.ones(~A,~shrink,xs),
    deletions.length(~A,n,S.list.dels(A,n,Nat.is_eq(n,0n),n,n,xs),
      (%zero.length(~A,xs) : O.Below(~List<&2,A>,~rank(~A,~zero(~A)),_,S.list.dels(A,n,Nat.is_eq(n,0n),n,n,xs));
        deletions(~A,~zero(~A),n,Nat.is_eq(n,0n),n,xs,{==}))),
    ones.length(~A,~shrink,xs))
