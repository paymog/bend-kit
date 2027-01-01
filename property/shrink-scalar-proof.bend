import Base
import ./shrink.bend as S
import ./shrink-order-proof.bend as O
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def char.weight(anchor: Bool,n: Nat) -> Nat:
  match anchor:
    case True{}: 0n
    case False{}: 1n+n

def char.rank(c: Char) -> Nat:
  Chr{+x} = c
  char.weight(U32.is_eq(x,97),U32.to_nat(x))

def weight.le(anchor: Bool,+n: Nat) -> N.le(char.weight(anchor,n),1n+n):
  match anchor:
    case True{}: {==}
    case False{}: N.le_refl(1n+n)

def lower(+v: U32,+c: U32,ne: {U32.is_eq(c,97) == False{} : Bool},h: N.lt(U32.to_nat(v),U32.to_nat(c))) -> N.lt(char.rank(Chr{v}),char.rank(Chr{c})):
  %Equal.sym(Bool,U32.is_eq(c,97),False{},ne) : N.lt(char.rank(Chr{v}),char.weight(_,U32.to_nat(c)))
  N.lt_of_le_of_lt(char.rank(Chr{v}),1n+U32.to_nat(v),1n+U32.to_nat(c),weight.le(U32.is_eq(v,97),U32.to_nat(v)),h)

def anchor(+c: U32,ne: {U32.is_eq(c,97) == False{} : Bool}) -> N.lt(char.rank(Chr{97}),char.rank(Chr{c})):
  %Equal.sym(Bool,U32.is_eq(c,97),False{},ne) : N.lt(0n,char.weight(_,U32.to_nat(c)))
  {==}

def cap.add(+base: U32,+v: U32,+limit: Nat,cap: {limit == L.pow2(32n) : Nat},h: N.lt(Nat.add(U32.to_nat(base),U32.to_nat(v)),limit)) ->
  {U32.to_nat(U32.add(base,v)) == Nat.add(U32.to_nat(base),U32.to_nat(v)) : Nat}:
  L.u32_add_nat(base,v,(%cap : N.lt(Nat.add(U32.to_nat(base),U32.to_nat(v)),_); h))

def add.reaches(+base: U32,+v: U32,+c: U32,+edge: Nat,sum: {Nat.add(U32.to_nat(base),edge) == U32.to_nat(c) : Nat},h: N.lt(U32.to_nat(v),edge)) ->
  N.lt(Nat.add(U32.to_nat(base),U32.to_nat(v)),U32.to_nat(c)):
  %sum : N.lt(Nat.add(U32.to_nat(base),U32.to_nat(v)),_)
  N.add_lt_add_left(U32.to_nat(v),edge,U32.to_nat(base),h)

def add.exact(+base: U32,+v: U32,+c: U32,+h: N.lt(Nat.add(U32.to_nat(base),U32.to_nat(v)),U32.to_nat(c))) ->
  N.lt(U32.to_nat(U32.add(base,v)),U32.to_nat(c)):
  +sum = Nat.add(U32.to_nat(base),U32.to_nat(v))
  %Equal.sym(Nat,U32.to_nat(U32.add(base,v)),sum,cap.add(base,v,L.pow2(32n),{==},N.lt_trans(sum,U32.to_nat(c),L.pow2(32n),h,L.u32_to_nat_lt(c)))) : N.lt(_,U32.to_nat(c))
  h

def lifted(+base: U32,+c: U32,+edge: Nat,+sum: {Nat.add(U32.to_nat(base),edge) == U32.to_nat(c) : Nat},
  +ne: {U32.is_eq(c,97) == False{} : Bool},xs: List<&1,U32>,small: O.Below(~U32,~U32.to_nat,edge,xs)) ->
  O.Below(~Char,~char.rank,char.rank(Chr{c}),S.char.lift(xs,base)):
  match xs:
    case Nil{}: Unit{}
    case +h <> t:
      (one,others) = small
      (lower(U32.add(base,h),c,ne,add.exact(base,h,c,add.reaches(base,h,c,edge,sum,one))),lifted(base,c,edge,sum,ne,t,others))

def diff(+c: U32,+fit: N.le(97n,U32.to_nat(c))) -> {Nat.add(97n,U32.to_nat(U32.sub(c,97))) == U32.to_nat(c) : Nat}:
  +n = U32.to_nat(c)
  %Equal.sym(Nat,U32.to_nat(U32.sub(c,97)),Nat.sub(n,97n),L.u32_sub_nat(c,97,fit)) : {Nat.add(97n,_) == n : Nat}
  Equal.trans(Nat,Nat.add(97n,Nat.sub(n,97n)),Nat.add(Nat.sub(n,97n),97n),n,N.add_comm(97n,Nat.sub(n,97n)),N.sub_add_cancel(n,97n,fit))

def at.gt(+c: U32,+e: {U32.cmp(c,97) == GT{} : Cmp}) -> N.le(97n,U32.to_nat(c)):
  +n = U32.to_nat(c)
  N.le_of_lt(97n,n,Equal.trans(Bool,Nat.is_lt(97n,n),Nat.is_gt(n,97n),True{},N.is_gt_eq_is_lt_sym(n,97n),
    (%Equal.sym(Cmp,Nat.cmp(n,97n),GT{},Equal.trans(Cmp,Nat.cmp(n,97n),U32.cmp(c,97),GT{},L.u32_cmp_nat_sym(c,97),e)) :
      {Cmp.is_gt(_) == True{} : Bool}; {==})))

def char.of(o: Cmp,+c: U32,+e: {U32.cmp(c,97) == o : Cmp}) -> O.Below(~Char,~char.rank,char.rank(Chr{c}),S.char.of(o,c)):
  match o:
    case LT{}:
      +ne : {U32.is_eq(c,97) == False{} : Bool} = (%Equal.sym(Cmp,U32.cmp(c,97),LT{},e) : {Cmp.is_eq(_) == False{} : Bool}; {==})
      (anchor(c,ne),lifted(0,c,U32.to_nat(c),{==},ne,S.u32(c),O.word(c)))
    case EQ{}: Unit{}
    case GT{}:
      +ne : {U32.is_eq(c,97) == False{} : Bool} = (%Equal.sym(Cmp,U32.cmp(c,97),GT{},e) : {Cmp.is_eq(_) == False{} : Bool}; {==})
      +d = U32.sub(c,97)
      lifted(97,c,U32.to_nat(d),diff(c,at.gt(c,e)),ne,S.u32(d),O.word(d))

def char(+c: Char) -> O.Below(~Char,~char.rank,char.rank(c),S.char(c)):
  Chr{+v} = c
  char.of(U32.cmp(v,97),v,{==})

def maybe.rank(~A: Data,~weight: A -> Nat,m: Maybe<&2,A>) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: 1n+weight(x)

def some(~A: Data,~weight: A -> Nat,+n: Nat,xs: List<&1,A>,h: O.Below(~A,~weight,n,xs)) ->
  O.Below(~Maybe<&2,A>,~maybe.rank(~A,~weight),1n+n,S.maybe.some(A,xs)):
  match xs:
    case Nil{}: Unit{}
    case x <> t:
      (small,rest) = h
      (small,some(~A,~weight,n,t,rest))

def maybe(~A: Data,~weight: A -> Nat,~shrink: A -> List<&1,A>,+value: Maybe<&2,A>,less: @x:A -> O.Below(~A,~weight,weight(x),shrink(x))) ->
  O.Below(~Maybe<&2,A>,~maybe.rank(~A,~weight),maybe.rank(~A,~weight,value),S.maybe(~A,~shrink,value)):
  match value:
    case None{}: Unit{}
    case Some{+x}: ({==},some(~A,~weight,weight(x),shrink(x),less(x)))
