import Base
import ./decimal-positive-cut-proof.bend as Pow
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def max_pick(a: U32,b: U32) -> {U32.max(a,b) == Bool.pick(U32,U32.is_lt(a,b),b,a) : U32}:
  match a b:
    case U32{+x} U32{+y}: {==}

def not_ge(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def plus(+x: U32,+at: U32) -> Nat: U32.to_nat(U32.sub(x,U32.min(x,at)))
def minus(+x: U32,+at: U32) -> Nat: U32.to_nat(U32.sub(at,U32.min(x,at)))
def digits(+x: U32,+at: U32) -> Nat: U32.to_nat(U32.sub(U32.max(x,at),U32.min(x,at)))

type Offset<-x: U32,-at: U32,-dir: Bool> is Data:
  Offset{split: {Nat.add(plus(x,at),U32.to_nat(at)) == Nat.add(minus(x,at),U32.to_nat(x)) : Nat},
    p: {plus(x,at) == Bool.pick(Nat,dir,digits(x,at),0n) : Nat},n: {minus(x,at) == Bool.pick(Nat,dir,0n,digits(x,at)) : Nat}}

def le(+x: U32,+y: U32,condition: {U32.is_lt(x,y) == True{} : Bool}) -> N.le(U32.to_nat(x),U32.to_nat(y)):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  N.le_of_lt(a,b,(%L.u32_is_lt_nat(x,y) : {_ == True{} : Bool}; condition))

def reverse_le(+x: U32,+y: U32,condition: {U32.is_lt(x,y) == False{} : Bool}) -> N.le(U32.to_nat(y),U32.to_nat(x)):
  N.le_of_not_lt(U32.to_nat(x),U32.to_nat(y),(%L.u32_is_lt_nat(x,y) : {_ == False{} : Bool}; condition))

def difference(+x: U32,+y: U32,+room: N.le(U32.to_nat(y),U32.to_nat(x))) -> {Nat.add(U32.to_nat(U32.sub(x,y)),U32.to_nat(y)) == U32.to_nat(x) : Nat}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  %Equal.sym(Nat,U32.to_nat(U32.sub(x,y)),Nat.sub(a,b),L.u32_sub_nat(x,y,room)) : {Nat.add(_,b) == a : Nat}
  N.sub_add_cancel(a,b,room)

def zero_rank(+x: U32) -> {U32.to_nat(U32.sub(x,x)) == 0n : Nat}:
  +a = U32.to_nat(x)
  Equal.trans(Nat,U32.to_nat(U32.sub(x,x)),Nat.sub(a,a),0n,L.u32_sub_nat(x,x,N.le_refl(a)),N.sub_self(a))

def known(lo: Bool,+x: U32,+at: U32,+mi: U32,+ma: U32,
    below: {U32.is_lt(x,at) == lo : Bool},mi_eq: {mi == Bool.pick(U32,lo,x,at) : U32},ma_eq: {ma == Bool.pick(U32,lo,at,x) : U32}) ->
    {Nat.add(U32.to_nat(U32.sub(x,mi)),U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,mi)),U32.to_nat(x)) : Nat} &
    {U32.to_nat(U32.sub(x,mi)) == Bool.pick(Nat,Bool.not(lo),U32.to_nat(U32.sub(ma,mi)),0n) : Nat} &
    {U32.to_nat(U32.sub(at,mi)) == Bool.pick(Nat,Bool.not(lo),0n,U32.to_nat(U32.sub(ma,mi))) : Nat}:
  match lo:
    case False{}:
      %Equal.sym(U32,mi,at,mi_eq) :
        {Nat.add(U32.to_nat(U32.sub(x,_)),U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,_)),U32.to_nat(x)) : Nat} &
        {U32.to_nat(U32.sub(x,_)) == U32.to_nat(U32.sub(ma,_)) : Nat} & {U32.to_nat(U32.sub(at,_)) == 0n : Nat}
      %Equal.sym(U32,ma,x,ma_eq) :
        {Nat.add(U32.to_nat(U32.sub(x,at)),U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,at)),U32.to_nat(x)) : Nat} &
        {U32.to_nat(U32.sub(x,at)) == U32.to_nat(U32.sub(_,at)) : Nat} & {U32.to_nat(U32.sub(at,at)) == 0n : Nat}
      ((%Equal.sym(Nat,U32.to_nat(U32.sub(at,at)),0n,zero_rank(at)) : {Nat.add(U32.to_nat(U32.sub(x,at)),U32.to_nat(at)) == Nat.add(_,U32.to_nat(x)) : Nat}; difference(x,at,reverse_le(x,at,below))),{==},zero_rank(at))
    case True{}:
      %Equal.sym(U32,mi,x,mi_eq) :
        {Nat.add(U32.to_nat(U32.sub(x,_)),U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,_)),U32.to_nat(x)) : Nat} &
        {U32.to_nat(U32.sub(x,_)) == 0n : Nat} & {U32.to_nat(U32.sub(at,_)) == U32.to_nat(U32.sub(ma,_)) : Nat}
      %Equal.sym(U32,ma,at,ma_eq) :
        {Nat.add(U32.to_nat(U32.sub(x,x)),U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,x)),U32.to_nat(x)) : Nat} &
        {U32.to_nat(U32.sub(x,x)) == 0n : Nat} & {U32.to_nat(U32.sub(at,x)) == U32.to_nat(U32.sub(_,x)) : Nat}
      ((%Equal.sym(Nat,U32.to_nat(U32.sub(x,x)),0n,zero_rank(x)) : {Nat.add(_,U32.to_nat(at)) == Nat.add(U32.to_nat(U32.sub(at,x)),U32.to_nat(x)) : Nat};
        Equal.sym(Nat,Nat.add(U32.to_nat(U32.sub(at,x)),U32.to_nat(x)),U32.to_nat(at),difference(at,x,le(x,at,below)))),zero_rank(x),{==})

def build(+x: U32,+at: U32,+dir: Bool,
    proof: {Nat.add(plus(x,at),U32.to_nat(at)) == Nat.add(minus(x,at),U32.to_nat(x)) : Nat} &
    {plus(x,at) == Bool.pick(Nat,dir,digits(x,at),0n) : Nat} & {minus(x,at) == Bool.pick(Nat,dir,0n,digits(x,at)) : Nat}) -> Offset<x,at,dir>:
  (e,p,n) = proof
  Offset{e,p,n}

def exact(+x: U32,+at: U32) -> Offset<x,at,U32.is_ge(x,at)>:
  %Equal.sym(Bool,U32.is_ge(x,at),Bool.not(U32.is_lt(x,at)),not_ge(U32.cmp(x,at))) : Offset<x,at,_>
  build(x,at,Bool.not(U32.is_lt(x,at)),known(U32.is_lt(x,at),x,at,U32.min(x,at),U32.max(x,at),{==},Pow.min_pick(x,at),max_pick(x,at)))
