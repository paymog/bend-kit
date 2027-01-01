import Base
import ./shrink.bend as S
import ./shrink-order-proof.bend as O
import ./shrink-list-proof.bend as Lists
import ./shrink-scalar-proof.bend as Scalar

def rank(s: String) -> Nat:
  Lists.rank(~Char,~Scalar.char.rank,String.to_list(s))

def readback(+xs: List<&2,Char>) -> {String.to_list(String.from_list(xs)) == xs : List<&2,Char>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      Equal.cong(List<&2,Char>,List<&2,Char>,r => h <> r,String.to_list(String.from_list(t)),t,readback(t))

def lifted(+bound: Nat,xs: List<&1,List<&2,Char>>,h: O.Below(~List<&2,Char>,~Lists.rank(~Char,~Scalar.char.rank),bound,xs)) ->
  O.Below(~String,~rank,bound,S.string.of(xs)):
  match xs:
    case Nil{}: Unit{}
    case +x <> t:
      (small,rest) = h
      ((%Equal.sym(List<&2,Char>,String.to_list(String.from_list(x)),x,readback(x)) :
          {Nat.is_lt(Lists.rank(~Char,~Scalar.char.rank,_),bound) == True{} : Bool}; small),
       lifted(bound,t,rest))

def elements(+xs: List<&2,Char>) -> Lists.ElementOrder(~Char,~Scalar.char.rank,~S.char,xs):
  match xs:
    case Nil{}: Unit{}
    case +h <> t: (Scalar.char(h),elements(t))

def run(+s: String) -> O.Below(~String,~rank,rank(s),S.string(s)):
  +xs = String.to_list(s)
  lifted(rank(s),S.list(~Char,~S.char,xs),Lists.run(~Char,~Scalar.char.rank,~S.char,xs,elements(xs)))
