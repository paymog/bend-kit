import Base
import ./f64.bend as F
import ./powers.bend as P

def extend(+w: U32,t: List<&2,U32>) -> List<&2,U32>:
  Con{U32.and(w,65535),Con{U32.shrn(w,16n),t}}

def endpoint(p: P.Power,t: U32) -> List<&2,U32>:
  match p:
    case P.Power{a,b,c,d,e,exact}:
      Con{U32.and(t,65535),extend(d,extend(c,extend(b,extend(a,Nil{}))))}

def exp(p: P.Power) -> U32:
  match p:
    case P.Power{a,b,c,d,e,exact}: e

def exact(p: P.Power) -> Bool:
  match p:
    case P.Power{a,b,c,d,e,exact}: exact

# Word.mul adds once per set bit of its first operand. The scale is 8, 10 or 16.
def product(a: List<&2,U32>,+m: U32,+c: U32) -> List<&2,U32>:
  match a:
    case Nil{}: F.Big.lone(U32.is_zero(c),c)
    case Con{x,xs}:
      +t = U32.add(U32.mul(m,x),c)
      Con{U32.and(t,65535),product(xs,m,U32.shrn(t,16n))}

def scaled(a: List<&2,U32>,m: U32) -> List<&2,U32>:
  F.Big.norm(product(a,m,0))

def le(a: List<&2,U32>,m: U32,b: List<&2,U32>,n: U32) -> Bool:
  Cmp.is_le(F.Big.cmp(scaled(a,m),scaled(b,n)))

def shift_ok(+before: P.Power,+after: P.Power,+step: U32) -> Bool:
  Bool.and(U32.is_eq(U32.add(exp(before),step),exp(after)),Bool.and(U32.is_le(exp(before),4096),U32.is_le(step,4)))

def leading(p: P.Power) -> Bool:
  match p:
    case P.Power{a,b,c,d,e,exact}: U32.is_ge(a,2147483648)

def bits_ok(+p: P.Power,+lo: U32,+hi: U32) -> Bool:
  +l = U32.is_zero(U32.and(lo,65535))
  +h = U32.is_zero(U32.and(hi,65535))
  Bool.pick(Bool,exact(p),Bool.and(l,h),Bool.not(l))

def tail_ok(+p: P.Power,+lo: U32,+hi: U32) -> Bool:
  Bool.and(leading(p),bits_ok(p,lo,hi))

def up(+before: P.Power,+l0: U32,+h0: U32,+after: P.Power,+l1: U32,+h1: U32,+k: U32) -> Bool:
  +m = U32.shln(1,U32.to_nat(k))
  Bool.and(shift_ok(before,after,k),Bool.and(tail_ok(after,l1,h1),
    Bool.and(le(endpoint(after,l1),m,endpoint(before,l0),10),le(endpoint(before,h0),10,endpoint(after,h1),m))))

def down(+before: P.Power,+l0: U32,+h0: U32,+after: P.Power,+l1: U32,+h1: U32,+k: U32) -> Bool:
  +m = U32.shln(1,U32.to_nat(k))
  Bool.and(shift_ok(after,before,k),Bool.and(tail_ok(after,l1,h1),
    Bool.and(le(endpoint(after,l1),10,endpoint(before,l0),m),le(endpoint(before,h0),m,endpoint(after,h1),10))))
