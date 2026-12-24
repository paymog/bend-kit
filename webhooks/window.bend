import Base
import bend-kit-int@0.3.0.0/int.bend as Int

# Flipping the sign bit maps signed order to unsigned order without changing distances.
def ordered(t: Int.I64) -> Int.W64:
  match t:
    case Int.I64{w}: Int.W64.xor(w,Int.W64.min(True{}))

def outside(over: Bool, direction: Cmp) -> Cmp:
  match over:
    case True{}: direction
    case False{}: EQ{}

def compare(order: Cmp, +now: Int.W64, +sent: Int.W64, tol: Int.W64) -> Cmp:
  match order:
    case LT{}:
      outside(Cmp.is_gt(Int.W64.ucmp(Int.W64.sub(sent,now),tol)),LT{})
    case EQ{}: EQ{}
    case GT{}:
      outside(Cmp.is_gt(Int.W64.ucmp(Int.W64.sub(now,sent),tol)),GT{})

# LT: timestamp is too new. GT: too old. EQ: inside the inclusive window.
def check(tol: U32, now: Int.I64, sent: Int.I64) -> Cmp:
  +x = ordered(now)
  +y = ordered(sent)
  compare(Int.W64.ucmp(x,y),x,y,Int.W64{0,tol})
