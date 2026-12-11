import Base
import bend-kit-int@0.2.0.0/int.bend as Int

# Flipping the sign bit maps signed order to unsigned order without changing distances.
def ordered(t: Int.I64) -> Word(64n):
  match t:
    case Int.I64{w}: Word.xor(64n,w,Int.Int.min(64n,True{}))

def tolerance(tol: U32) -> Word(64n):
  match tol:
    case U32{w}: Int.Int.ext(64n,32n,False{},w)

def outside(over: Bool, direction: Cmp) -> Cmp:
  match over:
    case True{}: direction
    case False{}: EQ{}

def compare(order: Cmp, +now: Word(64n), +sent: Word(64n), tol: Word(64n)) -> Cmp:
  match order:
    case LT{}:
      outside(Cmp.is_gt(Word.cmp(64n,Word.sub(64n,sent,now),tol)),LT{})
    case EQ{}: EQ{}
    case GT{}:
      outside(Cmp.is_gt(Word.cmp(64n,Word.sub(64n,now,sent),tol)),GT{})

# LT: timestamp is too new. GT: too old. EQ: inside the inclusive window.
def check(tol: U32, now: Int.I64, sent: Int.I64) -> Cmp:
  +x = ordered(now)
  +y = ordered(sent)
  compare(Word.cmp(64n,x,y),x,y,tolerance(tol))
