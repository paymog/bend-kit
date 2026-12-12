import Base
import ./bits.bend as B

def symbols(xs: List<&2, B.Code>, +acc: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match xs:
    case Nil{}: List.reverse(&2, Maybe<&2, U32>, acc)
    case Con{B.Code{+sym, len}, tail}: symbols(tail, Some{sym} <> acc)

def FitsCodes(xs: List<&2, B.Code>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{B.Code{+sym, len}, tail}: {U32.and(sym, B.mask(27)) == sym : U32} & FitsCodes(tail)
