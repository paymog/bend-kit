import Base
import ./f64.bend as F

def zero(negative: Bool) ->
    {F.F64.read(F.F64.show(F.F64.zero.sign(F.u01(negative)))) == Some{F.F64.zero.sign(F.u01(negative))} : Maybe<&2,F.F64>}:
  match negative:
    case False{}: {==}
    case True{}: {==}

def infinity(negative: Bool) ->
    {F.F64.read(F.F64.show(F.F64.inf.sign(F.u01(negative)))) == Some{F.F64.inf.sign(F.u01(negative))} : Maybe<&2,F.F64>}:
  match negative:
    case False{}: {==}
    case True{}: {==}
