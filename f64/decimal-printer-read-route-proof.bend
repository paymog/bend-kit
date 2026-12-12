import Base
import ./f64.bend as F
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-render-fallback-proof.bend as Read

def FastReader(+base: Nat,+sign: Bool,+even: Bool,+cell: Sc.Ratio,fast: Maybe<&2,String>) -> Type:
  match fast:
    case None{}: Unit
    case Some{text}: Read.Reader<base,sign,text,even,cell>

def pick(fast: Maybe<&2,String>,+base: Nat,+sign: Bool,+even: Bool,+cell: Sc.Ratio,+ex: U32,+mh: U32,+lo: U32,
    fallback: Read.Reader<base,sign,F.Sh.finite(ex,mh,lo),even,cell>,success: FastReader(base,sign,even,cell,fast)) ->
    Read.Reader<base,sign,F.Sh.finite.pick(fast,ex,mh,lo),even,cell>:
  match fast:
    case None{}: fallback
    case Some{text}: success

def finite(+base: Nat,+sign: Bool,+even: Bool,+cell: Sc.Ratio,+ex: U32,+mh: U32,+lo: U32,
    fallback: Read.Reader<base,sign,F.Sh.finite(ex,mh,lo),even,cell>,success: FastReader(base,sign,even,cell,F.Fast.show(ex,mh,lo))) ->
    Read.Reader<base,sign,F.Sh.finite.pick(F.Fast.show(ex,mh,lo),ex,mh,lo),even,cell>:
  pick(F.Fast.show(ex,mh,lo),base,sign,even,cell,ex,mh,lo,fallback,success)
