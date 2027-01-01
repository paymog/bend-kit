import Base
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./decode-wire-line-proof.bend as Line

def Framed(xs: List<&2,V.V>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{V.Simple{b},t}: Line.NoCR(W.content(b)) & Framed(t)
    case Con{V.Error{b},t}: Line.NoCR(W.content(b)) & Framed(t)
    case Con{V.Double{b},t}: Line.NoCR(W.content(b)) & Framed(t)
    case Con{V.BigNum{b},t}: Line.NoCR(W.content(b)) & Framed(t)
    case Con{V.Verbatim{fmt,b},t}: {W.size(fmt) == 3 : U32} & Framed(t)
    case Con{V.Arr{xs},t}: Framed(xs) & Framed(t)
    case Con{V.Dict{xs},t}: {U32.and(W.count(xs),1) == 0 : U32} & Framed(xs) & Framed(t)
    case Con{V.Set{xs},t}: Framed(xs) & Framed(t)
    case Con{V.Attr{xs},t}: {U32.and(W.count(xs),1) == 1 : U32} & Framed(xs) & Framed(t)
    case Con{V.Push{xs},t}: Framed(xs) & Framed(t)
    case Con{v,t}: Framed(t)
