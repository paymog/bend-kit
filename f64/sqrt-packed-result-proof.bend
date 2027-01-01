import Base
import ./f64.bend as F
import ./sqrt-round-model.bend as Model
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-binade-proof.bend as Edge
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-packed-cell-proof.bend as Cell
import ./mul-round-model.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Bits
import ./decimal-reader-repack-proof.bend as Sign
import ./decimal-print-interval-proof.bend as End
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Strict
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower_binade(lo: Nat,+n: Nat,pos: N.lt(0n,lo),floor: N.le(Root.square(Nat.double(lo)),n)) -> N.lt(Edge.lower(lo),Root.quad(n)):
  match lo:
    case 0n: Empty.absurd(N.lt(Edge.lower(0n),Root.quad(n)),N.lt_irrefl(0n)(pos))
    case 1n+p: Edge.lower_edge(p,n,floor)

def uniform(g: Bool,m: Nat,+n: Nat,+q: Nat,+r: Nat,positive: N.lt(0n,m),split: {q == Mid.guarded(g,m) : Nat},
    ledger: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q))) -> Mid.Uniform<n,Mid.choose(g,r,m)>:
  match m:
    case 0n: Empty.absurd(Mid.Uniform<n,Mid.choose(g,r,0n)>,N.lt_irrefl(0n)(positive))
    case 1n+p: Mid.uniform(g,p,n,q,r,split,ledger,fit)

def lower_cast(+m: Nat,+b: Nat,+x: Nat,+even: Bool,+sh: Bool,+pm: Nat,+pb: Nat,+pe: Bool,+edge: Bool,
    me: {pm == m : Nat},be: {pb == b : Nat},ee: {pe == even : Bool},sh_e: {edge == sh : Bool},p: Model.lower(sh,m,L.pow2(Nat.double(b)),x,even)) ->
    Model.lower(edge,pm,L.pow2(Nat.double(pb)),x,pe):
  %Equal.sym(Bool,edge,sh,sh_e) : Model.lower(_,pm,L.pow2(Nat.double(pb)),x,pe)
  %Equal.sym(Nat,pm,m,me) : Model.lower(sh,_,L.pow2(Nat.double(pb)),x,pe)
  %Equal.sym(Nat,pb,b,be) : Model.lower(sh,m,L.pow2(Nat.double(_)),x,pe)
  %Equal.sym(Bool,pe,even,ee) : Model.lower(sh,m,L.pow2(Nat.double(b)),x,_)
  p

def upper_cast(+m: Nat,+b: Nat,+x: Nat,+even: Bool,+pm: Nat,+pb: Nat,+pe: Bool,me: {pm == m : Nat},be: {pb == b : Nat},ee: {pe == even : Bool},
    p: {End.below(even,x,Nat.mul(Mid.mid(m),L.pow2(Nat.double(b)))) == True{} : Bool}) ->
    {End.below(pe,x,Nat.mul(Mid.mid(pm),L.pow2(Nat.double(pb)))) == True{} : Bool}:
  %Equal.sym(Bool,pe,even,ee) : {End.below(_,x,Nat.mul(Mid.mid(pm),L.pow2(Nat.double(pb)))) == True{} : Bool}
  %Equal.sym(Nat,pm,m,me) : {End.below(even,x,Nat.mul(Mid.mid(_),L.pow2(Nat.double(pb)))) == True{} : Bool}
  %Equal.sym(Nat,pb,b,be) : {End.below(even,x,Nat.mul(Mid.mid(m),L.pow2(Nat.double(_)))) == True{} : Bool}
  p

def exact(+base: Nat,+x: Nat,+h: U32,+l: U32,+m: Nat,+b: Nat,+even: Bool,+edge: Bool,
    sign: {Sign.sign(h) == 0 : U32},+be: {U32.to_nat(Fields.biased(h)) == b : Nat},+sig: {Packed.mantissa(base,h,l) == m : Nat},
    +parity: {Bits.parity(l) == even : Bool},ee: {Packed.empty_fraction(h,l) == edge : Bool},lo: N.lt(1n,b),hi: N.lt(b,U32.to_nat(2047)),
    low: Model.lower(edge,m,L.pow2(Nat.double(b)),x,even),
    high: {End.below(even,x,Nat.mul(Mid.mid(m),L.pow2(Nat.double(b)))) == True{} : Bool}) -> Model.Positive(base,x,F.F64{h,l}):
  +e = U32.to_nat(Fields.biased(h))
  +pm = Packed.mantissa(base,h,l)
  +pe = Bits.parity(l)
  +f = Packed.empty_fraction(h,l)
  (sign,Strict.lt_right_at(1n,b,e,Equal.sym(Nat,e,b,be),lo),Mid.lt_left(e,b,U32.to_nat(2047),be,hi),
    lower_cast(m,b,x,even,edge,pm,e,pe,f,sig,be,parity,ee,low),upper_cast(m,b,x,even,pm,e,pe,sig,be,parity,high))
