import Base
import ./f64.bend as F
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-floor-narrow-proof.bend as Narrow
import ./decimal-fast-initial-window-proof.bend as Edge
import ./decimal-printer-read-route-proof.bend as Route
import ./decimal-render-fallback-proof.bend as Replay
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import bend-mathlib@0.8.0.0/nat.bend as N

def packed(f: F.Floor) -> F.W4:
  match f:
    case F.Floor{q,_}: q

def exact(f: F.Floor) -> Bool:
  match f:
    case F.Floor{_,e}: e

def low(+f: F.Floor) -> F.W2: F.Fast.low(packed(f))

type Taken<-cap: Nat,-d: Nat,-n: Nat,-lim: Nat,-f: F.Floor> is Type:
  Taken{rank: {W.rank(cap,low(f)) == Q.rank(packed(f),cap) : Nat},fit: N.lt(Q.rank(packed(f),cap),lim),
    edge: Edge.Edge<W.rank(cap,low(f)),d,n,exact(f)>}

def OnFloors(+base: Nat,+cap: Nat,+sign: Bool,+even: Bool,+near: Bool,+index: U32,+cell: Sc.Ratio,+d: Nat,+a: Nat,+b: Nat,+dc: Nat,+n: Nat,+lim: Nat,+wide: Nat) -> Type:
  @+l: F.Floor -> @+h: F.Floor -> @+c: F.Floor ->
  Taken<cap,d,a,lim,l> -> Taken<cap,d,b,lim,h> -> Taken<cap,dc,n,wide,c> ->
  Replay.Reader<base,sign,F.Fast.show.floors(near,even,index,l,h,c),even,cell>

def bind(+base: Nat,+cap: Nat,+sign: Bool,+even: Bool,+near: Bool,+index: U32,+cell: Sc.Ratio,+d: Nat,+a: Nat,+b: Nat,+dc: Nat,+n: Nat,+lim: Nat,+wide: Nat,
    +l: Maybe<&2,F.Floor>,+h: Maybe<&2,F.Floor>,+c: Maybe<&2,F.Floor>,
    lower: Narrow.Narrowed<cap,d,a,lim,l>,upper: Narrow.Narrowed<cap,d,b,lim,h>,mid: Narrow.Narrowed<cap,dc,n,wide,c>,
    success: OnFloors(base,cap,sign,even,near,index,cell,d,a,b,dc,n,lim,wide)) ->
    Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,l,h,c)):
  match lower upper mid:
    case Narrow.Missed{none} _ _:
      %Equal.sym(Maybe<&2,F.Floor>,l,None{},none) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,_,h,c))
      Unit{}
    case Narrow.Found{+lp,+le,lr,_,_,_} Narrow.Missed{none} _:
      %Equal.sym(Maybe<&2,F.Floor>,l,Some{F.Floor{lp,le}},lr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,_,h,c))
      %Equal.sym(Maybe<&2,F.Floor>,h,None{},none) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,Some{F.Floor{lp,le}},_,c))
      Unit{}
    case Narrow.Found{+lp,+le,lr,_,_,_} Narrow.Found{+hp,+he,hr,_,_,_} Narrow.Missed{none}:
      %Equal.sym(Maybe<&2,F.Floor>,l,Some{F.Floor{lp,le}},lr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,_,h,c))
      %Equal.sym(Maybe<&2,F.Floor>,h,Some{F.Floor{hp,he}},hr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,Some{F.Floor{lp,le}},_,c))
      %Equal.sym(Maybe<&2,F.Floor>,c,None{},none) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,Some{F.Floor{lp,le}},Some{F.Floor{hp,he}},_))
      Unit{}
    case Narrow.Found{+lp,+le,lr,lrank,lfit,ledge} Narrow.Found{+hp,+he,hr,hrank,hfit,hedge} Narrow.Found{+cp,+ce,cr,crank,cfit,cedge}:
      +lf : F.Floor = F.Floor{lp,le}
      +hf : F.Floor = F.Floor{hp,he}
      +cf : F.Floor = F.Floor{cp,ce}
      %Equal.sym(Maybe<&2,F.Floor>,l,Some{lf},lr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,_,h,c))
      %Equal.sym(Maybe<&2,F.Floor>,h,Some{hf},hr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,Some{lf},_,c))
      %Equal.sym(Maybe<&2,F.Floor>,c,Some{cf},cr) : Route.FastReader(base,sign,even,cell,Join.bind_floors(near,even,index,Some{lf},Some{hf},_))
      success(lf,hf,cf,Taken{lrank,lfit,ledge},Taken{hrank,hfit,hedge},Taken{crank,cfit,cedge})
