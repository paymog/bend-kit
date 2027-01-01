import Base
import ./text.bend as T
import ./myers-candidate-hit-proof.bend as Hit
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Ch
import ./myers-meeting-gate-proof.bend as Gate
import ./myers-index-probe-proof.bend as Width
import ./myers-opposite-count-proof.bend as Opp
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-overlap-read-proof.bend as Read
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-sweep-room-proof.bend as Room
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import bend-mathlib@0.8.0.0/nat.bend as N

def Counts(+rev: Bool,+g: T.Geo,+r: U32,+d: Nat,+i: Nat) -> Data:
  Opp.Opposite<Slot.radius(rev,r),Opp.opposite(g,Room.diag(d,i))>

def decode(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+p: T.Pt,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,+fit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),+sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},
  valid: Read.Hit<ys,g,r,Room.diag(d,i),rev,Meet.end(left,right,seed,g,rev,d,i),Hit.start(left,right,seed,rev,g,d,i),p>) -> Counts(rev,g,r,d,i):
  Meet.Space{Win.SlicePair{_,_,+pow,_},_,_,+wide} = geom
  Read.Hit{on,_,_} = valid
  +u = U32.to_nat(r)
  +off = U32.to_nat(T.geo.off(g))
  +ep = Diag.radius(r,d,i,cap,sum,pow,(%sum : N.lt(_,cap); Meet.bound(u,off,cap,fit,wide)))
  Opp.unpack(g,rev,r,Room.diag(d,i),cap,pow,on,Gate.same_radius(r,U32.from_nat(d),U32.from_nat(i),ep),Hit.room(u,off,cap,fit,wide))


type OppRow<-left: Ch.Chars(),-right: Ch.Chars(),-seed: Char,-g: T.Geo,-rev: Bool,-r: U32,-ys: C.Words(),-cap: Nat> is Data:
  OppRow{base: Nat,center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(Slot.radius(rev,r))) : Nat},
    edge: N.lt(Nat.add(Nat.add(base,U32.to_nat(Slot.radius(rev,r))),U32.to_nat(Slot.radius(rev,r))),cap),
    fits: N.le(U32.to_nat(Slot.radius(rev,r)),U32.to_nat(T.geo.off(g))),
    row: Hit.Entries(left,right,seed,Bool.not(rev),g,ys,base,U32.to_nat(Slot.radius(rev,r)))}

type Crossing<-left: Ch.Chars(),-right: Ch.Chars(),-a: Ch.Chars(),-b: Ch.Chars(),-seed: Char,-g: T.Geo,-rev: Bool,-r: U32,-d: Nat,-i: Nat,-p: T.Pt> is Data:
  Crossing{e: Nat,j: Nat,round: {U32.to_nat(Slot.radius(rev,r)) == Nat.add(e,j) : Nat},
    balance: {Nat.add(Nat.add(d,e),Width.width(b)) == Nat.add(Nat.add(i,j),Width.width(a)) : Nat},
    cover: N.le(Width.width(a),Nat.add(Meet.old_end(a,b,rev,d,i),Meet.old_end(a,b,Bool.not(rev),e,j))),
    point: {T.at.point(rev,g,Room.diag(d,i),Meet.end(left,right,seed,g,rev,d,i),Hit.start(left,right,seed,rev,g,d,i)) == Some{p} : Maybe<&2,T.Pt>},
    front: Hit.Counts<U32.to_nat(r),d,i,U32.to_nat(T.geo.off(g))>,back: Hit.Counts<U32.to_nat(Slot.radius(rev,r)),e,j,U32.to_nat(T.geo.off(g))>}

def certify(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+p: T.Pt,+cap: Nat,+e: Nat,+j: Nat,
  +geom: Meet.Space<g,left,right,a,b,cap>,+opp: {U32.to_nat(Slot.radius(rev,r)) == Nat.add(e,j) : Nat},
  +diag: {Opp.opposite(g,Room.diag(d,i)) == Room.diag(e,j) : U32},
  +front: Hit.Counts<U32.to_nat(r),d,i,U32.to_nat(T.geo.off(g))>,+back: Hit.Counts<U32.to_nat(Slot.radius(rev,r)),e,j,U32.to_nat(T.geo.off(g))>,
  row: OppRow<left,right,seed,g,rev,r,ys,cap>,valid: Read.Hit<ys,g,r,Room.diag(d,i),rev,Meet.end(left,right,seed,g,rev,d,i),Hit.start(left,right,seed,rev,g,d,i),p>) ->
  Crossing<left,right,a,b,seed,g,rev,r,d,i,p>:
  Meet.Space{Win.SlicePair{_,_,pow,_},_,_,_} = geom
  Hit.Counts{+hd,+hi,_,_} = front
  Hit.Counts{+he,+hj,_,_} = back
  OppRow{base,center,edge,_,rows} = row
  Read.Hit{_,cover,pt} = valid
  +n = T.geo.n(g)
  +x = Meet.end(left,right,seed,g,rev,d,i)
  +y = Meet.end(left,right,seed,g,Bool.not(rev),e,j)
  +u = Meet.old_end(a,b,rev,d,i)
  +v = Meet.old_end(a,b,Bool.not(rev),e,j)
  +at = Hit.ready(left,right,seed,rev,g,r,base,ys,d,i,e,j,cap,pow,opp,diag,center,edge,rows)
  +cov : N.le(Width.width(a),Nat.add(u,v)) = (
    %Meet.coverage(g,left,right,a,b,seed,cap,rev,d,i,e,j,geom,hd,hi,he,hj) : {_ == True{} : Bool};
    %at : {U32.is_le(n,U32.add(x,_)) == True{} : Bool}; cover)
  Crossing{e,j,opp,Meet.to_natural_diag(g,left,right,a,b,cap,d,i,e,j,geom,hd,hi,he,hj,diag),cov,pt,front,back}

def decode_cross(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+p: T.Pt,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,fit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},
  +row: OppRow<left,right,seed,g,rev,r,ys,cap>,
  valid: Read.Hit<ys,g,r,Room.diag(d,i),rev,Meet.end(left,right,seed,g,rev,d,i),Hit.start(left,right,seed,rev,g,d,i),p>,
  counts: Counts(rev,g,r,d,i)) -> Crossing<left,right,a,b,seed,g,rev,r,d,i,p>:
  OppRow{_,_,_,fit2,_} = row
  Opp.Counts{+e,+j,+es,diag} = counts
  +off = U32.to_nat(T.geo.off(g))
  certify(left,right,a,b,seed,g,rev,r,ys,d,i,p,cap,e,j,geom,es,diag,
    Hit.bounds(U32.to_nat(r),d,i,off,sum,fit),Hit.bounds(U32.to_nat(Slot.radius(rev,r)),e,j,off,es,fit2),row,valid)

def cross(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+p: T.Pt,+cap: Nat,
  +geom: Meet.Space<g,left,right,a,b,cap>,+fit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),+sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},
  row: OppRow<left,right,seed,g,rev,r,ys,cap>,
  h: {Hit.point(left,right,seed,rev,g,r,ys,d,i) == Some{p} : Maybe<&2,T.Pt>}) -> Crossing<left,right,a,b,seed,g,rev,r,d,i,p>:
  +valid = Read.found(ys,g,r,Room.diag(d,i),rev,Meet.end(left,right,seed,g,rev,d,i),Hit.start(left,right,seed,rev,g,d,i),p,h)
  decode_cross(left,right,a,b,seed,g,rev,r,ys,d,i,p,cap,geom,fit,sum,row,valid,decode(left,right,a,b,seed,g,rev,r,ys,d,i,p,cap,geom,fit,sum,valid))
