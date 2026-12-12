import Base
import ./indel-model-proof.bend as Indel
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Chars
import ./myers-frontier-cell-proof.bend as Cell
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-index-probe-proof.bend as I
import ./myers-meeting-gate-proof.bend as Gate
import ./myers-meeting-candidate-proof.bend as Candidate
import ./myers-opposite-count-proof.bend as Opp
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-overlap-read-proof.bend as Read
import ./myers-probe-window-proof.bend as W
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-row-seed-proof.bend as Seed
import ./myers-diagonal-proof.bend as D
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-row-proof.bend as Row
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import ./myers-scan-meet-proof.bend as Hit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Enabled(rev: Bool,+r: U32) -> Data:
  match rev:
    case False{}: {U32.is_ne(r,0) == True{} : Bool}
    case True{}: Unit

def gate(rev: Bool,+g: T.Geo,+r: U32,+d: U32,+i: U32,+e: U32,+j: U32,+cap: Nat,
  main: {r == U32.add(d,i) : U32},opp: {Slot.radius(rev,r) == U32.add(e,j) : U32},diag: {Opp.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32},
  pow: {cap == L.pow2(32n) : Nat},le: N.le(U32.to_nat(j),U32.to_nat(Slot.radius(rev,r))),
  fit: N.lt(Meet.mass(U32.to_nat(Slot.radius(rev,r))),cap),valid: Enabled(rev,r)) -> {C.on(rev,g,r,U32.sub(d,i)) == True{} : Bool}:
  match rev:
    case False{}: Gate.odd(g,r,d,i,e,j,cap,main,opp,diag,pow,valid,le,fit)
    case True{}: Gate.even(g,r,d,i,e,j,cap,main,opp,diag,pow,le,fit)

def point(+left: Chars.Chars(),+right: Chars.Chars(),+seed: Char,+rev: Bool,+g: T.Geo,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat) -> Maybe<&2,T.Pt>:
  Scan.point(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},rev,g,r,ys,d,i)

def start(+left: Chars.Chars(),+right: Chars.Chars(),+seed: Char,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat) -> U32:
  Cell.start(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},rev,g,d,i)

def Entries(+left: Chars.Chars(),+right: Chars.Chars(),+seed: Char,+rev: Bool,+g: T.Geo,+xs: C.Words(),+base: Nat,+r: Nat) -> Data:
  Row.Entries(xs,base,1n+r,j => Seed.value(~D.Env<W.Reads>,~D.probe(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at),D.Env{W.Reads{left,right,seed},rev,g},U32.to_nat(T.geo.n(g)),r,j))

def ready(+left: Chars.Chars(),+right: Chars.Chars(),+seed: Char,+rev: Bool,+g: T.Geo,+r: U32,+base: Nat,+ys: C.Words(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},+sum: {U32.to_nat(Slot.radius(rev,r)) == Nat.add(e,j) : Nat},+align: {Opp.opposite(g,Room.diag(d,i)) == Room.diag(e,j) : U32},
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(Slot.radius(rev,r))) : Nat},
  edge: N.lt(Nat.add(Nat.add(base,U32.to_nat(Slot.radius(rev,r))),U32.to_nat(Slot.radius(rev,r))),cap),
  row: Entries(left,right,seed,Bool.not(rev),g,ys,base,U32.to_nat(Slot.radius(rev,r)))) ->
  {C.read(ys,C.opposite(g,Room.diag(d,i))) == Meet.end(left,right,seed,g,Bool.not(rev),e,j) : U32}:
  Read.value(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},Bool.not(rev),g,U32.to_nat(Slot.radius(rev,r)),base,e,j,Room.diag(d,i),ys,cap,align,sum,pow,center,edge,row)

def accepted(+left: Chars.Chars(),+right: Chars.Chars(),+a: Chars.Chars(),+b: Chars.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,hd: N.le(d,U32.to_nat(T.geo.off(g))),hi: N.le(i,U32.to_nat(T.geo.off(g))),he: N.le(e,U32.to_nat(T.geo.off(g))),hj: N.le(j,U32.to_nat(T.geo.off(g))),
  on: {C.on(rev,g,r,Room.diag(d,i)) == True{} : Bool},
  read: {C.read(ys,C.opposite(g,Room.diag(d,i))) == Meet.end(left,right,seed,g,Bool.not(rev),e,j) : U32},
  cover: N.le(I.width(a),Nat.add(Meet.old_end(a,b,rev,d,i),Meet.old_end(a,b,Bool.not(rev),e,j)))) ->
  {point(left,right,seed,rev,g,r,ys,d,i) == Some{Hit.expects(rev,g,Room.diag(d,i),Meet.end(left,right,seed,g,rev,d,i),start(left,right,seed,rev,g,d,i))} : Maybe<&2,T.Pt>}:
  +x = Meet.end(left,right,seed,g,rev,d,i)
  +y = Meet.end(left,right,seed,g,Bool.not(rev),e,j)
  +k = Room.diag(d,i)
  +u = Meet.old_end(a,b,rev,d,i)
  +v = Meet.old_end(a,b,Bool.not(rev),e,j)
  +ok = U32.is_le(T.geo.n(g),U32.add(x,C.read(ys,C.opposite(g,k))))
  +h : {ok == True{} : Bool} = (
    %Equal.sym(U32,C.read(ys,C.opposite(g,k)),y,read) : {U32.is_le(T.geo.n(g),U32.add(x,_)) == True{} : Bool};
    %Equal.sym(Bool,U32.is_le(T.geo.n(g),U32.add(x,y)),Nat.is_le(I.width(a),Nat.add(u,v)),Meet.coverage(g,left,right,a,b,seed,cap,rev,d,i,e,j,geom,hd,hi,he,hj)) : {_ == True{} : Bool}; cover)
  %Equal.sym(Bool,C.on(rev,g,r,k),True{},on) : {Bool.pick(Maybe<&2,T.Pt>,_,T.at.overlap(ok,rev,g,k,x,start(left,right,seed,rev,g,d,i)),None{}) == Some{Hit.expects(rev,g,k,x,start(left,right,seed,rev,g,d,i))} : Maybe<&2,T.Pt>}
  %Equal.sym(Bool,ok,True{},h) : {T.at.overlap(_,rev,g,k,x,start(left,right,seed,rev,g,d,i)) == Some{Hit.expects(rev,g,k,x,start(left,right,seed,rev,g,d,i))} : Maybe<&2,T.Pt>}
  Hit.accepted(rev,g,k,x,start(left,right,seed,rev,g,d,i))

type Counts<-r: Nat,-d: Nat,-i: Nat,-off: Nat> is Data:
  Counts{old: N.le(d,off),new: N.le(i,off),old_round: N.le(d,r),new_round: N.le(i,r)}

def bounds(+r: Nat,+d: Nat,+i: Nat,+off: Nat,+sum: {r == Nat.add(d,i) : Nat},+fit: N.le(r,off)) -> Counts<r,d,i,off>:
  +x : N.le(d,r) = (%Equal.sym(Nat,r,Nat.add(d,i),sum) : N.le(d,_); N.le_add_right(d,i))
  +y : N.le(i,r) = (%Equal.sym(Nat,r,Nat.add(d,i),sum) : N.le(i,_); N.le_add_left(i,d))
  Counts{N.le_trans(d,r,off,x,fit),N.le_trans(i,r,off,y,fit),x,y}

def room(+x: Nat,+off: Nat,+cap: Nat,+h: N.le(x,off),wide: N.lt(Meet.mass(Meet.mass(off)),cap)) -> N.lt(Meet.mass(x),cap):
  +top = Meet.mass(off)
  N.lt_of_le_of_lt(Meet.mass(x),Meet.mass(top),cap,N.le_trans(Meet.mass(x),top,Meet.mass(top),N.add_le_add(x,x,off,off,h,h),N.le_add_right(top,top)),wide)

def refute_cell(+left: Chars.Chars(),+right: Chars.Chars(),+a: Chars.Chars(),+b: Chars.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+base: Nat,+cap: Nat,
  +geom: Meet.Space<g,left,right,a,b,cap>,+main: {U32.to_nat(r) == Nat.add(d,i) : Nat},+opp: {U32.to_nat(Slot.radius(rev,r)) == Nat.add(e,j) : Nat},
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(Slot.radius(rev,r))) : Nat},
  edge: N.lt(Nat.add(Nat.add(base,U32.to_nat(Slot.radius(rev,r))),U32.to_nat(Slot.radius(rev,r))),cap),
  valid: Enabled(rev,r),+pfit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),+qfit: N.le(U32.to_nat(Slot.radius(rev,r)),U32.to_nat(T.geo.off(g))),
  +front: Counts<U32.to_nat(r),d,i,U32.to_nat(T.geo.off(g))>,+back: Counts<U32.to_nat(Slot.radius(rev,r)),e,j,U32.to_nat(T.geo.off(g))>,
  align: {Nat.add(Nat.add(d,e),I.width(b)) == Nat.add(Nat.add(i,j),I.width(a)) : Nat},
  cover: N.le(I.width(a),Nat.add(Meet.old_end(a,b,rev,d,i),Meet.old_end(a,b,Bool.not(rev),e,j))),
  row: Entries(left,right,seed,Bool.not(rev),g,ys,base,U32.to_nat(Slot.radius(rev,r))),
  miss: Scan.Misses((x => y => point(left,right,seed,rev,g,r,ys,x,y)),0n,U32.to_nat(r))) -> Empty:
  Meet.Space{Win.SlicePair{_,_,+pow,_},_,_,+wide} = geom
  Counts{+hd,+hi,_,_} = front
  Counts{+he,+hj,_,hj0} = back
  +q = Slot.radius(rev,r)
  +p = U32.to_nat(r)
  +z = U32.to_nat(q)
  +off = U32.to_nat(T.geo.off(g))
  +diag = Meet.packed_diag(g,left,right,a,b,cap,d,i,e,j,geom,hd,hi,he,hj,align)
  +ep = Diag.radius(r,d,i,cap,main,pow,(%main : N.lt(_,cap); Meet.bound(p,off,cap,pfit,wide)))
  +eq = Diag.radius(q,e,j,cap,opp,pow,(%opp : N.lt(_,cap); Meet.bound(z,off,cap,qfit,wide)))
  +jn = Diag.width(j,cap,pow,Meet.bound(j,off,cap,hj,wide))
  +on = gate(rev,g,r,U32.from_nat(d),U32.from_nat(i),U32.from_nat(e),U32.from_nat(j),cap,ep,eq,diag,pow,
    (%Equal.sym(Nat,U32.to_nat(U32.from_nat(j)),j,jn) : N.le(_,z); hj0),room(z,off,cap,qfit,wide),valid)
  +at = ready(left,right,seed,rev,g,r,base,ys,d,i,e,j,cap,pow,opp,diag,center,edge,row)
  Hit.no_miss((x => y => point(left,right,seed,rev,g,r,ys,x,y)),p,d,i,Hit.expects(rev,g,Room.diag(d,i),Meet.end(left,right,seed,g,rev,d,i),start(left,right,seed,rev,g,d,i)),
    main,miss,accepted(left,right,a,b,seed,g,rev,r,ys,d,i,e,j,cap,geom,hd,hi,he,hj,on,at,cover))

def witness(+a: Chars.Chars(),+b: Chars.Chars(),+p: Nat,+q: Nat,+split: {Indel.optimal(a,b) == Nat.add(p,q) : Nat}) -> Candidate.Candidate<a,b,p,q>:
  +z = Indel.optimal(a,b)
  +le : N.le(p,z) = (%Equal.sym(Nat,z,Nat.add(p,q),split) : N.le(p,_); N.le_add_right(p,q))
  %Equal.sym(Nat,q,Nat.sub(z,p),(%Equal.sym(Nat,z,Nat.add(p,q),split) : {q == Nat.sub(_,p) : Nat}; Equal.sym(Nat,Nat.sub(Nat.add(p,q),p),q,N.add_sub_cancel_left(p,q)))) : Candidate.Candidate<a,b,p,_>
  Candidate.from_witness(a,b,z,p,le,Indel.attained(a,b))

def no_forward(+left: Chars.Chars(),+right: Chars.Chars(),+a: Chars.Chars(),+b: Chars.Chars(),+seed: Char,+g: T.Geo,+r: U32,+ys: C.Words(),+base: Nat,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(U32.sub(r,1))) : Nat},
  edge: N.lt(Nat.add(Nat.add(base,U32.to_nat(U32.sub(r,1))),U32.to_nat(U32.sub(r,1))),cap),
  valid: {U32.is_ne(r,0) == True{} : Bool},+pfit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),+qfit: N.le(U32.to_nat(U32.sub(r,1)),U32.to_nat(T.geo.off(g))),
  row: Entries(left,right,seed,True{},g,ys,base,U32.to_nat(U32.sub(r,1))),
  miss: Scan.Misses((x => y => point(left,right,seed,False{},g,r,ys,x,y)),0n,U32.to_nat(r)),
  candidate: Candidate.Candidate<a,b,U32.to_nat(r),U32.to_nat(U32.sub(r,1))>) -> Empty:
  Candidate.Candidate{+d,+i,+e,+j,xf,xb,align,cover} = candidate
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  +off = U32.to_nat(T.geo.off(g))
  +main = Equal.sym(Nat,Nat.add(d,i),p,xf)
  +opp = Equal.sym(Nat,Nat.add(e,j),q,xb)
  refute_cell(left,right,a,b,seed,g,False{},r,ys,d,i,e,j,base,cap,geom,main,opp,center,edge,valid,pfit,qfit,
    bounds(p,d,i,off,main,pfit),bounds(q,e,j,off,opp,qfit),align,cover,row,miss)

def no_reverse(+left: Chars.Chars(),+right: Chars.Chars(),+a: Chars.Chars(),+b: Chars.Chars(),+seed: Char,+g: T.Geo,+r: U32,+ys: C.Words(),+base: Nat,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},
  edge: N.lt(Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),+fit: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),
  row: Entries(left,right,seed,False{},g,ys,base,U32.to_nat(r)),
  miss: Scan.Misses((x => y => point(left,right,seed,True{},g,r,ys,x,y)),0n,U32.to_nat(r)),
  candidate: Candidate.Candidate<a,b,U32.to_nat(r),U32.to_nat(r)>) -> Empty:
  Candidate.Candidate{+e,+j,+d,+i,xb,xf,balance,cover} = candidate
  +p = U32.to_nat(r)
  +off = U32.to_nat(T.geo.off(g))
  +main = Equal.sym(Nat,Nat.add(d,i),p,xf)
  +opp = Equal.sym(Nat,Nat.add(e,j),p,xb)
  +x = Meet.old_end(a,b,True{},d,i)
  +y = Meet.old_end(a,b,False{},e,j)
  +h : N.le(I.width(a),Nat.add(x,y)) = (%N.add_comm(y,x) : N.le(I.width(a),_); cover)
  +diag : {Nat.add(Nat.add(d,e),I.width(b)) == Nat.add(Nat.add(i,j),I.width(a)) : Nat} = (
    %N.add_comm(e,d) : {Nat.add(_,I.width(b)) == Nat.add(Nat.add(i,j),I.width(a)) : Nat};
    %N.add_comm(j,i) : {Nat.add(Nat.add(e,d),I.width(b)) == Nat.add(_,I.width(a)) : Nat}; balance)
  refute_cell(left,right,a,b,seed,g,True{},r,ys,d,i,e,j,base,cap,geom,main,opp,center,edge,Unit{},fit,fit,
    bounds(p,d,i,off,main,fit),bounds(p,e,j,off,opp,fit),diag,h,row,miss)

def forward_on(+g: T.Geo,+r: U32,+k: U32,on: {C.on(False{},g,r,k) == True{} : Bool}) -> {U32.is_ne(r,0) == True{} : Bool}:
  +delta = U32.sub(T.geo.n(g),T.geo.m(g))
  +odd = U32.is_eq(U32.and(delta,1),1)
  +pos = U32.is_ne(r,0)
  +range = U32.is_le(U32.sub(U32.add(U32.sub(k,delta),r),1),U32.sub(U32.add(r,r),2))
  Slot.right(odd,pos,Slot.left(Bool.and(odd,pos),range,on))

def hit_gate(+ys: C.Words(),+g: T.Geo,+r: U32,+k: U32,+rev: Bool,+x: U32,+start: U32,+p: T.Pt,
  proof: Read.Hit<ys,g,r,k,rev,x,start,p>) -> {C.on(rev,g,r,k) == True{} : Bool}:
  Read.Hit{on,_,_} = proof
  on

def forward_hit_nonzero(+g: T.Geo,+r: U32,+ys: C.Words(),+left: Chars.Chars(),+right: Chars.Chars(),+seed: Char,+d: Nat,+i: Nat,+p: T.Pt,
  hit: {point(left,right,seed,False{},g,r,ys,d,i) == Some{p} : Maybe<&2,T.Pt>}) -> {U32.is_ne(r,0) == True{} : Bool}:
  +k = Room.diag(d,i)
  +x = Meet.end(left,right,seed,g,False{},d,i)
  +s = start(left,right,seed,False{},g,d,i)
  forward_on(g,r,k,hit_gate(ys,g,r,k,False{},x,s,p,Read.found(ys,g,r,k,False{},x,s,p,hit)))
