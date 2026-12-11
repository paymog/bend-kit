import Base
import ./pure.bend as D
import ./answer-header-proof.bend as H
import ./answer-record-proof.bend as R
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def AtTTL(+ty: U32,+cl: U32,r: Bytes.Cursor & Bool) -> Data:
  (c,ok) = r
  match ok:
    case False{}: Empty
    case True{}: R.Rdata(ty,cl,Bytes.Cursor.u16be(c))

def AtClass(+ty: U32,r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{cl}: AtTTL(ty,cl,Bytes.Cursor.skip(c,4))

def AtType(r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{ty}: AtClass(ty,Bytes.Cursor.u16be(c))

def AtName(r: Bytes.Cursor & Bool) -> Data:
  (c,ok) = r
  match ok:
    case False{}: Empty
    case True{}: AtType(Bytes.Cursor.u16be(c))

def at.ttl(+ty: U32,+cl: U32,r: Bytes.Cursor & Bool,h: R.HasAddress(D.rr.ttl(ty,cl,r))) -> AtTTL(ty,cl,r):
  (c,ok) = r
  match ok:
    case False{}: h
    case True{}: R.record.len(ty,cl,Bytes.Cursor.u16be(c),h)

def at.class(+ty: U32,r: Bytes.Cursor & Maybe<&2,U32>,h: R.HasAddress(D.rr.cl(ty,r))) -> AtClass(ty,r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{cl}: at.ttl(ty,cl,Bytes.Cursor.skip(c,4),h)

def at.type(r: Bytes.Cursor & Maybe<&2,U32>,h: R.HasAddress(D.rr.ty(r))) -> AtType(r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{ty}: at.class(ty,Bytes.Cursor.u16be(c),h)


def at.name(r: Bytes.Cursor & Bool,h: R.HasAddress(D.rr.name(r))) -> AtName(r):
  (c,ok) = r
  match ok:
    case False{}: h
    case True{}: at.type(Bytes.Cursor.u16be(c),h)

def hit(c: Bytes.Cursor,h: R.HasAddress(D.rr(c))) -> AtName(D.name.skip(c)):
  at.name(D.name.skip(c),h)

# Only RRSkip can precede the accepted record.
type First<-fuel: Nat,-start: Bytes.Cursor> is Data:
  Found{pred: Nat, more: {fuel == 1n+pred : Nat}, -c: Bytes.Cursor, +ip: String,
    result: {D.rr(start) == (c,D.RRA{ip}) : Bytes.Cursor & D.RR}, bounded: AtName(D.name.skip(start))}
  Skipped{pred: Nat, more: {fuel == 1n+pred : Nat}, -c: Bytes.Cursor,
    result: {D.rr(start) == (c,D.RRSkip{}) : Bytes.Cursor & D.RR}, next: First<pred,c>}

def scan(+f: Nat,c: Bytes.Cursor) -> Maybe<&2,String>:
  D.answers.scan(f,D.rr(c))

def apply.snapshot(+f: Nat,+n: U32,+i: U32,+lo: U32,+hi: U32,-a: Array<U32>,s: Tree.Snapshot(U32,a),
  h: H.Delivered(scan(f,Bytes.Cursor{Bytes.Bytes{n,a},i,lo,hi})),
  k: @c: Bytes.Cursor -> @r: Bytes.Cursor & D.RR -> {D.rr(c) == r : Bytes.Cursor & D.RR} -> H.Delivered(D.answers.scan(f,r)) -> First<f,c>) ->
  First<f,Bytes.Cursor{Bytes.Bytes{n,a},i,lo,hi}>:
  match s:
    case Tuple{+t,Tuple{+e,u}}:
      %e : First<f,Bytes.Cursor{Bytes.Bytes{n,_},i,lo,hi}>
      k(Bytes.Cursor{Bytes.Bytes{n,Tree.reify(U32,t)},i,lo,hi},D.rr(Bytes.Cursor{Bytes.Bytes{n,Tree.reify(U32,t)},i,lo,hi}),{==},
        (%Equal.sym(Array<U32>,Tree.reify(U32,t),a,e) : H.Delivered(scan(f,Bytes.Cursor{Bytes.Bytes{n,_},i,lo,hi})); h))

def apply(+f: Nat,c: Bytes.Cursor,h: H.Delivered(scan(f,c)),
  k: @c: Bytes.Cursor -> @r: Bytes.Cursor & D.RR -> {D.rr(c) == r : Bytes.Cursor & D.RR} -> H.Delivered(D.answers.scan(f,r)) -> First<f,c>) -> First<f,c>:
  Bytes.Cursor{b,+i,+lo,+hi} = c
  Bytes.Bytes{+n,a} = b
  apply.snapshot(f,n,i,lo,hi,a,Tree.snapshot(U32,a),h,k)

def first(fuel: Nat,start: Bytes.Cursor,r: Bytes.Cursor & D.RR,
  +eq: {D.rr(start) == r : Bytes.Cursor & D.RR}, h: H.Delivered(D.answers.scan(fuel,r))) -> First<fuel,start>:
  match fuel:
    case 0n: Empty.absurd(First<0n,start>,h)
    case 1n+ +f:
      (c,rr) = r
      match rr:
        case D.RRBad{}: Empty.absurd(First<1n+f,start>,h)
        case D.RRA{+ip}:
          Found{f,{==},c,ip,eq,hit(start,(%Equal.sym(Bytes.Cursor & D.RR,D.rr(start),(c,D.RRA{ip}),eq) : R.HasAddress(_); h))}
        case D.RRSkip{}:
          Skipped{f,{==},c,eq,apply(f,c,h,(start => r => eq => h => first(f,start,r,eq,h)))}

def selected(+f: Nat,c: Bytes.Cursor,h: H.Delivered(scan(f,c))) -> First<f,c>:
  apply(f,c,h,(start => r => eq => h => first(f,start,r,eq,h)))
