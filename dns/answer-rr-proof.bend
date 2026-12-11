import Base
import ./pure.bend as D
import ./packet-view-proof.bend as V
import ./packet-cursor-proof.bend as C
import ./answer-rdata-proof.bend as R
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def at.ptr(+ip: U32) -> String:
  "\u{c0}\u{c}\u{0}\u{1}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}\u{0}\u{4}" ++ P.mask(D.response.rdata(ip))

def after.ptr(+ip: U32) -> String:
  "\u{0}\u{1}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}\u{0}\u{4}" ++ P.mask(D.response.rdata(ip))

def after.ty(+ip: U32) -> String:
  "\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}\u{0}\u{4}" ++ P.mask(D.response.rdata(ip))

def after.cl(+ip: U32) -> String:
  "\u{0}\u{0}\u{0}\u{0}\u{0}\u{4}" ++ P.mask(D.response.rdata(ip))

def at.len(+ip: U32) -> String:
  "\u{0}\u{4}" ++ P.mask(D.response.rdata(ip))

def hit(+n: U32,+t: Tree.Tree<U32>,+ip: U32) -> Bytes.Cursor & D.RR:
  (C.at(n,t,n),D.RRA{D.dotted(ip)})

def len.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{4}) : Bytes.Cursor & Maybe<&2,U32>}
    & V.View(n,t,U32.add(i,2),P.mask(D.response.rdata(ip)))) ->
  {D.rr.len(1,1,Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (step,view) = p
  +j = U32.add(i,2)
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,i)),(C.at(n,t,j),Some{4}),step) :
    {D.rr.len(1,1,_) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  R.rdata(n,t,j,ip,view)

def len(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32, v: V.View(n,t,i,at.len(ip))) ->
  {D.rr.len(1,1,Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  len.got(n,t,i,ip,V.u16.step(n,t,i,0,4,P.mask(D.response.rdata(ip)),v))

def ttl.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.skip(C.at(n,t,i),4) == (C.at(n,t,U32.add(i,4)),True{}) : Bytes.Cursor & Bool} & V.View(n,t,U32.add(i,4),at.len(ip))) ->
  {D.rr.ttl(1,1,Bytes.Cursor.skip(C.at(n,t,i),4)) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (step,view) = p
  +j = U32.add(i,4)
  %Equal.sym(Bytes.Cursor & Bool,Bytes.Cursor.skip(C.at(n,t,i),4),(C.at(n,t,j),True{}),step) :
    {D.rr.ttl(1,1,_) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  len(n,t,j,ip,view)

def ttl(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32, v: V.View(n,t,i,after.cl(ip))) ->
  {D.rr.ttl(1,1,Bytes.Cursor.skip(C.at(n,t,i),4)) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  ttl.got(n,t,i,ip,V.skip.step(n,t,i,4,"\u{0}\u{0}\u{0}\u{0}",at.len(ip),{==},v))

def cl.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{1}) : Bytes.Cursor & Maybe<&2,U32>} & V.View(n,t,U32.add(i,2),after.cl(ip))) ->
  {D.rr.cl(1,Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (step,view) = p
  +j = U32.add(i,2)
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,i)),(C.at(n,t,j),Some{1}),step) :
    {D.rr.cl(1,_) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  ttl(n,t,j,ip,view)

def cl(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32, v: V.View(n,t,i,after.ty(ip))) ->
  {D.rr.cl(1,Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  cl.got(n,t,i,ip,V.u16.step(n,t,i,0,1,after.cl(ip),v))

def ty.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{1}) : Bytes.Cursor & Maybe<&2,U32>} & V.View(n,t,U32.add(i,2),after.ty(ip))) ->
  {D.rr.ty(Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (step,view) = p
  +j = U32.add(i,2)
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,i)),(C.at(n,t,j),Some{1}),step) :
    {D.rr.ty(_) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  cl(n,t,j,ip,view)

def ty(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32, v: V.View(n,t,i,after.ptr(ip))) ->
  {D.rr.ty(Bytes.Cursor.u16be(C.at(n,t,i))) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  ty.got(n,t,i,ip,V.u16.step(n,t,i,0,1,after.ty(ip),v))

def ptr.done(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  e: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{192}) : Bytes.Cursor & Maybe<&2,U32>},
  p: {Bytes.Cursor.skip(C.at(n,t,U32.add(i,1)),1) == (C.at(n,t,U32.add(U32.add(i,1),1)),True{}) : Bytes.Cursor & Bool}
    & V.View(n,t,U32.add(U32.add(i,1),1),after.ptr(ip))) ->
  {D.rr(C.at(n,t,i)) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (skip,view) = p
  +j = U32.add(i,1)
  +k = U32.add(j,1)
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u8(C.at(n,t,i)),(C.at(n,t,j),Some{192}),e) :
    {D.rr.name(D.name.walk(128n,D.name.step(_))) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  %Equal.sym(Bytes.Cursor & Bool,Bytes.Cursor.skip(C.at(n,t,j),1),(C.at(n,t,k),True{}),skip) :
    {D.rr.name(D.name.walk(128n,D.name.advance(True{},_))) == hit(n,t,ip) : Bytes.Cursor & D.RR}
  ty(n,t,k,ip,view)

def ptr.hi(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{192}) : Bytes.Cursor & Maybe<&2,U32>}
    & V.View(n,t,U32.add(i,1),SCon{Chr{12},after.ptr(ip)})) -> {D.rr(C.at(n,t,i)) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  (step,v) = p
  ptr.done(n,t,i,ip,step,V.skip.step(n,t,U32.add(i,1),1,"\u{c}",after.ptr(ip),{==},v))

def rr(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,v: V.View(n,t,i,at.ptr(ip))) ->
  {D.rr(C.at(n,t,i)) == hit(n,t,ip) : Bytes.Cursor & D.RR}:
  ptr.hi(n,t,i,ip,V.u8.step(n,t,i,192,SCon{Chr{12},after.ptr(ip)},v))
