import Base
import ./pure.bend as D
import ./answer-name-proof.bend as Name
import ./answer-rr-proof.bend as RR
import ./packet-view-proof.bend as V
import ./packet-cursor-proof.bend as C
import ./name-shape-proof.bend as S
import ./query-readback-proof.bend as Q
import ../http2/frame-header-proof.bend as H
import ../bytes/decimal-proof.bend as DProof
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def qtail(+ip: U32) -> String:
  "\u{0}\u{1}\u{0}\u{1}" ++ RR.at.ptr(ip)

def qend.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  p: {Bytes.Cursor.skip(C.at(n,t,i),4) == (C.at(n,t,U32.add(i,4)),True{}) : Bytes.Cursor & Bool} & V.View(n,t,U32.add(i,4),RR.at.ptr(ip))) ->
  {D.body.go(1,D.question.end((C.at(n,t,i),True{}))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (skip,v) = p
  +j = U32.add(i,4)
  %Equal.sym(Bytes.Cursor & Bool,Bytes.Cursor.skip(C.at(n,t,i),4),(C.at(n,t,j),True{}),skip) : {D.body.go(1,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  %Equal.sym(Bytes.Cursor & D.RR,D.rr(C.at(n,t,j)),RR.hit(n,t,ip),RR.rr(n,t,j,ip,v)) : {D.answers.scan(1n,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  {==}

def qend(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,v: V.View(n,t,i,qtail(ip))) ->
  {D.body.go(1,D.question.end((C.at(n,t,i),True{}))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  qend.got(n,t,i,ip,V.skip.step(n,t,i,4,"\u{0}\u{1}\u{0}\u{1}",RR.at.ptr(ip),{==},v))

def qname.got(+n: U32,+t: Tree.Tree<U32>,+i: U32,+xs: List<&2,String>,+ip: U32, p: Name.Walked(128n,n,t,i,xs,qtail(ip))) ->
  {D.body.go(1,D.question.end(D.name.skip(C.at(n,t,i)))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (done,v) = p
  +j = Name.end.pos(xs,i)
  %Equal.sym(Bytes.Cursor & Bool,D.name.skip(C.at(n,t,i)),(C.at(n,t,j),True{}),done) : {D.body.go(1,D.question.end(_)) == Some{D.dotted(ip)} : Maybe<&2,String>}
  qend(n,t,j,ip,v)

def qname(+n: U32,+t: Tree.Tree<U32>,+i: U32,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs), fit: N.lt(S.twice(xs),256n), v: V.View(n,t,i,Name.start.bytes(xs,qtail(ip)))) ->
  {D.body.go(1,D.question.end(D.name.skip(C.at(n,t,i)))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  qname.got(n,t,i,xs,ip,Name.walk(128n,n,t,i,xs,qtail(ip),h,fit,v))

def at.rest(+xs: List<&2,String>,+ip: U32) -> String:
  "\u{0}\u{0}\u{0}\u{0}" ++ Name.start.bytes(xs,qtail(ip))

def at.an(+xs: List<&2,String>,+ip: U32) -> String:
  "\u{0}\u{1}" ++ at.rest(xs,ip)

def at.qd(+xs: List<&2,String>,+ip: U32) -> String:
  "\u{0}\u{1}" ++ at.an(xs,ip)

def at.flags(+xs: List<&2,String>,+ip: U32) -> String:
  "\u{81}\u{80}" ++ at.qd(xs,ip)

def At(+n: U32,+t: Tree.Tree<U32>,+i: U32,+hi: U32,+lo: U32,+s: String) -> Type:
  {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{U32.or(U32.shln(hi,8n),lo)}) : Bytes.Cursor & Maybe<&2,U32>}
    & V.View(n,t,U32.add(i,2),s)

def nonanswers.got(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs), fit: N.lt(S.twice(xs),256n),
  p: {Bytes.Cursor.skip(C.at(n,t,8),4) == (C.at(n,t,12),True{}) : Bytes.Cursor & Bool} & V.View(n,t,12,Name.start.bytes(xs,qtail(ip)))) ->
  {D.body.go(1,D.questions(1n,Bytes.Cursor.skip(C.at(n,t,8),4))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (skip,v) = p
  %Equal.sym(Bytes.Cursor & Bool,Bytes.Cursor.skip(C.at(n,t,8),4),(C.at(n,t,12),True{}),skip) :
    {D.body.go(1,D.questions(1n,_)) == Some{D.dotted(ip)} : Maybe<&2,String>}
  qname(n,t,12,xs,ip,h,fit,v)

def nonanswers(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs), fit: N.lt(S.twice(xs),256n),v: V.View(n,t,8,at.rest(xs,ip))) ->
  {D.body.go(1,D.questions(1n,Bytes.Cursor.skip(C.at(n,t,8),4))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  nonanswers.got(n,t,xs,ip,h,fit,V.skip.step(n,t,8,4,"\u{0}\u{0}\u{0}\u{0}",Name.start.bytes(xs,qtail(ip)),{==},v))

def an.got(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n), p: At(n,t,6,0,1,at.rest(xs,ip))) ->
  {D.body.an(1,Bytes.Cursor.u16be(C.at(n,t,6))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (step,v) = p
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,6)),(C.at(n,t,8),Some{1}),step) : {D.body.an(1,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  nonanswers(n,t,xs,ip,h,fit,v)

def an(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),v: V.View(n,t,6,at.an(xs,ip))) ->
  {D.body.an(1,Bytes.Cursor.u16be(C.at(n,t,6))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  an.got(n,t,xs,ip,h,fit,V.u16.step(n,t,6,0,1,at.rest(xs,ip),v))

def qd.got(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),p: At(n,t,4,0,1,at.an(xs,ip))) ->
  {D.body.qd(Bytes.Cursor.u16be(C.at(n,t,4))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (step,v) = p
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,4)),(C.at(n,t,6),Some{1}),step) : {D.body.qd(_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  an(n,t,xs,ip,h,fit,v)

def qd(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),v: V.View(n,t,4,at.qd(xs,ip))) ->
  {D.body.qd(Bytes.Cursor.u16be(C.at(n,t,4))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  qd.got(n,t,xs,ip,h,fit,V.u16.step(n,t,4,0,1,at.an(xs,ip),v))

def flags.got(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),p: At(n,t,2,129,128,at.qd(xs,ip))) ->
  {D.head.flags(Bytes.Cursor.u16be(C.at(n,t,2))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (step,v) = p
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,2)),(C.at(n,t,4),Some{33152}),step) : {D.head.flags(_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  qd(n,t,xs,ip,h,fit,v)

def flags(+n: U32,+t: Tree.Tree<U32>,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),v: V.View(n,t,2,at.flags(xs,ip))) ->
  {D.head.flags(Bytes.Cursor.u16be(C.at(n,t,2))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  flags.got(n,t,xs,ip,h,fit,V.u16.step(n,t,2,129,128,at.qd(xs,ip),v))

def id.got(+n: U32,+t: Tree.Tree<U32>,+id: U32,+xs: List<&2,String>,+ip: U32,hi: Q.Id16(id),h: S.Labels(xs),fit: N.lt(S.twice(xs),256n),
  p: At(n,t,0,Bytes.b8(U32.shrn(id,8n)),Bytes.b8(id),at.flags(xs,ip))) ->
  {D.head.id(id,Bytes.Cursor.u16be(C.at(n,t,0))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  (step,v) = p
  +word = U32.or(U32.shln(Bytes.b8(U32.shrn(id,8n)),8n),Bytes.b8(id))
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u16be(C.at(n,t,0)),(C.at(n,t,2),Some{word}),step) : {D.head.id(id,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  %Equal.sym(U32,word,id,Q.id.read(id,hi)) : {D.head.id.if(U32.is_eq(id,_),C.at(n,t,2)) == Some{D.dotted(ip)} : Maybe<&2,String>}
  %Equal.sym(Bool,U32.is_eq(id,id),True{},DProof.eq_refl(id)) : {D.head.id.if(_,C.at(n,t,2)) == Some{D.dotted(ip)} : Maybe<&2,String>}
  flags(n,t,xs,ip,h,fit,v)

def run(+n: U32,+t: Tree.Tree<U32>,+id: U32,+xs: List<&2,String>,+ip: U32,hi: Q.Id16(id),+h: S.Labels(xs),cap: N.le(D.labels.len(xs),254n),
  v: V.View(n,t,0,SCon{Chr{Bytes.b8(U32.shrn(id,8n))},SCon{Chr{Bytes.b8(id)},at.flags(xs,ip)}})) ->
  {D.answer(id,H.buf(n,t)) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  id.got(n,t,id,xs,ip,hi,h,N.lt_of_le_of_lt(S.twice(xs),254n,256n,N.le_trans(S.twice(xs),D.labels.len(xs),254n,S.twice.le(xs,h),cap),{==}),
    V.u16.step(n,t,0,Bytes.b8(U32.shrn(id,8n)),Bytes.b8(id),at.flags(xs,ip),v))
