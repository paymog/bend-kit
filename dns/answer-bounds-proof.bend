import Base
import ./pure.bend as D
import ./answer-header-proof.bend as H
import ./answer-scan-proof.bend as S
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def AfterQuestions(+an: U32,r: Bytes.Cursor & Bool) -> Data:
  (c,ok) = r
  match ok:
    case False{}: Empty
    case True{}: S.First<U32.to_nat(an),c>

def AfterCounts(+qd: U32,r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{an}: AfterQuestions(an,D.questions(U32.to_nat(qd),Bytes.Cursor.skip(c,4)))

def AfterQD(r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{qd}: AfterCounts(qd,Bytes.Cursor.u16be(c))

def AfterFlag(ok: Bool,c: Bytes.Cursor) -> Data:
  match ok:
    case False{}: Empty
    case True{}: AfterQD(Bytes.Cursor.u16be(c))

def AfterFlags(r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{flags}: AfterFlag(D.flags.ok(flags),c)

def AfterMatch(ok: Bool,c: Bytes.Cursor) -> Data:
  match ok:
    case False{}: Empty
    case True{}: AfterFlags(Bytes.Cursor.u16be(c))

def FromHeader(+id: U32,r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{got}: AfterMatch(U32.is_eq(id,got),c)

def after.questions(+an: U32,r: Bytes.Cursor & Bool,h: H.Delivered(D.body.go(an,r))) -> AfterQuestions(an,r):
  (c,ok) = r
  match ok:
    case False{}: h
    case True{}: S.selected(U32.to_nat(an),c,h)

def after.counts(+qd: U32,r: Bytes.Cursor & Maybe<&2,U32>,h: H.Delivered(D.body.an(qd,r))) -> AfterCounts(qd,r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{an}: after.questions(an,D.questions(U32.to_nat(qd),Bytes.Cursor.skip(c,4)),h)

def after.qd(r: Bytes.Cursor & Maybe<&2,U32>,h: H.Delivered(D.body.qd(r))) -> AfterQD(r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{qd}: after.counts(qd,Bytes.Cursor.u16be(c),h)

def after.flag(ok: Bool,c: Bytes.Cursor,h: H.Delivered(D.head.flags.if(ok,c))) -> AfterFlag(ok,c):
  match ok:
    case False{}: h
    case True{}: after.qd(Bytes.Cursor.u16be(c),h)

def after.flags(r: Bytes.Cursor & Maybe<&2,U32>,h: H.Delivered(D.head.flags(r))) -> AfterFlags(r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{flags}: after.flag(D.flags.ok(flags),c,h)

def after.match(ok: Bool,c: Bytes.Cursor,h: H.Delivered(D.head.id.if(ok,c))) -> AfterMatch(ok,c):
  match ok:
    case False{}: h
    case True{}: after.flags(Bytes.Cursor.u16be(c),h)

def from.header(+id: U32,r: Bytes.Cursor & Maybe<&2,U32>,h: H.Delivered(D.head.id(id,r))) -> FromHeader(id,r):
  (c,m) = r
  match m:
    case None{}: h
    case Some{got}: after.match(U32.is_eq(id,got),c,h)

def answer(+id: U32,packet: Bytes.Bytes,h: H.Delivered(D.answer(id,packet))) -> FromHeader(id,H.start(packet)):
  from.header(id,H.start(packet),h)
