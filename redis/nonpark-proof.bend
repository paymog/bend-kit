import Base
import ./pure.bend as R
import ./item-prefix-proof.bend as Item
import ./line-prefix-proof.bend as Line
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def active(s: R.St) -> Type:
  match s:
    case R.SWait{p}: Empty
    case _: Unit

def step(r: Bytes.Bytes & R.St) -> Type:
  (b,s) = r
  active(s)

def null(ok: Bool,+i: U32,-xs: List<&1,R.Frame>) -> active(R.null.st(ok,i,xs)):
  match ok:
    case True{}: Unit{}
    case False{}: Unit{}

def integer(v: Maybe<&1,R.Val>,+i: U32,-xs: List<&1,R.Frame>) -> active(R.int.done(v,i,xs)):
  match v:
    case Some{y}: Unit{}
    case None{}: Unit{}

def int(+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & R.Num) -> step(R.int.st(i,xs,r)):
  (b,num) = r
  integer(R.int.of(num),i,xs)

def bool_done(ok: Bool,+v: Bool,+i: U32,-xs: List<&1,R.Frame>) -> active(R.boolean.done(ok,v,i,xs)):
  match ok:
    case True{}: Unit{}
    case False{}: Unit{}

def boolean(+i: U32,-xs: List<&1,R.Frame>,+one: Bool,r: Bytes.Bytes & U32) -> step(R.boolean.st(i,xs,one,r)):
  (b,+c) = r
  bool_done(Bool.and(one,Bool.or(U32.is_eq(c,116),U32.is_eq(c,102))),U32.is_eq(c,116),i,xs)

def ag_open(empty: Bool,+k: U32,+n: U32,+i: U32,-xs: List<&1,R.Frame>) -> active(R.agg.open(empty,k,n,i,xs)):
  match empty:
    case True{}: Unit{}
    case False{}: Unit{}

def ag_bad(bad: Bool,+k: U32,+n: U32,+i: U32,-xs: List<&1,R.Frame>) -> active(R.agg.bad(bad,k,n,i,xs)):
  match bad:
    case True{}: Unit{}
    case False{}:
      +left = R.agg.left(k,n)
      ag_open(U32.is_eq(left,0),k,left,i,xs)

def ag_nil(nil: Bool,+k: U32,+n: U32,+i: U32,-xs: List<&1,R.Frame>) -> active(R.agg.nil(nil,k,n,i,xs)):
  match nil:
    case True{}: null(U32.is_eq(k,0),i,xs)
    case False{}: ag_bad(U32.is_eq(n,4294967294),k,n,i,xs)

def aggregate(+k: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & R.Num) -> step(R.agg.st(k,i,xs,r)):
  (b,num) = r
  +n = R.len.of(num)
  ag_nil(U32.is_eq(n,4294967295),k,n,i,xs)

def text(+k: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & Bytes.Bytes) -> step(R.line.st(k,i,xs,r)):
  (b,v) = r
  Unit{}

def verb_text(-fmt: Bytes.Bytes,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & Bytes.Bytes) -> step(R.verb.text(fmt,i,xs,r)):
  (b,v) = r
  Unit{}

def verb_fmt(+n: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & Bytes.Bytes) -> step(R.verb.fmt(n,i,xs,r)):
  (b,fmt) = r
  verb_text(fmt,U32.add(U32.add(i,n),2),xs,Bytes.slice(b,U32.add(i,4),U32.sub(n,4)))

def verb_ok(ok: Bool,+n: U32,+i: U32,-xs: List<&1,R.Frame>,b: Bytes.Bytes) -> step(R.verb.ok(ok,n,i,xs,b)):
  match ok:
    case True{}: verb_fmt(n,i,xs,Bytes.slice(b,i,3))
    case False{}: Unit{}

def colon(+n: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & U32) -> step(R.verb.colon(n,i,xs,r)):
  (b,+c) = r
  verb_ok(U32.is_eq(c,58),n,i,xs,b)

def verb(wide: Bool,+n: U32,+i: U32,-xs: List<&1,R.Frame>,b: Bytes.Bytes) -> step(R.verb.len(wide,n,i,xs,b)):
  match wide:
    case True{}: colon(n,i,xs,R.byte(b,U32.add(i,3)))
    case False{}: Unit{}

def blob_done(+k: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & Bytes.Bytes) -> step(R.blob.done(k,i,xs,r)):
  (b,v) = r
  Unit{}

def blob_data(kind: Item.BlobKind,+n: U32,+i: U32,-xs: List<&1,R.Frame>,b: Bytes.Bytes) -> step(R.blob.val(Item.blob_tag(kind),n,i,xs,b)):
  match kind:
    case Item.BulkKind{}: blob_done(0,U32.add(U32.add(i,n),2),xs,Bytes.slice(b,i,n))
    case Item.ErrorKind{}: blob_done(1,U32.add(U32.add(i,n),2),xs,Bytes.slice(b,i,n))
    case Item.VerbatimKind{}: verb(U32.is_le(4,n),n,i,xs,b)

def blob_crlf(kind: Item.BlobKind,+n: U32,+i: U32,-xs: List<&1,R.Frame>,r: Bytes.Bytes & Bool) -> step(R.blob.crlf(Item.blob_tag(kind),n,i,xs,r)):
  (b,ok) = r
  match ok:
    case True{}: blob_data(kind,n,i,xs,b)
    case False{}: Unit{}

def item(kind: Line.Line,+s: U32,+e: U32,b: Bytes.Bytes,-xs: List<&1,R.Frame>) -> step(R.item(Line.tag(kind),s,e,b,xs)):
  match kind:
    case Line.SimpleLine{}: text(0,U32.add(e,2),xs,Bytes.slice(b,s,U32.sub(e,s)))
    case Line.ErrorLine{}: text(1,U32.add(e,2),xs,Bytes.slice(b,s,U32.sub(e,s)))
    case Line.DoubleLine{}: text(2,U32.add(e,2),xs,Bytes.slice(b,s,U32.sub(e,s)))
    case Line.BigNumLine{}: text(3,U32.add(e,2),xs,Bytes.slice(b,s,U32.sub(e,s)))
    case Line.IntegerLine{}: int(U32.add(e,2),xs,R.num(b,s,e))
    case Line.NullLine{}: null(U32.is_eq(s,e),U32.add(e,2),xs)
    case Line.BooleanLine{}: boolean(U32.add(e,2),xs,U32.is_eq(e,U32.add(s,1)),R.byte(b,s))
    case Line.ArrayLine{}: aggregate(0,U32.add(e,2),xs,R.num(b,s,e))
    case Line.MapLine{}: aggregate(1,U32.add(e,2),xs,R.num(b,s,e))
    case Line.SetLine{}: aggregate(2,U32.add(e,2),xs,R.num(b,s,e))
    case Line.AttrLine{}: aggregate(3,U32.add(e,2),xs,R.num(b,s,e))
    case Line.PushLine{}: aggregate(4,U32.add(e,2),xs,R.num(b,s,e))
