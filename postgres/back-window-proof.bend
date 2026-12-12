import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as J
import ./cstr-pair-proof.bend as Cstr
import ./field-pair-proof.bend as Field
import ./col-pair-proof.bend as Col
import ./list16-pair-proof.bend as List16
import ./notice-pair-proof.bend as Notice
import ./back-fields-proof.bend as Scalar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def body(form: C.BackForm,+tag: U32,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.back.of(form,tag,K.cur(la,a,i,ae,ok)),C.back.of(form,tag,K.cur(lb,b,j,be,ok))>:
  match form:
    case C.BAuth{}: Scalar.auth(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)
    case C.BParameter{}: Scalar.parameter(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)
    case C.BKey{}: Scalar.key(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)
    case C.BReady{}: Scalar.ready(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)
    case C.BFields{}: J.one(List<&1,C.Field>,la,a,ae,lb,b,be,C.list16(~C.Field,~C.field,K.cur(la,a,i,ae,ok)),C.list16(~C.Field,~C.field,K.cur(lb,b,j,be,ok)),xs => C.RowDescription{xs},
      List16.list16(~C.Field,~C.field,~Field.field,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.BRow{}: J.one(List<&1,Maybe<&1,Bytes.Bytes>>,la,a,ae,lb,b,be,C.list16(~Maybe<&1,Bytes.Bytes>,~C.col,K.cur(la,a,i,ae,ok)),C.list16(~Maybe<&1,Bytes.Bytes>,~C.col,K.cur(lb,b,j,be,ok)),xs => C.DataRow{xs},
      List16.list16(~Maybe<&1,Bytes.Bytes>,~C.col,~Col.decode,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.BCommand{}: J.one(Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok)),x => C.CommandComplete{x},Cstr.cstr(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.BError{}: J.one(List<&1,C.Notice>,la,a,ae,lb,b,be,C.notices.dec(K.cur(la,a,i,ae,ok)),C.notices.dec(K.cur(lb,b,j,be,ok)),xs => C.ErrorResponse{xs},Notice.notices(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.BNotice{}: J.one(List<&1,C.Notice>,la,a,ae,lb,b,be,C.notices.dec(K.cur(la,a,i,ae,ok)),C.notices.dec(K.cur(lb,b,j,be,ok)),xs => C.NoticeResponse{xs},Notice.notices(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.BParsed{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.ParseComplete{},views)
    case C.BBound{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.BindComplete{},views)
    case C.BClosed{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.CloseComplete{},views)
    case C.BNoData{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.NoData{},views)
    case C.BEmpty{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.EmptyQuery{},views)
    case C.BSuspended{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.PortalSuspended{},views)
    case C.BUnknown{}: J.one(Bytes.Bytes,la,a,ae,lb,b,be,C.rest(K.cur(la,a,i,ae,ok)),C.rest(K.cur(lb,b,j,be,ok)),x => C.Other{tag,x},J.rest(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))

def back(+tag: U32,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.back(tag,K.cur(la,a,i,ae,ok)),C.back(tag,K.cur(lb,b,j,be,ok))>:
  body(C.back.form(tag),tag,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)

def next_item(r: C.Reader & C.Next) -> C.Next:
  (_,item) = r
  item

def same_done(ok: Bool,+p: U32,+ae: U32,-a: Bytes.Bytes,+q: U32,+be: U32,-b: Bytes.Bytes,-m: C.Back) ->
  {next_item(C.next.done(ok,p,ae,a,m)) == next_item(C.next.done(ok,q,be,b,m)) : C.Next}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def cmp_shift(a: Nat,+n: Nat) -> {Nat.is_eq(a,Nat.add(a,n)) == Nat.is_eq(0n,n) : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: cmp_shift(p,n)

def empty_window(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+s: String,view: K.Span<len,t,i,end,s>) ->
  {U32.is_eq(i,end) == Nat.is_eq(0n,String.length(s)) : Bool}:
  K.Span{edge,_,_} = view
  %Equal.sym(Bool,U32.is_eq(i,end),Nat.is_eq(U32.to_nat(i),U32.to_nat(end)),L.u32_is_eq_nat(i,end)) : {_ == Nat.is_eq(0n,String.length(s)) : Bool}
  %Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(i),String.length(s)),edge) : {Nat.is_eq(U32.to_nat(i),_) == Nat.is_eq(0n,String.length(s)) : Bool}
  cmp_shift(U32.to_nat(i),String.length(s))

def finish(+la: U32,+a: Tree.Tree<U32>,+ae: U32,+p: U32,-ra: C.Cur & C.Back,+lb: U32,+b: Tree.Tree<U32>,+be: U32,+q: U32,-rb: C.Cur & C.Back,
  r: P.Related<C.Back,la,a,ae,lb,b,be,ra,rb>) -> {next_item(C.next.body(p,ra)) == next_item(C.next.body(q,rb)) : C.Next}:
  P.Related{+i,+j,+s,+ok,m,ea,eb,views} = r
  P.Windows{va,vb} = views
  %Equal.sym(C.Cur & C.Back,ra,(K.cur(la,a,i,ae,ok),m),ea) : {next_item(C.next.body(p,_)) == next_item(C.next.body(q,rb)) : C.Next}
  %Equal.sym(C.Cur & C.Back,rb,(K.cur(lb,b,j,be,ok),m),eb) : {next_item(C.next.body(p,(K.cur(la,a,i,ae,ok),m))) == next_item(C.next.body(q,_)) : C.Next}
  %Equal.sym(Bool,U32.is_eq(i,ae),Nat.is_eq(0n,String.length(s)),empty_window(la,a,i,ae,s,va)) :
    {next_item(C.next.done(Bool.and(ok,_),p,ae,K.bytes(la,a),m)) == next_item(C.next.done(Bool.and(ok,U32.is_eq(j,be)),q,be,K.bytes(lb,b),m)) : C.Next}
  %Equal.sym(Bool,U32.is_eq(j,be),Nat.is_eq(0n,String.length(s)),empty_window(lb,b,j,be,s,vb)) :
    {next_item(C.next.done(Bool.and(ok,Nat.is_eq(0n,String.length(s))),p,ae,K.bytes(la,a),m)) == next_item(C.next.done(Bool.and(ok,_),q,be,K.bytes(lb,b),m)) : C.Next}
  same_done(Bool.and(ok,Nat.is_eq(0n,String.length(s))),p,ae,K.bytes(la,a),q,be,K.bytes(lb,b),m)

def decode(+tag: U32,+la: U32,+a: Tree.Tree<U32>,+p: U32,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+q: U32,+j: U32,+be: U32,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  {next_item(C.next.body(p,C.back(tag,K.cur(la,a,i,ae,True{})))) == next_item(C.next.body(q,C.back(tag,K.cur(lb,b,j,be,True{})))) : C.Next}:
  finish(la,a,ae,p,C.back(tag,K.cur(la,a,i,ae,True{})),lb,b,be,q,C.back(tag,K.cur(lb,b,j,be,True{})),
    back(tag,la,a,i,ae,lb,b,j,be,True{},s,lim,stores,views))