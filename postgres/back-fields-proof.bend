import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as J
import ./names-pair-proof.bend as Names
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def ready_flag(valid: Bool,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+code: U32,
  views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,(C.need(valid,K.cur(la,a,i,ae,ok)),C.ReadyForQuery{code}),(C.need(valid,K.cur(lb,b,j,be,ok)),C.ReadyForQuery{code})>:
  match valid:
    case True{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.ReadyForQuery{code},views)
    case False{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,False{},s,C.ReadyForQuery{code},views)

def ready(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.rfq(C.uint(K.cur(la,a,i,ae,ok),1)),C.rfq(C.uint(K.cur(lb,b,j,be,ok),1))>:
  J.uint(C.Back,la,a,i,ae,lb,b,j,be,ok,1,s,lim,stores,views,C.rfq,u => v => t => good => +code => w =>
    ready_flag(Bool.or(U32.is_eq(code,73),Bool.or(U32.is_eq(code,84),U32.is_eq(code,69))),la,a,u,ae,lb,b,v,be,good,t,code,w))

def key(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.bkd.a(C.uint(K.cur(la,a,i,ae,ok),4)),C.bkd.a(C.uint(K.cur(lb,b,j,be,ok),4))>:
  J.uint(C.Back,la,a,i,ae,lb,b,j,be,ok,4,s,lim,stores,views,C.bkd.a,u => v => t => good => pid => w =>
    J.uint(C.Back,la,a,u,ae,lb,b,v,be,good,4,t,lim,stores,w,C.bkd.b(pid),u1 => v1 => t1 => good1 => secret => w1 =>
      J.same(C.Back,la,a,u1,ae,lb,b,v1,be,good1,t1,C.BackendKeyData{pid,secret},w1)))

def parameter(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.ps.a(C.cstr(K.cur(la,a,i,ae,ok))),C.ps.a(C.cstr(K.cur(lb,b,j,be,ok)))>:
  J.cstr(C.Back,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,C.ps.a,u => v => t => good => n => w =>
    J.cstr(C.Back,la,a,u,ae,lb,b,v,be,good,t,lim,stores,w,C.ps.b(n),u1 => v1 => t1 => good1 => val => w1 =>
      J.same(C.Back,la,a,u1,ae,lb,b,v1,be,good1,t1,C.ParameterStatus{n,val},w1)))

def auth_of(form: C.AuthForm,+code: U32,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.auth.of(form,code,K.cur(la,a,i,ae,ok)),C.auth.of(form,code,K.cur(lb,b,j,be,ok))>:
  match form:
    case C.AuthSuccess{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.AuthOk{},views)
    case C.AuthPlain{}: J.same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,C.AuthCleartext{},views)
    case C.AuthChoices{}: J.one(List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.names.dec(K.cur(la,a,i,ae,ok)),C.names.dec(K.cur(lb,b,j,be,ok)),
      xs => C.AuthSASL{xs},Names.names(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.AuthContinue{}: J.one(Bytes.Bytes,la,a,ae,lb,b,be,C.rest(K.cur(la,a,i,ae,ok)),C.rest(K.cur(lb,b,j,be,ok)),
      d => C.AuthSASLContinue{d},J.rest(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.AuthFinal{}: J.one(Bytes.Bytes,la,a,ae,lb,b,be,C.rest(K.cur(la,a,i,ae,ok)),C.rest(K.cur(lb,b,j,be,ok)),
      d => C.AuthSASLFinal{d},J.rest(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))
    case C.AuthUnknown{}: J.one(Bytes.Bytes,la,a,ae,lb,b,be,C.rest(K.cur(la,a,i,ae,ok)),C.rest(K.cur(lb,b,j,be,ok)),
      d => C.AuthOther{code,d},J.rest(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))

def auth(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.auth(C.uint(K.cur(la,a,i,ae,ok),4)),C.auth(C.uint(K.cur(lb,b,j,be,ok),4))>:
  J.uint(C.Back,la,a,i,ae,lb,b,j,be,ok,4,s,lim,stores,views,C.auth,u => v => t => good => +code => w => auth_of(C.auth.form(code),code,la,a,u,ae,lb,b,v,be,good,t,lim,stores,w))
