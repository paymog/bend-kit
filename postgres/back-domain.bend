import Base
import ./codec.bend as C
import ./front-domain.bend as X
import ./back-simple-wire-proof.bend as Simple
import ./back-auth-wire-proof.bend as Auth
import ./back-names-proof.bend as Names
import ./back-fields-wire-proof.bend as Fields
import ./back-fields-list-proof.bend as Desc
import ./back-notices-proof.bend as Notice
import ./counted-columns-proof.bend as Col
import ./encode-lanes-proof.bend as E
import ./decode-frame-proof.bend as Frame
import ./frame-header-proof.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type AuthForm is Data:
  ContinueSpec{}
  FinalSpec{}
  OtherAuthSpec{code: U32}

def auth_code(a: AuthForm) -> U32:
  match a:
    case ContinueSpec{}: 11
    case FinalSpec{}: 12
    case OtherAuthSpec{k}: k

def auth_message(a: AuthForm,b: B.Bytes) -> C.Back:
  match a:
    case ContinueSpec{}: C.AuthSASLContinue{b}
    case FinalSpec{}: C.AuthSASLFinal{b}
    case OtherAuthSpec{k}: C.AuthOther{k,b}

def auth_legal(a: AuthForm) -> Type:
  match a:
    case ContinueSpec{}: Unit
    case FinalSpec{}: Unit
    case OtherAuthSpec{k}: {C.auth.form(k) == C.AuthUnknown{} : C.AuthForm}

def body_legal(b: B.Bytes) -> Data: {H.legal(U32.add(Frame.len_of(b),4)) == True{} : Bool}

type BackSpec is Data:
  AckSpec{a: Simple.Acknowledgment}
  KeySpec{pid: U32,key: U32}
  ReadySpec{state: U32}
  AuthOkSpec{}
  AuthClearSpec{}
  AuthNamedSpec{xs: Names.Names()}
  AuthBytesSpec{a: AuthForm,p: X.Buffer}
  StatusSpec{n: X.Buffer,v: X.Buffer}
  CommandSpec{v: X.Buffer}
  DescriptionSpec{fs: Desc.Fields()}
  DataSpec{xs: Col.Cells()}
  NoticesSpec{error: Bool,values: Notice.Notices()}
  UnknownSpec{tag: U32,p: X.Buffer}

def message(x: BackSpec) -> C.Back:
  match x:
    case AckSpec{a}: Simple.ack(a)
    case KeySpec{p,k}: C.BackendKeyData{p,k}
    case ReadySpec{s}: C.ReadyForQuery{s}
    case AuthOkSpec{}: C.AuthOk{}
    case AuthClearSpec{}: C.AuthCleartext{}
    case AuthNamedSpec{xs}: C.AuthSASL{Names.values(xs)}
    case AuthBytesSpec{a,p}: auth_message(a,X.bytes(p))
    case StatusSpec{n,v}: C.ParameterStatus{X.bytes(n),X.bytes(v)}
    case CommandSpec{v}: C.CommandComplete{X.bytes(v)}
    case DescriptionSpec{xs}: C.RowDescription{Desc.values(xs)}
    case DataSpec{xs}: C.DataRow{Col.values(xs)}
    case NoticesSpec{error,xs}: Notice.message(error,Notice.values(xs))
    case UnknownSpec{k,p}: C.Other{k,X.bytes(p)}

def domain(x: BackSpec,+lim: Nat) -> Type:
  match x:
    case AckSpec{_}: N.lt(8n,lim)
    case KeySpec{_,_}: N.lt(16n,lim)
    case ReadySpec{+s}: N.lt(9n,lim) & {Simple.ready_flag(s) == True{} : Bool} & {B.b8(s) == s : U32}
    case AuthOkSpec{}: N.lt(12n,lim)
    case AuthClearSpec{}: N.lt(12n,lim)
    case AuthNamedSpec{+xs}:
      +p = Names.text(xs)
      +s = E.m32(10) ++ p
      Names.valid(xs,lim) & X.width(s,8n,lim) & X.width(s,3n,lim) & X.width(p,3n,lim) & N.lt(7n,lim) &
        body_legal(B.append(C.be32(10),B.concat(C.names.enc(Names.values(xs)))))
    case AuthBytesSpec{+a,+p}:
      +code = auth_code(a)
      +s = E.m32(code) ++ X.text(p)
      auth_legal(a) & X.packed(p,lim) & X.width(s,8n,lim) & X.width(s,3n,lim) & N.lt(7n,lim) & body_legal(B.append(C.be32(code),X.bytes(p)))
    case StatusSpec{+n,+v}:
      +s = X.cstr(n) ++ X.cstr(v)
      X.packed(n,lim) & X.packed(v,lim) & X.clean(n) & X.clean(v) & X.room(n,4n,lim) & X.room(v,4n,lim) &
        X.width(s,8n,lim) & X.width(s,3n,lim) & body_legal(B.append(C.cstr.enc(X.bytes(n)),C.cstr.enc(X.bytes(v))))
    case CommandSpec{+v}:
      X.packed(v,lim) & X.clean(v) & X.width(X.cstr(v),8n,lim) & X.room(v,4n,lim) & body_legal(C.cstr.enc(X.bytes(v)))
    case DescriptionSpec{+xs}:
      Desc.valid(xs,lim) & N.lt(7n,lim) & X.width(Desc.wire(xs),3n,lim) & X.width(Desc.wire(xs),8n,lim) & N.lt(Desc.length(xs),lim) &
        {U32.shrn(Desc.count(xs),16n) == 0 : U32} & body_legal(C.n16(C.fields.enc(Desc.values(xs))))
    case DataSpec{+xs}:
      Col.all(xs,lim) & N.lt(7n,lim) & X.width(Col.wire(xs),3n,lim) & X.width(Col.wire(xs),8n,lim) & N.lt(Col.length(xs),lim) &
        {U32.shrn(Col.count(xs),16n) == 0 : U32} & body_legal(C.n16(C.values(Col.values(xs))))
    case NoticesSpec{_,+xs}:
      Notice.valid(xs,lim) & N.lt(4n,lim) & X.width(Notice.text(xs),8n,lim) & X.width(Notice.text(xs),3n,lim) & body_legal(B.concat(C.notices.enc(Notice.values(xs))))
    case UnknownSpec{+k,+p}:
      X.packed(p,lim) & X.room(p,8n,lim) & body_legal(X.bytes(p)) & {B.b8(k) == k : U32} & {C.back.form(k) == C.BUnknown{} : C.BackForm}

type LegalBack<-m: C.Back,-lim: Nat> is Type:
  LegalBack{spec: BackSpec,shape: {message(spec) == m : C.Back},proof: domain(spec,lim)}
