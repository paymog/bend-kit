import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./back-domain.bend as X
import ./front-domain.bend as Buf
import ./back-wire-proof.bend as Back
import ./back-simple-wire-proof.bend as Simple
import ./back-auth-wire-proof.bend as Auth
import ./back-names-proof.bend as Names
import ./back-fields-wire-proof.bend as Fields
import ./back-fields-list-proof.bend as Desc
import ./back-notices-proof.bend as Notice
import ./counted-columns-proof.bend as Col
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def auth_payload(+a: X.AuthForm,+n: U32,+t: T.Tree<U32>,+lim: Nat,valid: X.domain(X.AuthBytesSpec{a,Buf.Buf{n,t}},lim),cap: N.le(lim,L.pow2(32n))) ->
  Back.next(C.encode.back(X.auth_message(a,K.bytes(n,t))),X.auth_message(a,K.bytes(n,t))):
  match a:
    case X.ContinueSpec{}:
      (_,(store,(room,(space,(headroom,legal))))) = valid
      Auth.raw(11,n,t,lim,b => C.AuthSASLContinue{b},store,room,space,headroom,cap,legal,l => u => i => e => {==})
    case X.FinalSpec{}:
      (_,(store,(room,(space,(headroom,legal))))) = valid
      Auth.raw(12,n,t,lim,b => C.AuthSASLFinal{b},store,room,space,headroom,cap,legal,l => u => i => e => {==})
    case X.OtherAuthSpec{+code}:
      (form,(store,(room,(space,(headroom,legal))))) = valid
      Auth.raw(code,n,t,lim,b => C.AuthOther{code,b},store,room,space,headroom,cap,legal,l => u => i => e =>
        %Equal.sym(C.AuthForm,C.auth.form(code),C.AuthUnknown{},form) :
          {C.auth.of(_,code,K.cur(l,u,i,e,True{})) == C.one(B.Bytes,b => C.AuthOther{code,b},C.rest(K.cur(l,u,i,e,True{}))) : C.Cur & C.Back}
        {==})

def cases(+spec: X.BackSpec,+lim: Nat,valid: X.domain(spec,lim),+cap: N.le(lim,L.pow2(32n))) -> Back.next(C.encode.back(X.message(spec)),X.message(spec)):
  match spec:
    case X.AckSpec{+a}: Simple.ack_trip(a,lim,valid,cap)
    case X.KeySpec{+p,+k}: Simple.key_trip(p,k,lim,valid,cap)
    case X.ReadySpec{+s}:
      (room,(legal,narrow)) = valid
      Simple.ready(s,lim,room,cap,legal,narrow)
    case X.AuthOkSpec{}: Auth.ok(lim,valid,cap)
    case X.AuthClearSpec{}: Auth.clear(lim,valid,cap)
    case X.AuthNamedSpec{+xs}:
      (proof,(room,(space,(area,(+head,legal))))) = valid
      Auth.sasl(xs,lim,room,space,area,head,cap,legal,Names.prepare(xs,lim,proof,N.lt_of_le_of_lt(4n,7n,lim,{==},head),cap))
    case X.AuthBytesSpec{+a,Buf.Buf{+n,+t}}: auth_payload(a,n,t,lim,valid,cap)
    case X.StatusSpec{Buf.Buf{+n,+t},Buf.Buf{+v,+u}}:
      (name,(value,(cn,(cv,(nr,(vr,(room,(space,legal)))))))) = valid
      Fields.parameter(n,t,v,u,lim,name,value,cn,cv,nr,vr,room,space,cap,legal)
    case X.CommandSpec{Buf.Buf{+n,+t}}:
      (store,(clean,(room,(field,legal)))) = valid
      Fields.command(n,t,lim,store,clean,room,field,cap,legal)
    case X.DescriptionSpec{+xs}:
      (proof,(+head,(room,(space,(count,(narrow,legal)))))) = valid
      Desc.roundtrip(xs,lim,Desc.plan(xs,lim,proof,head,cap),N.lt_of_le_of_lt(5n,7n,lim,{==},head),room,cap,Desc.count_exact(xs,lim,count,cap),narrow,space,legal)
    case X.DataSpec{+xs}:
      (proof,(+head,(room,(space,(count,(narrow,legal)))))) = valid
      Fields.data_row(xs,lim,space,cap,legal,
        Col.prepare(xs,lim,Col.plan(xs,lim,proof,head,cap),N.lt_of_le_of_lt(5n,7n,lim,{==},head),room,cap,Col.counted(xs,lim,count,cap),narrow))
    case X.NoticesSpec{+error,+xs}:
      (proof,(head,(room,(space,legal)))) = valid
      Notice.roundtrip(error,xs,lim,room,space,cap,legal,Notice.prepare(xs,lim,proof,head,cap))
    case X.UnknownSpec{+tag,Buf.Buf{+n,+t}}:
      (store,(room,(legal,(narrow,form)))) = valid
      Simple.other(tag,n,t,lim,store,room,cap,legal,narrow,form)

def legal(-m: C.Back,+lim: Nat,domain: X.LegalBack<m,lim>,cap: N.le(lim,L.pow2(32n))) -> Back.next(C.encode.back(m),m):
  X.LegalBack{+spec,shape,valid} = domain
  %shape : Back.next(C.encode.back(_),_)
  cases(spec,lim,valid,cap)
