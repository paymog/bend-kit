import Base
import ./codec.bend as C
import ./front-domain.bend as X
import ./front-auth-wire-proof.bend as Auth
import ./front-simple-wire-proof.bend as Simple
import ./front-kind-wire-proof.bend as Kind
import ./front-parse-wire-proof.bend as Parse
import ./front-bind-wire-proof.bend as Bind
import ./startup-wire-proof.bend as Start
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cases(+spec: X.FrontSpec,+lim: Nat,valid: X.domain(spec,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(X.phase(spec),C.encode(X.message(spec))) == Some{X.message(spec)} : Maybe<&1,C.Front>}:
  match spec:
    case X.StartSpec{+ps}:
      (params,(room,(area,head))) = valid
      Start.roundtrip(ps,lim,params,room,area,head,cap)
    case X.SslSpec{}: Simple.ssl(lim,valid,cap)
    case X.PassSpec{X.Buf{+n,+t}}:
      (store,(clean,(room,part))) = valid
      Auth.password(n,t,lim,store,clean,room,part,cap)
    case X.InitialSpec{X.Buf{+n,+t},X.Buf{+m,+u}}:
      (mech,(data,(clean,(nonnull,(room,(space,(name_room,data_room))))))) = valid
      Auth.initial(n,t,m,u,lim,mech,data,clean,nonnull,room,space,name_room,data_room,cap)
    case X.ReplySpec{X.Buf{+n,+t}}:
      (store,room) = valid
      Auth.response(n,t,lim,store,room,cap)
    case X.ParseSpec{+phase,X.Buf{+n,+t},X.Buf{+q,+u},+xs}:
      (ns,(qs,(cn,(cq,((count,narrow),(room,(space,(nr,(qr,(xr,head)))))))))) = valid
      Parse.roundtrip(phase,lim,n,t,q,u,xs,ns,qs,cn,cq,count,narrow,room,space,nr,qr,xr,head,cap)
    case X.BindSpec{+phase,X.Buf{+n,+t},X.Buf{+q,+u},+fs,+ps,+rs}:
      X.BindDomain{ns,qs,cn,cq,fv,pv,rv,fc,pc,rc,f16,p16,r16,room,space,pr,sr,header,fr,vr,rr} = valid
      Bind.roundtrip(phase,lim,n,t,q,u,fs,ps,rs,ns,qs,cn,cq,fv,pv,rv,fc,pc,rc,f16,p16,r16,room,space,pr,sr,header,fr,vr,rr,cap)
    case X.KindSpec{+phase,+close,+k,X.Buf{+n,+t}}:
      (+store,(clean,(ok,(narrow,(room,(space,(name_room,byte_room))))))) = valid
      Kind.roundtrip(close,phase,k,n,t,lim,store,clean,ok,narrow,room,Kind.image(k,n,t,lim,store,space,name_room,byte_room,cap),cap)
    case X.ExecSpec{+phase,X.Buf{+n,+t},+max}:
      (store,(clean,(room,(space,(name_room,word_room))))) = valid
      Simple.execute(phase,n,t,max,lim,store,clean,room,space,name_room,word_room,cap)
    case X.SyncSpec{+phase}: Simple.sync(phase,lim,valid,cap)
    case X.TermSpec{+phase}: Simple.terminate(phase,lim,valid,cap)

def legal(+mode: U32,-m: C.Front,+lim: Nat,domain: X.LegalFront<mode,m,lim>,cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(mode,C.encode(m)) == Some{m} : Maybe<&1,C.Front>}:
  X.LegalFront{+spec,kind,shape,valid} = domain
  %kind : {C.decode.front(_,C.encode(m)) == Some{m} : Maybe<&1,C.Front>}
  %shape : {C.decode.front(X.phase(spec),C.encode(_)) == Some{_} : Maybe<&1,C.Front>}
  cases(spec,lim,valid,cap)
