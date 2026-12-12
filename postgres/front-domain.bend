import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-front-frame-proof.bend as Phase
import ./front-auth-wire-proof.bend as Auth
import ./front-simple-wire-proof.bend as Simple
import ./front-kind-wire-proof.bend as Kind
import ./front-parse-wire-proof.bend as Parse
import ./front-bind-wire-proof.bend as Bind
import ./startup-wire-model.bend as Start
import ./startup-wire-proof.bend as Startup
import ./counted-columns-proof.bend as Col
import ./counted-words-proof.bend as W
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Buffer is Data:
  Buf{len: U32,tree: T.Tree<U32>}

def bytes(b: Buffer) -> B.Bytes:
  Buf{n,t} = b
  K.bytes(n,t)

def text(b: Buffer) -> String:
  Buf{n,t} = b
  F.octets(n,t)

def packed(b: Buffer,+lim: Nat) -> Data:
  Buf{n,t} = b
  K.Store<n,t,lim>

def room(b: Buffer,+extra: Nat,+lim: Nat) -> Data:
  Buf{n,_} = b
  N.lt(Nat.add(U32.to_nat(n),extra),lim)

def clean(b: Buffer) -> Type: Z.NulFree(text(b))

def width(+s: String,+extra: Nat,+lim: Nat) -> Data: N.lt(Nat.add(String.length(s),extra),lim)

def cstr(b: Buffer) -> String: text(b) ++ C.nul()

def lng(b: Buffer) -> U32:
  Buf{n,_} = b
  n

def column(+b: Buffer) -> String: E.m32(lng(b)) ++ text(b)

type FrontSpec is Data:
  StartSpec{ps: Start.Params()}
  SslSpec{}
  PassSpec{p: Buffer}
  InitialSpec{m: Buffer,d: Buffer}
  ReplySpec{d: Buffer}
  ParseSpec{phase: Phase.Mode,n: Buffer,q: Buffer,xs: List<&2,U32>}
  BindSpec{phase: Phase.Mode,p: Buffer,s: Buffer,fs: List<&2,U32>,ps: Col.Cells(),rs: List<&2,U32>}
  KindSpec{phase: Phase.Mode,close: Bool,k: U32,n: Buffer}
  ExecSpec{phase: Phase.Mode,p: Buffer,max: U32}
  SyncSpec{phase: Phase.Mode}
  TermSpec{phase: Phase.Mode}

def phase(x: FrontSpec) -> U32:
  match x:
    case StartSpec{_}: 0
    case SslSpec{}: 0
    case PassSpec{_}: 1
    case InitialSpec{_,_}: 2
    case ReplySpec{_}: 3
    case ParseSpec{m,_,_,_}: Phase.mode(m)
    case BindSpec{m,_,_,_,_,_}: Phase.mode(m)
    case KindSpec{m,_,_,_}: Phase.mode(m)
    case ExecSpec{m,_,_}: Phase.mode(m)
    case SyncSpec{m}: Phase.mode(m)
    case TermSpec{m}: Phase.mode(m)

def message(x: FrontSpec) -> C.Front:
  match x:
    case StartSpec{ps}: C.Startup{Start.values(ps)}
    case SslSpec{}: C.SSLRequest{}
    case PassSpec{p}: C.Password{bytes(p)}
    case InitialSpec{m,d}: C.SASLInitial{bytes(m),bytes(d)}
    case ReplySpec{d}: C.SASLResponse{bytes(d)}
    case ParseSpec{_,n,q,xs}: C.Parse{bytes(n),bytes(q),xs}
    case BindSpec{_,p,s,fs,ps,rs}: C.Bind{bytes(p),bytes(s),fs,Col.values(ps),rs}
    case KindSpec{_,c,k,n}: Kind.message(c,k,bytes(n))
    case ExecSpec{_,p,max}: C.Execute{bytes(p),max}
    case SyncSpec{_}: C.Sync{}
    case TermSpec{_}: C.Terminate{}

def count_words(xs: List<&2,U32>,+lim: Nat) -> Type:
  N.lt(W.length(xs),lim) & {U32.shrn(W.count32(xs),16n) == 0 : U32}

type BindDomain<-p: Buffer,-s: Buffer,-fs: List<&2,U32>,-ps: Col.Cells(),-rs: List<&2,U32>,-lim: Nat> is Type:
  BindDomain{pc: packed(p,lim),sc: packed(s,lim),pn: clean(p),sn: clean(s),fv: W.fits(False{},fs),pv: Col.all(ps,lim),rv: W.fits(False{},rs),
    fc: N.lt(W.length(fs),lim),pcount: N.lt(Col.length(ps),lim),rc: N.lt(W.length(rs),lim),
    f16: {U32.shrn(W.count32(fs),16n) == 0 : U32},p16: {U32.shrn(Col.count(ps),16n) == 0 : U32},r16: {U32.shrn(W.count32(rs),16n) == 0 : U32},
    frame_room: width(cstr(p) ++ (cstr(s) ++ Bind.lists(fs,ps,rs)),8n,lim),body_room: width(cstr(p) ++ (cstr(s) ++ Bind.lists(fs,ps,rs)),3n,lim),
    pr: room(p,4n,lim),sr: room(s,4n,lim),header: N.lt(7n,lim),fr: width(Bind.formats(fs),3n,lim),vr: width(Col.wire(ps),3n,lim),rr: width(Bind.formats(rs),3n,lim)}

def domain(x: FrontSpec,+lim: Nat) -> Type:
  match x:
    case StartSpec{+ps}:
      +s = E.m32(196608) ++ Start.text(ps)
      Start.all(ps,lim) & width(s,7n,lim) & width(s,3n,lim) & N.lt(7n,lim)
    case SslSpec{}: N.lt(11n,lim)
    case PassSpec{+p}: packed(p,lim) & clean(p) & width(cstr(p),8n,lim) & room(p,4n,lim)
    case InitialSpec{+m,+d}:
      +s = cstr(m) ++ column(d)
      packed(m,lim) & packed(d,lim) & clean(m) & {U32.is_eq(lng(d),4294967295) == False{} : Bool} &
        width(s,8n,lim) & width(s,3n,lim) & room(m,4n,lim) & room(d,7n,lim)
    case ReplySpec{+d}: packed(d,lim) & width(text(d),8n,lim)
    case ParseSpec{_,+n,+q,+xs}:
      +s = cstr(n) ++ (cstr(q) ++ Parse.oids(xs))
      packed(n,lim) & packed(q,lim) & clean(n) & clean(q) & count_words(xs,lim) &
        width(s,8n,lim) & width(s,3n,lim) & room(n,4n,lim) & room(q,4n,lim) & width(Parse.oids(xs),3n,lim) & N.lt(7n,lim)
    case BindSpec{_,p,s,fs,ps,rs}: BindDomain<p,s,fs,ps,rs,lim>
    case KindSpec{_,_,+k,Buf{+n,+t}}:
      +s = Kind.wire(k,n,t)
      K.Store<n,t,lim> & Z.NulFree(F.octets(n,t)) & {Kind.flag(k) == True{} : Bool} & {B.b8(k) == k : U32} &
        width(s,8n,lim) & width(s,3n,lim) & N.lt(Nat.add(U32.to_nat(n),4n),lim) & N.lt(4n,lim)
    case ExecSpec{_,Buf{+n,+t},+max}:
      +s = Simple.exec_text(n,t,max)
      K.Store<n,t,lim> & Z.NulFree(F.octets(n,t)) & width(s,8n,lim) & width(s,3n,lim) & N.lt(Nat.add(U32.to_nat(n),4n),lim) & N.lt(7n,lim)
    case SyncSpec{_}: N.lt(8n,lim)
    case TermSpec{_}: N.lt(8n,lim)

type LegalFront<-mode: U32,-m: C.Front,-lim: Nat> is Type:
  LegalFront{spec: FrontSpec,kind: {phase(spec) == mode : U32},shape: {message(spec) == m : C.Front},valid: domain(spec,lim)}
