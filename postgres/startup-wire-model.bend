import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./encode-fields-proof.bend as Enc
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type StartupPair is Data:
  StartupPair{name_len: U32,name_tree: T.Tree<U32>,value_len: U32,value_tree: T.Tree<U32>}

def Params() -> Data: List<&2,StartupPair>
def cstr(+n: U32,+t: T.Tree<U32>) -> String: F.octets(n,t) ++ C.nul()

def prefix(v: StartupPair) -> String:
  StartupPair{n,t,m,u} = v
  cstr(n,t) ++ cstr(m,u)

def text(xs: Params()) -> String:
  match xs:
    case Nil{}: C.nul()
    case Con{v,tail}: prefix(v) ++ text(tail)

def param(v: StartupPair) -> C.Param:
  StartupPair{n,t,m,u} = v
  C.Param{K.bytes(n,t),K.bytes(m,u)}

def values(xs: Params()) -> List<&1,C.Param>:
  match xs:
    case Nil{}: Nil{}
    case Con{v,tail}: Con{param(v),values(tail)}

def count(xs: Params()) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,tail}: 1n+count(tail)

def legal(v: StartupPair,+lim: Nat) -> Type:
  StartupPair{n,t,m,u} = v
  K.Store<n,t,lim> & K.Store<m,u,lim> & {U32.is_eq(n,0) == False{} : Bool} &
    Z.NulFree(F.octets(n,t)) & Z.NulFree(F.octets(m,u)) & N.lt(Nat.add(U32.to_nat(n),4n),lim) & N.lt(Nat.add(U32.to_nat(m),4n),lim) &
    N.lt(Nat.add(String.length(prefix(v)),3n),lim)

def all(xs: Params(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{v,tail}: legal(v,lim) & all(tail,lim)

def encode(v: StartupPair) -> B.Bytes:
  StartupPair{n,t,m,u} = v
  B.append(C.cstr.enc(K.bytes(n,t)),C.cstr.enc(K.bytes(m,u)))

def readable(v: StartupPair,+lim: Nat) -> Type:
  StartupPair{n,t,m,u} = v
  K.Store<n,t,lim> & K.Store<m,u,lim> & {U32.is_eq(n,0) == False{} : Bool} & Z.NulFree(F.octets(n,t)) & Z.NulFree(F.octets(m,u))

def readable_list(xs: Params(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{v,tail}: readable(v,lim) & readable_list(tail,lim)

def piece(+n: U32,+t: T.Tree<U32>,+m: U32,+u: T.Tree<U32>,+lim: Nat,ns: K.Store<n,t,lim>,ms: K.Store<m,u,lim>,
  nr: N.lt(Nat.add(U32.to_nat(n),4n),lim),mr: N.lt(Nat.add(U32.to_nat(m),4n),lim),
  room: N.lt(Nat.add(String.length(cstr(n,t) ++ cstr(m,u)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<encode(StartupPair{n,t,m,u}),cstr(n,t) ++ cstr(m,u),lim>:
  I.append(C.cstr.enc(K.bytes(n,t)),C.cstr.enc(K.bytes(m,u)),cstr(n,t),cstr(m,u),lim,
    Enc.cstr(n,t,lim,ns,nr,cap),Enc.cstr(m,u,lim,ms,mr,cap),room)

def prepare_cons(+n: U32,+t: T.Tree<U32>,+m: U32,+u: T.Tree<U32>,+tail: Params(),+lim: Nat,domain: legal(StartupPair{n,t,m,u},lim),cap: N.le(lim,L.pow2(32n)),
  prep: I.Pieces<C.params.enc(values(tail)),text(tail),lim> & readable_list(tail,lim)) ->
  I.Pieces<C.params.enc(values(Con{StartupPair{n,t,m,u},tail})),text(Con{StartupPair{n,t,m,u},tail}),lim> & readable_list(Con{StartupPair{n,t,m,u},tail},lim):
  (+ns,(+ms,(nz,(cn,(cv,(nr,(mr,fit))))))) = domain
  (parts,vd) = prep
  +v : StartupPair = StartupPair{n,t,m,u}
  (I.cons(encode(v),C.params.enc(values(tail)),prefix(v),text(tail),lim,piece(n,t,m,u,lim,ns,ms,nr,mr,fit,cap),parts),
    ((ns,ms,nz,cn,cv),vd))

def prepare(+xs: Params(),+lim: Nat,domain: all(xs,lim),+room: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Pieces<C.params.enc(values(xs)),text(xs),lim> & readable_list(xs,lim):
  match xs:
    case Nil{}: (I.singleton(C.byte1(0),C.nul(),lim,I.byte(0,lim,room,cap)),Unit{})
    case Con{StartupPair{+n,+t,+m,+u},+tail}:
      (head,rest) = domain
      prepare_cons(n,t,m,u,tail,lim,head,cap,prepare(tail,lim,rest,room,cap))

def head_room(+s: String) -> N.le(1n,String.length(s ++ C.nul())):
  %Equal.sym(Nat,String.length(s ++ C.nul()),Nat.add(String.length(s),1n),P.length_append(s,C.nul())) : N.le(1n,_)
  N.le_add_left(1n,String.length(s))

def enough(xs: Params()) -> N.le(count(xs),String.length(text(xs))):
  match xs:
    case Nil{}: {==}
    case Con{StartupPair{+n,+t,+m,+u},+tail}:
      +ls = F.octets(n,t)
      +a = cstr(n,t)
      +b = cstr(m,u)
      +c = text(tail)
      %Equal.sym(Nat,String.length((a ++ b) ++ c),Nat.add(String.length(a ++ b),String.length(c)),P.length_append(a ++ b,c)) : N.le(1n+count(tail),_)
      %Equal.sym(Nat,String.length(a ++ b),Nat.add(String.length(a),String.length(b)),P.length_append(a,b)) : N.le(1n+count(tail),Nat.add(_,String.length(c)))
      N.add_le_add(1n,count(tail),Nat.add(String.length(a),String.length(b)),String.length(c),
        N.le_trans(1n,String.length(a),Nat.add(String.length(a),String.length(b)),head_room(ls),N.le_add_right(String.length(a),String.length(b))),
        enough(tail))
