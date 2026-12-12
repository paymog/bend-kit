import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./decode-fields-proof.bend as D
import ./front-wire-proof.bend as Fr
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./encode-word-proof.bend as Ws
import ./feed-proof.bend as F
import ./startup-wire-model.bend as S
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as KNat
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def stopped(f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,-acc: List<&1,C.Param>,span: K.Span<l,t,i,e,SNil{}>) ->
  D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(f,C.Stop{K.cur(l,t,i,e,True{}),acc}),List.reverse(&1,C.Param,acc),SNil{}>:
  match f:
    case 0n: D.returned(List<&1,C.Param>,l,t,i,e,True{},List.reverse(&1,C.Param,acc),SNil{},span)
    case 1n+_: D.returned(List<&1,C.Param>,l,t,i,e,True{},List.reverse(&1,C.Param,acc),SNil{},span)

def finish(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,C.Param>,
  store: K.Store<l,t,lim>,room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,e,C.nul()>) ->
  D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(f,C.pr.read(acc,C.cstr(K.cur(l,t,i,e,True{})))),List.reverse(&1,C.Param,acc),SNil{}>:
  D.bind(B.Bytes,List<&1,C.Param>,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(0,Ws.seed()),SNil{},r => C.prs(f,C.pr.read(acc,r)),List.reverse(&1,C.Param,acc),SNil{},
    D.cstr(l,t,i,e,True{},0,Ws.seed(),SNil{},lim,store,K.Store{{==},room,cap},span,Unit{}),
    j => q => stopped(f,l,t,j,e,acc,q))

def go(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,-acc: List<&1,C.Param>,-answer: List<&1,C.Param>,
  nz: {U32.is_eq(n,0) == False{} : Bool},
  read: D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(f,C.pr.val(K.bytes(n,u),acc,C.cstr(K.cur(l,t,i,e,True{})))),answer,SNil{}>) ->
  D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(1n+f,C.pr.read(acc,(K.cur(l,t,i,e,True{}),K.bytes(n,u)))),answer,SNil{}>:
  %Equal.sym(Bool,U32.is_eq(n,0),False{},nz) :
    D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(1n+f,C.loop.pick(B.Bytes,C.Param,_,K.cur(l,t,i,e,True{}),K.bytes(n,u),acc)),answer,SNil{}>
  read

def params(+xs: S.Params(),+extra: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,C.Param>,
  +store: K.Store<l,t,lim>,valid: S.readable_list(xs,lim),+room: N.lt(3n,lim),+cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,e,S.text(xs)>) ->
  D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(Nat.add(S.count(xs),extra),C.pr.read(acc,C.cstr(K.cur(l,t,i,e,True{})))),List.reverse.go(&1,C.Param,acc,S.values(xs)),SNil{}>:
  match xs:
    case Nil{}: finish(extra,l,t,i,e,lim,acc,store,room,cap,span)
    case Con{S.StartupPair{+n,+u,+m,+v},+tail}:
      (head,rest) = valid
      (+ns,(+ms,(nz,(cn,cv)))) = head
      +a = S.cstr(n,u)
      +b = S.cstr(m,v)
      +s = S.text(tail)
      +f = Nat.add(S.count(tail),extra)
      -name = K.bytes(n,u)
      -value = K.bytes(m,v)
      -pair : C.Param = C.Param{name,value}
      -out = List.reverse.go(&1,C.Param,acc,Con{pair,S.values(tail)})
      D.bind(B.Bytes,List<&1,C.Param>,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),name,b ++ s,r => C.prs(1n+f,C.pr.read(acc,r)),out,SNil{},
        D.cstr(l,t,i,e,True{},n,u,b ++ s,lim,store,ns,D.transport(l,t,i,e,(a ++ b) ++ s,a ++ (b ++ s),P.append_assoc(a,b,s),span),cn),
        j => rest_text => go(f,l,t,j,e,n,u,acc,out,nz,
          D.bind(B.Bytes,List<&1,C.Param>,l,t,e,True{},C.cstr(K.cur(l,t,j,e,True{})),value,s,r => C.prs(f,C.pr.val(name,acc,r)),out,SNil{},
            D.cstr(l,t,j,e,True{},m,v,s,lim,store,ms,rest_text,cv),k => q =>
              params(tail,extra,l,t,k,e,lim,Con{pair,acc},store,rest,room,cap,q))))

def decode(+xs: S.Params(),+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,+store: K.Store<l,t,lim>,
  valid: S.readable_list(xs,lim),room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n)),+span: K.Span<l,t,i,e,S.text(xs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.pkt(196608,K.cur(l,t,i,e,True{})),C.Startup{S.values(xs)},SNil{}>:
  +n = S.count(xs)
  +s = S.text(xs)
  +extra = Nat.sub(String.length(s),n)
  +width = Cursor.left_width(l,t,i,e,s,span)
  -c = K.cur(l,t,i,e,True{})
  D.bind(List<&1,C.Param>,C.Front,l,t,e,True{},C.params.dec(c),S.values(xs),SNil{},r => C.one.f(List<&1,C.Param>,v => C.Startup{v},r),C.Startup{S.values(xs)},SNil{},
    (%Equal.sym(Nat,U32.to_nat(U32.sub(e,i)),String.length(s),width) : D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(_,C.pr.read(Nil{},C.cstr(c))),S.values(xs),SNil{}>;
     %KNat.add_sub(n,String.length(s),S.enough(xs)) : D.Read<List<&1,C.Param>,l,t,e,True{},C.prs(_,C.pr.read(Nil{},C.cstr(c))),S.values(xs),SNil{}>;
     params(xs,extra,l,t,i,e,lim,Nil{},store,valid,room,cap,span)),
    j => q => D.returned(C.Front,l,t,j,e,True{},C.Startup{S.values(xs)},SNil{},q))

def finish_packet(+xs: S.Params(),+lim: Nat,+room: N.lt(Nat.add(String.length(E.m32(196608) ++ S.text(xs)),7n),lim),
  area: N.lt(Nat.add(String.length(E.m32(196608) ++ S.text(xs)),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),
  ready: I.Pieces<C.params.enc(S.values(xs)),S.text(xs),lim> & S.readable_list(xs,lim)) ->
  {C.decode.front(0,C.encode(C.Startup{S.values(xs)})) == Some{C.Startup{S.values(xs)}} : Maybe<&1,C.Front>}:
  (parts,decode_domain) = ready
  +p = S.text(xs)
  +t = E.m32(196608)
  -ys = C.params.enc(S.values(xs))
  -wire : List<&1,B.Bytes> = Con{C.be32(196608),ys}
  Fr.startup(196608,lim,p,C.Startup{S.values(xs)},B.concat(wire),room,cap,
    l => u => i => e => src => span => decode(xs,l,u,i,e,lim,src,decode_domain,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap,span),
    I.concat(wire,t ++ p,lim,I.cons(C.be32(196608),ys,t,p,lim,I.be32(196608,lim,headroom,cap),
      parts),area,cap))

def roundtrip(+xs: S.Params(),+lim: Nat,domain: S.all(xs,lim),room: N.lt(Nat.add(String.length(E.m32(196608) ++ S.text(xs)),7n),lim),
  area: N.lt(Nat.add(String.length(E.m32(196608) ++ S.text(xs)),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(0,C.encode(C.Startup{S.values(xs)})) == Some{C.Startup{S.values(xs)}} : Maybe<&1,C.Front>}:
  finish_packet(xs,lim,room,area,headroom,cap,S.prepare(xs,lim,domain,N.lt_of_le_of_lt(4n,7n,lim,{==},headroom),cap))
