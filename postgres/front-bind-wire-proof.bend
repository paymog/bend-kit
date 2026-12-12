import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-front-frame-proof.bend as Phase
import ./front-wire-proof.bend as Fr
import ./front-parse-wire-proof.bend as Parse
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./encode-lanes-proof.bend as E
import ./counted-words-proof.bend as W
import ./counted-columns-proof.bend as Col
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def formats(+xs: List<&2,U32>) -> String: E.m16(W.count32(xs)) ++ W.text(False{},xs)
def lists(+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>) -> String: formats(fs) ++ (Col.wire(ps) ++ formats(rs))
def body(+n: U32,+t: T.Tree<U32>,+q: U32,+u: T.Tree<U32>,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>) -> String:
  Parse.cstr(n,t) ++ (Parse.cstr(q,u) ++ lists(fs,ps,rs))

def FormatRead(+xs: List<&2,U32>,+lim: Nat) -> Type:
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+r: String -> K.Store<l,t,lim> -> K.Span<l,t,i,e,formats(xs) ++ r> ->
  D.Read<List<&1,U32>,l,t,e,True{},C.list16(~U32,~C.u16s,K.cur(l,t,i,e,True{})),W.values(xs),r>

def format_read(+xs: List<&2,U32>,+lim: Nat,width: {U32.to_nat(W.count32(xs)) == W.length(xs) : Nat},narrow: {U32.shrn(W.count32(xs),16n) == 0 : U32},plan: W.Plan<False{},xs,lim>) -> FormatRead(xs,lim):
  l => t => i => e => r => store => span =>
    W.list_read(~False{},xs,W.count32(xs),lim,l,t,i,e,True{},r,store,width,narrow,
      D.transport(l,t,i,e,formats(xs) ++ r,E.m16(W.count32(xs)) ++ (W.text(False{},xs) ++ r),P.append_assoc(E.m16(W.count32(xs)),W.text(False{},xs),r),span),plan)

def result(+l: U32,+t: T.Tree<U32>,+e: U32,-p: B.Bytes,-s: B.Bytes,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  -r: C.Cur & List<&1,U32>,read: D.Read<List<&1,U32>,l,t,e,True{},r,W.values(rs),SNil{}>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.bind.e(p,s,W.values(fs),Col.values(ps),r),C.Bind{p,s,fs,Col.values(ps),rs},SNil{}>:
  %W.dup(fs) : D.Read<C.Front,l,t,e,True{},C.fe.bind.e(p,s,W.values(fs),Col.values(ps),r),C.Bind{p,s,_,Col.values(ps),rs},SNil{}>
  %W.dup(rs) : D.Read<C.Front,l,t,e,True{},C.fe.bind.e(p,s,W.values(fs),Col.values(ps),r),C.Bind{p,s,C.dup(W.values(fs)),Col.values(ps),_},SNil{}>
  D.bind(List<&1,U32>,C.Front,l,t,e,True{},r,W.values(rs),SNil{},z => C.fe.bind.e(p,s,W.values(fs),Col.values(ps),z),C.Bind{p,s,C.dup(W.values(fs)),Col.values(ps),C.dup(W.values(rs))},SNil{},read,
    j => q => D.returned(C.Front,l,t,j,e,True{},C.Bind{p,s,C.dup(W.values(fs)),Col.values(ps),C.dup(W.values(rs))},SNil{},q))

def arguments(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-p: B.Bytes,-s: B.Bytes,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  +store: K.Store<l,t,lim>,dr: Col.ReadList(ps,lim),rr: FormatRead(rs,lim),span: K.Span<l,t,i,e,Col.wire(ps) ++ formats(rs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.bind.d(p,s,W.values(fs),C.list16(~Col.Val(),~C.col,K.cur(l,t,i,e,True{}))),C.Bind{p,s,fs,Col.values(ps),rs},SNil{}>:
  D.bind(List<&1,Col.Val()>,C.Front,l,t,e,True{},C.list16(~Col.Val(),~C.col,K.cur(l,t,i,e,True{})),Col.values(ps),formats(rs),x => C.fe.bind.d(p,s,W.values(fs),x),C.Bind{p,s,fs,Col.values(ps),rs},SNil{},
    dr(l,t,i,e,True{},formats(rs),store,span),j => q => result(l,t,e,p,s,fs,ps,rs,C.list16(~U32,~C.u16s,K.cur(l,t,j,e,True{})),
      rr(l,t,j,e,SNil{},store,(%Equal.sym(String,formats(rs) ++ SNil{},formats(rs),P.append_nil(formats(rs))) : K.Span<l,t,j,e,_>; q))))

def lists_read(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-p: B.Bytes,-s: B.Bytes,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  +store: K.Store<l,t,lim>,fr: FormatRead(fs,lim),dr: Col.ReadList(ps,lim),rr: FormatRead(rs,lim),span: K.Span<l,t,i,e,lists(fs,ps,rs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.bind.c(p,s,C.list16(~U32,~C.u16s,K.cur(l,t,i,e,True{}))),C.Bind{p,s,fs,Col.values(ps),rs},SNil{}>:
  +tail = Col.wire(ps) ++ formats(rs)
  D.bind(List<&1,U32>,C.Front,l,t,e,True{},C.list16(~U32,~C.u16s,K.cur(l,t,i,e,True{})),W.values(fs),tail,x => C.fe.bind.c(p,s,x),C.Bind{p,s,fs,Col.values(ps),rs},SNil{},
    fr(l,t,i,e,tail,store,span),j => q => arguments(l,t,j,e,lim,p,s,fs,ps,rs,store,dr,rr,q))

def statement(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-p: B.Bytes,+n: U32,+u: T.Tree<U32>,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  +store: K.Store<l,t,lim>,stmt: K.Store<n,u,lim>,clean: Z.NulFree(F.octets(n,u)),fr: FormatRead(fs,lim),dr: Col.ReadList(ps,lim),rr: FormatRead(rs,lim),
  span: K.Span<l,t,i,e,Parse.cstr(n,u) ++ lists(fs,ps,rs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.bind.b(p,C.cstr(K.cur(l,t,i,e,True{}))),C.Bind{p,K.bytes(n,u),fs,Col.values(ps),rs},SNil{}>:
  +tail = lists(fs,ps,rs)
  D.bind(B.Bytes,C.Front,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,u),tail,x => C.fe.bind.b(p,x),C.Bind{p,K.bytes(n,u),fs,Col.values(ps),rs},SNil{},
    D.cstr(l,t,i,e,True{},n,u,tail,lim,store,stmt,span,clean),j => q => lists_read(l,t,j,e,lim,p,K.bytes(n,u),fs,ps,rs,store,fr,dr,rr,q))

def portal(+mode: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,+n: U32,+a: T.Tree<U32>,+q: U32,+b: T.Tree<U32>,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  +store: K.Store<l,t,lim>,pt: K.Store<n,a,lim>,stmt: K.Store<q,b,lim>,cp: Z.NulFree(F.octets(n,a)),cs: Z.NulFree(F.octets(q,b)),
  fr: FormatRead(fs,lim),dr: Col.ReadList(ps,lim),rr: FormatRead(rs,lim),span: K.Span<l,t,i,e,body(n,a,q,b,fs,ps,rs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.tagged(66,mode,K.cur(l,t,i,e,True{})),C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs},SNil{}>:
  +tail = Parse.cstr(q,b) ++ lists(fs,ps,rs)
  D.bind(B.Bytes,C.Front,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,a),tail,C.fe.bind.a,C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs},SNil{},
    D.cstr(l,t,i,e,True{},n,a,tail,lim,store,pt,span,cp),j => v => statement(l,t,j,e,lim,K.bytes(n,a),q,b,fs,ps,rs,store,stmt,cs,fr,dr,rr,v))

def frame(+phase: Phase.Mode,+lim: Nat,+n: U32,+a: T.Tree<U32>,+q: U32,+b: T.Tree<U32>,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  +pt: K.Store<n,a,lim>,+stmt: K.Store<q,b,lim>,cp: Z.NulFree(F.octets(n,a)),cs: Z.NulFree(F.octets(q,b)),
  fr: FormatRead(fs,lim),rr: FormatRead(rs,lim),room: N.lt(Nat.add(String.length(body(n,a,q,b,fs,ps,rs)),8n),lim),
  space: N.lt(Nat.add(String.length(body(n,a,q,b,fs,ps,rs)),3n),lim),pr: N.lt(Nat.add(U32.to_nat(n),4n),lim),sr: N.lt(Nat.add(U32.to_nat(q),4n),lim),
  +header: N.lt(7n,lim),froom: N.lt(Nat.add(String.length(formats(fs)),3n),lim),rroom: N.lt(Nat.add(String.length(formats(rs)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  cols: I.Encoded<C.n16(C.values(Col.values(ps))),Col.wire(ps),lim> & Col.ReadList(ps,lim)) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs})) ==
    Some{C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs}} : Maybe<&1,C.Front>}:
  (values,dr) = cols
  -p = C.cstr.enc(K.bytes(n,a))
  -s = C.cstr.enc(K.bytes(q,b))
  -fmt = C.n16(C.be16s(fs))
  -val = C.n16(C.values(Col.values(ps)))
  -res = C.n16(C.be16s(rs))
  +sp = Parse.cstr(n,a)
  +ss = Parse.cstr(q,b)
  +sf = formats(fs)
  +sv = Col.wire(ps)
  +srx = formats(rs)
  Fr.body(phase,66,lim,C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs},B.concat([p,s,fmt,val,res]),body(n,a,q,b,fs,ps,rs),room,cap,
    l => t => i => e => store => span => portal(Phase.mode(phase),l,t,i,e,lim,n,a,q,b,fs,ps,rs,store,pt,stmt,cp,cs,fr,dr,rr,span),
    I.concat([p,s,fmt,val,res],body(n,a,q,b,fs,ps,rs),lim,
      I.cons(p,[s,fmt,val,res],sp,ss ++ lists(fs,ps,rs),lim,Enc.cstr(n,a,lim,pt,pr,cap),
        I.cons(s,[fmt,val,res],ss,lists(fs,ps,rs),lim,Enc.cstr(q,b,lim,stmt,sr,cap),
          I.cons(fmt,[val,res],sf,sv ++ srx,lim,W.image(False{},fs,lim,header,froom,cap),
            I.cons(val,[res],sv,srx,lim,values,I.singleton(res,srx,lim,W.image(False{},rs,lim,header,rroom,cap)))))),space,cap))

def roundtrip(+phase: Phase.Mode,+lim: Nat,+n: U32,+a: T.Tree<U32>,+q: U32,+b: T.Tree<U32>,+fs: List<&2,U32>,+ps: Col.Cells(),+rs: List<&2,U32>,
  pt: K.Store<n,a,lim>,stmt: K.Store<q,b,lim>,cp: Z.NulFree(F.octets(n,a)),cs: Z.NulFree(F.octets(q,b)),
  fvalid: W.fits(False{},fs),pvalid: Col.all(ps,lim),rvalid: W.fits(False{},rs),
  fcount: N.lt(W.length(fs),lim),pcount: N.lt(Col.length(ps),lim),rcount: N.lt(W.length(rs),lim),
  f16: {U32.shrn(W.count32(fs),16n) == 0 : U32},p16: {U32.shrn(Col.count(ps),16n) == 0 : U32},r16: {U32.shrn(W.count32(rs),16n) == 0 : U32},
  room: N.lt(Nat.add(String.length(body(n,a,q,b,fs,ps,rs)),8n),lim),space: N.lt(Nat.add(String.length(body(n,a,q,b,fs,ps,rs)),3n),lim),
  pr: N.lt(Nat.add(U32.to_nat(n),4n),lim),sr: N.lt(Nat.add(U32.to_nat(q),4n),lim),+header: N.lt(7n,lim),
  froom: N.lt(Nat.add(String.length(formats(fs)),3n),lim),vroom: N.lt(Nat.add(String.length(Col.wire(ps)),3n),lim),rroom: N.lt(Nat.add(String.length(formats(rs)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs})) ==
    Some{C.Bind{K.bytes(n,a),K.bytes(q,b),fs,Col.values(ps),rs}} : Maybe<&1,C.Front>}:
  frame(phase,lim,n,a,q,b,fs,ps,rs,pt,stmt,cp,cs,
    format_read(fs,lim,W.measured(fs,lim,fcount,cap),f16,W.plan(False{},fs,lim,fvalid)),
    format_read(rs,lim,W.measured(rs,lim,rcount,cap),r16,W.plan(False{},rs,lim,rvalid)),room,space,pr,sr,header,froom,rroom,cap,
    Col.prepare(ps,lim,Col.plan(ps,lim,pvalid,header,cap),N.lt_of_le_of_lt(5n,7n,lim,{==},header),vroom,cap,Col.counted(ps,lim,pcount,cap),p16))
