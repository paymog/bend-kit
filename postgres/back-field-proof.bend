import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as V
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./startup-wire-model.bend as Start
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type FieldSpec is Data:
  FieldSpec{n: U32,t: T.Tree<U32>,table: U32,column: U32,oid: U32,width: U32,modifier: U32,format: U32}

def value(f: FieldSpec) -> C.Field:
  FieldSpec{n,t,tab,col,oid,sz,mod,fmt} = f
  C.Field{K.bytes(n,t),tab,col,oid,sz,mod,fmt}

def raw(f: FieldSpec) -> String:
  FieldSpec{n,t,tab,col,oid,sz,mod,fmt} = f
  Start.cstr(n,t) ++ (E.m32(tab) ++ (E.m16(col) ++ (E.m32(oid) ++ (E.m16(sz) ++ (E.m32(mod) ++ E.m16(fmt))))))

def encoded(f: FieldSpec) -> B.Bytes:
  FieldSpec{n,t,tab,col,oid,sz,mod,fmt} = f
  B.concat([C.cstr.enc(K.bytes(n,t)),C.be32(tab),C.be16(col),C.be32(oid),C.be16(sz),C.be32(mod),C.be16(fmt)])

def readable(f: FieldSpec,+lim: Nat) -> Type:
  FieldSpec{n,t,_,col,_,sz,_,fmt} = f
  K.Store<n,t,lim> & Z.NulFree(F.octets(n,t)) & {U32.shrn(col,16n) == 0 : U32} & {U32.shrn(sz,16n) == 0 : U32} & {U32.shrn(fmt,16n) == 0 : U32}

def legal(f: FieldSpec,+lim: Nat) -> Type:
  FieldSpec{n,t,_,col,_,sz,_,fmt} = f
  K.Store<n,t,lim> & Z.NulFree(F.octets(n,t)) & {U32.shrn(col,16n) == 0 : U32} & {U32.shrn(sz,16n) == 0 : U32} & {U32.shrn(fmt,16n) == 0 : U32} &
    N.lt(Nat.add(U32.to_nat(n),4n),lim) & N.lt(Nat.add(String.length(raw(f)),3n),lim)

def image(+f: FieldSpec,+lim: Nat,proof: legal(f,lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<encoded(f),raw(f),lim> & readable(f,lim):
  FieldSpec{+n,+t,+tab,+col,+oid,+sz,+mod,+fmt} = f
  (+dst,(clean,(c16,(s16,(f16,(room,fit)))))) = proof
  -a = C.cstr.enc(K.bytes(n,t))
  -b = C.be32(tab)
  -c = C.be16(col)
  -d = C.be32(oid)
  -e = C.be16(sz)
  -g = C.be32(mod)
  -h = C.be16(fmt)
  +pa = Start.cstr(n,t)
  +pb = E.m32(tab)
  +pc = E.m16(col)
  +pd = E.m32(oid)
  +pe = E.m16(sz)
  +pg = E.m32(mod)
  +ph = E.m16(fmt)
  +small = N.lt_of_le_of_lt(5n,7n,lim,{==},headroom)
  (I.concat([a,b,c,d,e,g,h],raw(f),lim,
    I.cons(a,[b,c,d,e,g,h],pa,pb ++ (pc ++ (pd ++ (pe ++ (pg ++ ph)))),lim,Enc.cstr(n,t,lim,dst,room,cap),
      I.cons(b,[c,d,e,g,h],pb,pc ++ (pd ++ (pe ++ (pg ++ ph))),lim,I.be32(tab,lim,headroom,cap),
        I.cons(c,[d,e,g,h],pc,pd ++ (pe ++ (pg ++ ph)),lim,I.be16(col,lim,small,cap),
          I.cons(d,[e,g,h],pd,pe ++ (pg ++ ph),lim,I.be32(oid,lim,headroom,cap),
            I.cons(e,[g,h],pe,pg ++ ph,lim,I.be16(sz,lim,small,cap),
              I.cons(g,[h],pg,ph,lim,I.be32(mod,lim,headroom,cap),I.singleton(h,ph,lim,I.be16(fmt,lim,small,cap)))))))),fit,cap),
    (dst,clean,c16,s16,f16))

def fmt_done(+l: U32,+t: T.Tree<U32>,+e: U32,+ok: Bool,+rest: String,-name: B.Bytes,+tab: U32,+col: U32,+oid: U32,+sz: U32,+mod: U32,+fmt: U32,-r: C.Cur & U32,
  read: D.Read<U32,l,t,e,ok,r,fmt,rest>) -> D.Read<C.Field,l,t,e,ok,C.fd.g(name,tab,col,oid,sz,mod,r),C.Field{name,tab,col,oid,sz,mod,fmt},rest>:
  D.bind(U32,C.Field,l,t,e,ok,r,fmt,rest,x => C.fd.g(name,tab,col,oid,sz,mod,x),C.Field{name,tab,col,oid,sz,mod,fmt},rest,read,
    j => q => D.returned(C.Field,l,t,j,e,ok,C.Field{name,tab,col,oid,sz,mod,fmt},rest,q))

def read(+f: FieldSpec,+lim: Nat,valid: readable(f,lim)) ->
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+ok: Bool -> @+r: String -> K.Store<l,t,lim> -> K.Span<l,t,i,e,raw(f) ++ r> ->
    D.Read<C.Field,l,t,e,ok,C.field(K.cur(l,t,i,e,ok)),value(f),r>:
  FieldSpec{+n,+u,+tab,+col,+oid,+sz,+mod,+fmt} = f
  (dst,(clean,(c16,(s16,f16)))) = valid
  l => t => i => e => ok => r => +store => span =>
    +sf = E.m16(fmt) ++ r
    +sm = E.m32(mod) ++ sf
    +ss = E.m16(sz) ++ sm
    +so = E.m32(oid) ++ ss
    +sc = E.m16(col) ++ so
    +st = E.m32(tab) ++ sc
    -nm = K.bytes(n,u)
    -out = value(f)
    D.bind(B.Bytes,C.Field,l,t,e,ok,C.cstr(K.cur(l,t,i,e,ok)),nm,st,C.fd.a,out,r,
      D.cstr(l,t,i,e,ok,n,u,st,lim,store,dst,D.transport(l,t,i,e,raw(f) ++ r,Start.cstr(n,u) ++ st,
        P.append_assoc(Start.cstr(n,u),E.m32(tab) ++ (E.m16(col) ++ (E.m32(oid) ++ (E.m16(sz) ++ (E.m32(mod) ++ E.m16(fmt))))),r),span),clean),j => tj =>
        D.bind(U32,C.Field,l,t,e,ok,C.uint(K.cur(l,t,j,e,ok),4),tab,sc,C.fd.b(nm),out,r,
          V.u32(l,t,j,e,ok,sc,lim,tab,store,tj),k => tk =>
            D.bind(U32,C.Field,l,t,e,ok,C.uint(K.cur(l,t,k,e,ok),2),col,so,C.fd.c(nm,tab),out,r,
              V.u16(l,t,k,e,ok,so,lim,col,store,tk,c16),m => tm =>
                D.bind(U32,C.Field,l,t,e,ok,C.uint(K.cur(l,t,m,e,ok),4),oid,ss,C.fd.d(nm,tab,col),out,r,
                  V.u32(l,t,m,e,ok,ss,lim,oid,store,tm),o => to =>
                    D.bind(U32,C.Field,l,t,e,ok,C.uint(K.cur(l,t,o,e,ok),2),sz,sm,C.fd.e(nm,tab,col,oid),out,r,
                      V.u16(l,t,o,e,ok,sm,lim,sz,store,to,s16),p => tp =>
                        D.bind(U32,C.Field,l,t,e,ok,C.uint(K.cur(l,t,p,e,ok),4),mod,sf,C.fd.f(nm,tab,col,oid,sz),out,r,
                          V.u32(l,t,p,e,ok,sf,lim,mod,store,tp),q => tq =>
                            fmt_done(l,t,e,ok,r,nm,tab,col,oid,sz,mod,fmt,C.uint(K.cur(l,t,q,e,ok),2),V.u16(l,t,q,e,ok,r,lim,fmt,store,tq,f16))))))))
