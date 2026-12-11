import Base
import ./pure.bend as D
import ./packet-view-proof.bend as V
import ./packet-cursor-proof.bend as C
import ../http2/frame-header-proof.bend as H
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join(+hi: U32,+lo: U32) -> U32:
  U32.or(U32.shln(hi,8n),lo)

def join.low(+v: U32) -> {join(U32.shrn(v,8n),Bytes.b8(v)) == v : U32}:
  %F.high_field(8,v,{==}) : {join(U32.shrn(v,8n),_) == v : U32}
  F.u32_recombine_right(8n,24n,v,{==})

def msb.exact(+v: U32) -> {Bytes.b8(U32.shrn(v,24n)) == U32.shrn(v,24n) : U32}:
  +h = U32.shrn(v,24n)
  +l = Bytes.b8(h)
  Equal.trans(U32,l,U32.or(0,l),h,Equal.sym(U32,U32.or(0,l),l,F.u32_zero_or(l)),
    (%F.shrn_shrn_zero(24n,8n,v,{==}) : {join(_,l) == h : U32}; join.low(h)))

def value(+ip: U32) -> {C.fold(P.mask(D.response.rdata(ip)),0) == ip : U32}:
  +q = U32.shrn(ip,8n)
  +r = U32.shrn(ip,16n)
  +s = U32.shrn(ip,24n)
  %Equal.sym(U32,U32.or(0,Bytes.b8(s)),Bytes.b8(s),F.u32_zero_or(Bytes.b8(s))) :
    {join(join(join(_,Bytes.b8(r)),Bytes.b8(q)),Bytes.b8(ip)) == ip : U32}
  %Equal.sym(U32,Bytes.b8(s),s,msb.exact(ip)) : {join(join(join(_,Bytes.b8(r)),Bytes.b8(q)),Bytes.b8(ip)) == ip : U32}
  %Equal.sym(U32,join(s,Bytes.b8(r)),r,join.low(r)) : {join(join(_,Bytes.b8(q)),Bytes.b8(ip)) == ip : U32}
  %Equal.sym(U32,join(r,Bytes.b8(q)),q,join.low(q)) : {join(_,Bytes.b8(ip)) == ip : U32}
  join.low(ip)

def end.room(+a: Nat,+len: Nat,e: {a == len : Nat}) -> N.le(a,len):
  %Equal.sym(Nat,a,len,e) : N.le(_,len)
  N.le_refl(len)

def reached(+n: U32,+i: U32,e: V.End(n,i,"\u{0}\u{0}\u{0}\u{0}")) -> {U32.add(i,4) == n : U32}:
  +end = U32.add(i,4)
  +p = U32.to_nat(end)
  L.u32_to_nat_inj(end,n,
    (%N.add_zero(p) : {_ == U32.to_nat(n) : Nat}; V.next.end(n,i,4,"\u{0}\u{0}\u{0}\u{0}","",{==},e)))

def region.read(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  fit: {Bytes.Cursor.fits(n,i,i,n,4) == True{} : Bool},
  inner: {Bytes.get.u32be(H.buf(n,t),i) == (H.buf(n,t),Some{ip}) : Bytes.Bytes & Maybe<&2,U32>}) ->
  {Bytes.Cursor.u32be(Bytes.Cursor{H.buf(n,t),i,i,n}) == (Bytes.Cursor{H.buf(n,t), U32.add(i,4),i,n},Some{ip}) : Bytes.Cursor & Maybe<&2,U32>}:
  %Equal.sym(Bool,Bytes.Cursor.fits(n,i,i,n,4),True{},fit) :
    {Bytes.Cursor.read.if(~U32,~Bytes.get.u32be,_,Bytes.Cursor{H.buf(n,t),i,i,n},4) == (Bytes.Cursor{H.buf(n,t), U32.add(i,4),i,n},Some{ip}) : Bytes.Cursor & Maybe<&2,U32>}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.get.u32be(H.buf(n,t),i),(H.buf(n,t),Some{ip}),inner) :
    {Bytes.Cursor.read.done(~U32,i,i,n,4,_) == (Bytes.Cursor{H.buf(n,t), U32.add(i,4),i,n},Some{ip}) : Bytes.Cursor & Maybe<&2,U32>}
  {==}

def region.fit(+n: U32,+i: U32, h: {Bytes.fits(n,i,4) == True{} : Bool}) -> {Bytes.Cursor.fits(n,i,i,n,4) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_le(i,i),True{},C.lower(i,i,N.le_refl(U32.to_nat(i)))) : {Bool.and(Bool.and(_,U32.is_le(n,n)),Bytes.fits(n,i,4)) == True{} : Bool}
  %Equal.sym(Bool,U32.is_le(n,n),True{},C.lower(n,n,N.le_refl(U32.to_nat(n)))) : {Bool.and(_,Bytes.fits(n,i,4)) == True{} : Bool}
  h

def data.exact(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,
  fit: {Bytes.Cursor.fits(n,i,0,n,4) == True{} : Bool},
  resume: {U32.add(i,4) == n : U32},
  read: {Bytes.Cursor.u32be(Bytes.Cursor{H.buf(n,t),i,i,n}) == (Bytes.Cursor{H.buf(n,t), U32.add(i,4),i,n},Some{ip}) : Bytes.Cursor & Maybe<&2,U32>}) ->
  {D.rr.data(True{},Bytes.Cursor.region(C.at(n,t,i),4)) == (C.at(n,t,n),D.RRA{D.dotted(ip)}) : Bytes.Cursor & D.RR}:
  -b = H.buf(n,t)
  %Equal.sym(Bool,Bytes.Cursor.fits(n,i,0,n,4),True{},fit) :
    {D.rr.data(True{},Bytes.Cursor.region.if(_,C.at(n,t,i),4)) == (C.at(n,t,n),D.RRA{D.dotted(ip)}) : Bytes.Cursor & D.RR}
  %Equal.sym(U32,U32.add(i,4),n,resume) :
    {D.rr.a(Bytes.CursorLimit{_,0,n},Bytes.Cursor.u32be(Bytes.Cursor{b,i,i,_})) == (C.at(n,t,n),D.RRA{D.dotted(ip)}) : Bytes.Cursor & D.RR}
  %Equal.sym(Bytes.Cursor & Maybe<&2,U32>,Bytes.Cursor.u32be(Bytes.Cursor{b,i,i,n}),(Bytes.Cursor{b,U32.add(i,4),i,n},Some{ip}),read) :
    {D.rr.a(Bytes.CursorLimit{n,0,n},_) == (C.at(n,t,n),D.RRA{D.dotted(ip)}) : Bytes.Cursor & D.RR}
  {==}

def rdata(+n: U32,+t: Tree.Tree<U32>,+i: U32,+ip: U32,h: V.View(n,t,i,P.mask(D.response.rdata(ip)))) ->
  {D.rr.data(True{},Bytes.Cursor.region(C.at(n,t,i),4)) == (C.at(n,t,n),D.RRA{D.dotted(ip)}) : Bytes.Cursor & D.RR}:
  (+end,reads) = h
  +s = P.mask(D.response.rdata(ip))
  +room : N.le(Nat.add(U32.to_nat(i),4n),U32.to_nat(n)) =
    (%Equal.sym(Nat,Nat.add(U32.to_nat(i),4n),U32.to_nat(n),end) : N.le(_,U32.to_nat(n)); N.le_refl(U32.to_nat(n)))
  +x = H.read(t,i,4)
  +inner = H.uint(n,t,i,4,H.fits(n,i,4,room))
  +eq = Equal.trans(U32,x,C.fold(s,0),ip,V.word.value(t,i,4,s,"",{==},(%P.append_nil(s) : P.Reads(_,t,i); reads)),value(ip))
  data.exact(n,t,i,ip,C.fit(n,i,4,room),reached(n,i,end),
    region.read(n,t,i,ip,region.fit(n,i,H.fits(n,i,4,room)),
      Equal.trans(Bytes.Bytes & Maybe<&2,U32>,Bytes.get.u32be(H.buf(n,t),i),(H.buf(n,t),Some{x}),(H.buf(n,t),Some{ip}),inner,
        Equal.cong(U32,Bytes.Bytes & Maybe<&2,U32>,v => (H.buf(n,t),Some{v}),x,ip,eq))))
