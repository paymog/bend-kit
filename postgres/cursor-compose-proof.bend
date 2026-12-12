import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cstr-pair-proof.bend as Z
import ./nul-hit-proof.bend as H
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def map_eq(-A: Type,-B: Type,-r: C.Cur & A,-c: C.Cur,-x: A,
  -f: (C.Cur & A) -> C.Cur & B,-out: C.Cur & B,e: {r == (c,x) : C.Cur & A},next: {f((c,x)) == out : C.Cur & B}) ->
  {f(r) == out : C.Cur & B}:
  %Equal.sym(C.Cur & A,r,(c,x),e) : {f(_) == out : C.Cur & B}
  next

def reframe(-A: Type,-B: Type,+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,
  -ra: C.Cur & A,-rb: C.Cur & A,+i: U32,+j: U32,+ok: Bool,-x: A,-f: (C.Cur & A) -> C.Cur & B,
  ea: {ra == (K.cur(la,a,i,ae,ok),x) : C.Cur & A},eb: {rb == (K.cur(lb,b,j,be,ok),x) : C.Cur & A},
  r: P.Related<B,la,a,ae,lb,b,be,f((K.cur(la,a,i,ae,ok),x)),f((K.cur(lb,b,j,be,ok),x))>) ->
  P.Related<B,la,a,ae,lb,b,be,f(ra),f(rb)>:
  P.Related{+u,+v,s,+valid,y,ha,hb,views} = r
  P.Related{u,v,s,valid,y,map_eq(A,B,ra,K.cur(la,a,i,ae,ok),x,f,(K.cur(la,a,u,ae,valid),y),ea,ha),
    map_eq(A,B,rb,K.cur(lb,b,j,be,ok),x,f,(K.cur(lb,b,v,be,valid),y),eb,hb),views}

def bind(-A: Type,-B: Type,+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,
  -ra: C.Cur & A,-rb: C.Cur & A,-f: (C.Cur & A) -> C.Cur & B,
  r: P.Related<A,la,a,ae,lb,b,be,ra,rb>,
  k: @i:U32 -> @j:U32 -> @s:String -> @ok:Bool -> @x:A -> P.Windows<la,a,i,ae,lb,b,j,be,s> ->
    P.Related<B,la,a,ae,lb,b,be,f((K.cur(la,a,i,ae,ok),x)),f((K.cur(lb,b,j,be,ok),x))>) ->
  P.Related<B,la,a,ae,lb,b,be,f(ra),f(rb)>:
  P.Related{+i,+j,+s,+ok,x,ea,eb,views} = r
  reframe(A,B,la,a,ae,lb,b,be,ra,rb,i,j,ok,x,f,ea,eb,k(i,j,s,ok,x,views))

def same(-A: Type,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,x: A,
  views: P.Windows<la,a,i,ae,lb,b,j,be,s>) -> P.Related<A,la,a,ae,lb,b,be,(K.cur(la,a,i,ae,ok),x),(K.cur(lb,b,j,be,ok),x)>:
  P.Related{i,j,s,ok,x,{==},{==},views}

def left_width(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+s: String,span: K.Span<len,t,i,end,s>) ->
  {U32.to_nat(U32.sub(end,i)) == String.length(s) : Nat}:
  K.Span{edge,_,_} = span
  H.width(i,end,String.length(s),edge)

def rest(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,+views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.rest(K.cur(la,a,i,ae,ok)),C.rest(K.cur(lb,b,j,be,ok))>:
  P.Windows{va,vb} = views
  +na = U32.sub(ae,i)
  +nb = U32.sub(be,j)
  +an = left_width(la,a,i,ae,s,va)
  +bn = left_width(lb,b,j,be,s,vb)
  +eq = L.u32_to_nat_inj(nb,na,Equal.trans(Nat,U32.to_nat(nb),String.length(s),U32.to_nat(na),bn,Equal.sym(Nat,U32.to_nat(na),String.length(s),an)))
  %Equal.sym(U32,nb,na,eq) : P.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.take(K.cur(la,a,i,ae,ok),na),C.take(K.cur(lb,b,j,be,ok),_)>
  P.take(la,a,i,ae,lb,b,j,be,ok,na,s,lim,stores,views)

def Cont(-A: Type,-B: Type,+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,-f: (C.Cur & A) -> C.Cur & B) -> Type:
  @i:U32 -> @j:U32 -> @s:String -> @ok:Bool -> @x:A -> P.Windows<la,a,i,ae,lb,b,j,be,s> ->
    P.Related<B,la,a,ae,lb,b,be,f((K.cur(la,a,i,ae,ok),x)),f((K.cur(lb,b,j,be,ok),x))>

def uint(-B: Type,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>,-f: (C.Cur & U32) -> C.Cur & B,k: Cont(U32,B,la,a,ae,lb,b,be,f)) ->
  P.Related<B,la,a,ae,lb,b,be,f(C.uint(K.cur(la,a,i,ae,ok),n)),f(C.uint(K.cur(lb,b,j,be,ok),n))>:
  bind(U32,B,la,a,ae,lb,b,be,C.uint(K.cur(la,a,i,ae,ok),n),C.uint(K.cur(lb,b,j,be,ok),n),f,P.uint(la,a,i,ae,lb,b,j,be,ok,n,s,lim,stores,views),k)

def cstr(-B: Type,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>,-f: (C.Cur & Bytes.Bytes) -> C.Cur & B,k: Cont(Bytes.Bytes,B,la,a,ae,lb,b,be,f)) ->
  P.Related<B,la,a,ae,lb,b,be,f(C.cstr(K.cur(la,a,i,ae,ok))),f(C.cstr(K.cur(lb,b,j,be,ok)))>:
  bind(Bytes.Bytes,B,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok)),f,Z.cstr(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views),k)

def left(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,
  +views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<Nat,la,a,ae,lb,b,be,C.left(K.cur(la,a,i,ae,ok)),C.left(K.cur(lb,b,j,be,ok))>:
  P.Windows{va,vb} = views
  P.Related{i,j,s,ok,String.length(s),
    Equal.cong(Nat,C.Cur & Nat,n => (K.cur(la,a,i,ae,ok),n),U32.to_nat(U32.sub(ae,i)),String.length(s),left_width(la,a,i,ae,s,va)),
    Equal.cong(Nat,C.Cur & Nat,n => (K.cur(lb,b,j,be,ok),n),U32.to_nat(U32.sub(be,j)),String.length(s),left_width(lb,b,j,be,s,vb)),views}

def one(-A: Type,+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,
  -ra: C.Cur & A,-rb: C.Cur & A,f: A -> C.Back,proof: P.Related<A,la,a,ae,lb,b,be,ra,rb>) ->
  P.Related<C.Back,la,a,ae,lb,b,be,C.one(A,f,ra),C.one(A,f,rb)>:
  bind(A,C.Back,la,a,ae,lb,b,be,ra,rb,r => C.one(A,f,r),proof,
    i => j => s => ok => x => w => same(C.Back,la,a,i,ae,lb,b,j,be,ok,s,f(x),w))
