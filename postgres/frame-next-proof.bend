import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./frame-header-proof.bend as H
import ./frame-body-proof.bend as B
import ./frame-span-proof.bend as S
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def reader(+len: U32,+t: T.Tree<U32>,+i: U32) -> C.Reader: C.Reader{K.bytes(len,t),i}
def edge(+i: U32,+size: U32) -> U32: U32.add(U32.add(i,1),size)

def body(+tag: U32,+len: U32,+t: T.Tree<U32>,+i: U32,+size: U32) -> C.Reader & C.Next:
  C.next.body(i,C.back(tag,K.cur(len,t,U32.add(i,5),edge(i,size),True{})))

def whole(+h: H.Header,+len: U32,+t: T.Tree<U32>,+i: U32,-r: C.Reader & C.Next,
  dispatch: {r == C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)) : C.Reader & C.Next},
  legal: {H.legal(H.size(h)) == True{} : Bool},fits: {Bytes.fits(len,U32.add(i,1),H.size(h)) == True{} : Bool}) ->
  {r == body(H.wire_tag(h),len,t,i,H.size(h)) : C.Reader & C.Next}:
  %Equal.sym(C.Reader & C.Next,r,C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)),dispatch) : {_ == body(H.wire_tag(h),len,t,i,H.size(h)) : C.Reader & C.Next}
  %Equal.sym(Bool,H.legal(H.size(h)),True{},legal) : {C.next.size(_,H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)) == body(H.wire_tag(h),len,t,i,H.size(h)) : C.Reader & C.Next}
  %Equal.sym(Bool,Bytes.fits(len,U32.add(i,1),H.size(h)),True{},fits) : {C.next.whole(_,H.wire_tag(h),i,H.size(h),K.bytes(len,t)) == body(H.wire_tag(h),len,t,i,H.size(h)) : C.Reader & C.Next}
  {==}

type Stable<-la: U32,-a: T.Tree<U32>,-p: U32,-ae: U32,-asuf: String,-lb: U32,-b: T.Tree<U32>,-q: U32,-be: U32,-bsuf: String,
  -left: C.Reader & C.Next,-right: C.Reader & C.Next> is Type:
  Rejected{a_bad: {left == (reader(la,a,p),C.Bad{}) : C.Reader & C.Next},b_bad: {right == (reader(lb,b,q),C.Bad{}) : C.Reader & C.Next}}
  Accepted{m: C.Back,a_got: {left == (reader(la,a,ae),C.Got{m}) : C.Reader & C.Next},b_got: {right == (reader(lb,b,be),C.Got{m}) : C.Reader & C.Next},
    a_unread: K.Span<la,a,ae,la,asuf>,b_unread: K.Span<lb,b,be,lb,bsuf>}

def branch(ok: Bool,+la: U32,+a: T.Tree<U32>,+p: U32,+ae: U32,+asuf: String,+lb: U32,+b: T.Tree<U32>,+q: U32,+be: U32,+bsuf: String,
  -left: C.Reader & C.Next,-right: C.Reader & C.Next,m: C.Back,
  ea: {left == C.next.done(ok,p,ae,K.bytes(la,a),m) : C.Reader & C.Next},eb: {right == C.next.done(ok,q,be,K.bytes(lb,b),m) : C.Reader & C.Next},
  va: K.Span<la,a,ae,la,asuf>,vb: K.Span<lb,b,be,lb,bsuf>) -> Stable<la,a,p,ae,asuf,lb,b,q,be,bsuf,left,right>:
  match ok:
    case False{}: Rejected{ea,eb}
    case True{}: Accepted{m,ea,eb,va,vb}

def lift(+la: U32,+a: T.Tree<U32>,+p: U32,+ae: U32,+asuf: String,+lb: U32,+b: T.Tree<U32>,+q: U32,+be: U32,+bsuf: String,
  -left: C.Reader & C.Next,-right: C.Reader & C.Next,-la_body: C.Reader & C.Next,-lb_body: C.Reader & C.Next,
  ra: {left == la_body : C.Reader & C.Next},rb: {right == lb_body : C.Reader & C.Next},
  result: B.Receipt<la,a,p,ae,lb,b,q,be,la_body,lb_body>,va: K.Span<la,a,ae,la,asuf>,vb: K.Span<lb,b,be,lb,bsuf>) ->
  Stable<la,a,p,ae,asuf,lb,b,q,be,bsuf,left,right>:
  B.Receipt{+ok,m,ea,eb} = result
  %Equal.sym(C.Reader & C.Next,left,la_body,ra) : Stable<la,a,p,ae,asuf,lb,b,q,be,bsuf,_,right>
  %Equal.sym(C.Reader & C.Next,right,lb_body,rb) : Stable<la,a,p,ae,asuf,lb,b,q,be,bsuf,la_body,_>
  branch(ok,la,a,p,ae,asuf,lb,b,q,be,bsuf,la_body,lb_body,m,ea,eb,va,vb)

def complete_parts(+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+asuf: String,+lb: U32,+b: T.Tree<U32>,+q: U32,+bsuf: String,+payload: String,+lim: Nat,
  +legal: {H.legal(H.size(h)) == True{} : Bool},stores: P.Layout<la,a,lb,b,lim>,
  da: {C.next(reader(la,a,p)) == C.next.size(H.legal(H.size(h)),H.wire_tag(h),p,la,H.size(h),K.bytes(la,a)) : C.Reader & C.Next},
  db: {C.next(reader(lb,b,q)) == C.next.size(H.legal(H.size(h)),H.wire_tag(h),q,lb,H.size(h),K.bytes(lb,b)) : C.Reader & C.Next},
  pa: S.Parts<la,a,p,H.size(h),payload,asuf>,pb: S.Parts<lb,b,q,H.size(h),payload,bsuf>) ->
  Stable<la,a,p,edge(p,H.size(h)),asuf,lb,b,q,edge(q,H.size(h)),bsuf,C.next(reader(la,a,p)),C.next(reader(lb,b,q))>:
  S.Parts{fa,va,ua} = pa
  S.Parts{fb,vb,ub} = pb
  +size = H.size(h)
  +tag = H.wire_tag(h)
  +ae = edge(p,size)
  +be = edge(q,size)
  lift(la,a,p,ae,asuf,lb,b,q,be,bsuf,C.next(reader(la,a,p)),C.next(reader(lb,b,q)),body(tag,la,a,p,size),body(tag,lb,b,q,size),
    whole(h,la,a,p,C.next(reader(la,a,p)),da,legal,fa),whole(h,lb,b,q,C.next(reader(lb,b,q)),db,legal,fb),
    B.decode(tag,la,a,p,U32.add(p,5),ae,lb,b,q,U32.add(q,5),be,payload,lim,stores,P.Windows{va,vb}),ua,ub)

def complete(+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+asuf: String,+lb: U32,+b: T.Tree<U32>,+q: U32,+bsuf: String,+payload: String,+lim: Nat,
  legal: {H.legal(H.size(h)) == True{} : Bool},+width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(payload)) : Nat},+stores: P.Layout<la,a,lb,b,lim>,
  +a_in: K.Span<la,a,p,la,H.text(h) ++ (payload ++ asuf)>,+b_in: K.Span<lb,b,q,lb,H.text(h) ++ (payload ++ bsuf)>) ->
  Stable<la,a,p,edge(p,H.size(h)),asuf,lb,b,q,edge(q,H.size(h)),bsuf,C.next(reader(la,a,p)),C.next(reader(lb,b,q))>:
  P.Layout{sa,sb} = stores
  complete_parts(h,la,a,p,asuf,lb,b,q,bsuf,payload,lim,legal,stores,
    H.dispatch(h,la,a,p,payload ++ asuf,lim,sa,a_in),H.dispatch(h,lb,b,q,payload ++ bsuf,lim,sb,b_in),
    S.parts(h,la,a,p,payload,asuf,a_in,width),S.parts(h,lb,b,q,payload,bsuf,b_in,width))
