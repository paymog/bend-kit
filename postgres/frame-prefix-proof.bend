import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./frame-header-proof.bend as H
import ./frame-next-proof.bend as Step
import ./frame-classify-proof.bend as Class
import ../bytes/append-proof.bend as A
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as Z
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Prefix<-la: U32,-a: T.Tree<U32>,-p: U32,-lb: U32,-b: T.Tree<U32>,-q: U32,-more: String,-left: C.Reader & C.Next,-right: C.Reader & C.Next> is Type:
  Waiting{wait: {left == (Step.reader(la,a,p),C.Want{}) : C.Reader & C.Next},
    exhausted: {more == SNil{} : String} -> {right == (Step.reader(lb,b,q),C.Want{}) : C.Reader & C.Next}}
  Failed{a_bad: {left == (Step.reader(la,a,p),C.Bad{}) : C.Reader & C.Next},b_bad: {right == (Step.reader(lb,b,q),C.Bad{}) : C.Reader & C.Next}}
  Message{m: C.Back,ai: U32,bi: U32,rest: String,
    a_got: {left == (Step.reader(la,a,ai),C.Got{m}) : C.Reader & C.Next},b_got: {right == (Step.reader(lb,b,bi),C.Got{m}) : C.Reader & C.Next},
    a_unread: K.Span<la,a,ai,la,rest>,b_unread: K.Span<lb,b,bi,lb,rest ++ more>}

def collect(+la: U32,+a: T.Tree<U32>,+p: U32,+ae: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+be: U32,+rest: String,+more: String,
  -left: C.Reader & C.Next,-right: C.Reader & C.Next,r: Step.Stable<la,a,p,ae,rest,lb,b,q,be,rest ++ more,left,right>) -> Prefix<la,a,p,lb,b,q,more,left,right>:
  match r:
    case Step.Rejected{x,y}: Failed{x,y}
    case Step.Accepted{m,x,y,u,v}: Message{m,ae,be,rest,x,y,u,v}

def transport(+len: U32,+t: T.Tree<U32>,+i: U32,+a: String,+b: String,e: {a == b : String},v: K.Span<len,t,i,len,a>) -> K.Span<len,t,i,len,b>:
  %e : K.Span<len,t,i,len,_>
  v

def exhausted(+len: U32,+t: T.Tree<U32>,+i: U32,+s: String,+more: String,e: {more == SNil{} : String},v: K.Span<len,t,i,len,s ++ more>) -> K.Span<len,t,i,len,s>:
  transport(len,t,i,s ++ more,s,Equal.trans(String,s ++ more,s ++ SNil{},s,Equal.cong(String,String,x => s ++ x,more,SNil{},e),A.append_nil(s)),v)

def waiting_body(+h: H.Header,+len: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,legal: {H.legal(H.size(h)) == True{} : Bool},
  short: N.lt(Nat.add(4n,String.length(s)),U32.to_nat(H.size(h))),store: K.Store<len,t,lim>,+span: K.Span<len,t,i,len,H.text(h) ++ s>) ->
  {C.next(Step.reader(len,t,i)) == (Step.reader(len,t,i),C.Want{}) : C.Reader & C.Next}:
  Class.short_body(h,len,t,i,s,C.next(Step.reader(len,t,i)),H.dispatch(h,len,t,i,s,lim,store,span),legal,short,span)

def complete(+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+rest: String,+more: String,+payload: String,+lim: Nat,
  +legal: {H.legal(H.size(h)) == True{} : Bool},width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(payload)) : Nat},stores: P.Layout<la,a,lb,b,lim>,
  ain: K.Span<la,a,p,la,H.text(h) ++ (payload ++ rest)>,
  bin: K.Span<lb,b,q,lb,(H.text(h) ++ (payload ++ rest)) ++ more>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  +head = H.text(h)
  +size = H.size(h)
  +x = payload ++ rest
  +y = rest ++ more
  +assoc = Equal.trans(String,(head ++ x) ++ more,head ++ (x ++ more),head ++ (payload ++ y),A.append_assoc(head,x,more),
    Equal.cong(String,String,s => head ++ s,x ++ more,payload ++ y,A.append_assoc(payload,rest,more)))
  collect(la,a,p,Step.edge(p,size),lb,b,q,Step.edge(q,size),rest,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q)),
    Step.complete(h,la,a,p,rest,lb,b,q,y,payload,lim,legal,width,stores,ain,transport(lb,b,q,(head ++ x) ++ more,head ++ (payload ++ y),assoc,bin)))

def room_first(a: Bool,b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def min_size(+w: U32,legal: {H.legal(w) == True{} : Bool}) -> N.le(4n,U32.to_nat(w)):
  %L.u32_is_le_nat(4,w) : {_ == True{} : Bool}
  room_first(U32.is_le(4,w),U32.is_le(w,1073741824),legal)

def body_length(+n: Nat,+s: String,low: N.le(4n,n),fit: N.le(n,Nat.add(4n,String.length(s)))) -> N.le(Nat.sub(n,4n),String.length(s)):
  +k = Nat.sub(n,4n)
  +m = String.length(s)
  Equal.trans(Bool,Nat.is_le(k,m),Nat.is_le(Nat.add(4n,k),Nat.add(4n,m)),True{},
    Equal.sym(Bool,Nat.is_le(Nat.add(4n,k),Nat.add(4n,m)),Nat.is_le(k,m),K.shifted_le(4n,k,m)),
    (%Equal.sym(Nat,Nat.add(4n,k),n,Z.add_sub(4n,n,low)) : N.le(_,Nat.add(4n,m)); fit))

def split(+s: String,+n: Nat) -> {String.take(s,n) ++ String.drop(s,n) == s : String}:
  %Equal.sym(String,String.take(s,n),M.take_s(n,s),Slice.take_bridge(s,n)) : {_ ++ String.drop(s,n) == s : String}
  %Equal.sym(String,String.drop(s,n),Lane.drop_s(n,s),Slice.drop_bridge(s,n)) : {M.take_s(n,s) ++ _ == s : String}
  M.take_drop(n,s)

def cut_length(+s: String,+n: Nat,fit: N.le(n,String.length(s))) -> {String.length(String.take(s,n)) == n : Nat}:
  %Equal.sym(String,String.take(s,n),M.take_s(n,s),Slice.take_bridge(s,n)) : {String.length(_) == n : Nat}
  M.length_take(n,s,fit)

def with_payload(+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+more: String,+lim: Nat,
  +legal: {H.legal(H.size(h)) == True{} : Bool},fit: N.le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))),stores: P.Layout<la,a,lb,b,lim>,
  ain: K.Span<la,a,p,la,H.text(h) ++ s>,bin: K.Span<lb,b,q,lb,(H.text(h) ++ s) ++ more>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  +word = U32.to_nat(H.size(h))
  +size = Nat.sub(word,4n)
  +lo = min_size(H.size(h),legal)
  +body = String.take(s,size)
  +tail = String.drop(s,size)
  +w = Equal.sym(Nat,Nat.add(4n,size),word,Z.add_sub(4n,word,lo))
  +eq = Equal.sym(String,body ++ tail,s,split(s,size))
  complete(h,la,a,p,lb,b,q,tail,more,body,lim,legal,
    (%Equal.sym(Nat,String.length(body),size,cut_length(s,size,body_length(word,s,lo,fit))) : {word == Nat.add(4n,_) : Nat}; w),stores,
    transport(la,a,p,H.text(h) ++ s,H.text(h) ++ (body ++ tail),Equal.cong(String,String,x => H.text(h) ++ x,s,body ++ tail,eq),ain),
    transport(lb,b,q,(H.text(h) ++ s) ++ more,(H.text(h) ++ (body ++ tail)) ++ more,Equal.cong(String,String,x => (H.text(h) ++ x) ++ more,s,body ++ tail,eq),bin))

def legal_step(complete_now: Bool,+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+more: String,+lim: Nat,
  e: {Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))) == complete_now : Bool},+legal: {H.legal(H.size(h)) == True{} : Bool},stores: P.Layout<la,a,lb,b,lim>,
  +ain: K.Span<la,a,p,la,H.text(h) ++ s>,bin: K.Span<lb,b,q,lb,(H.text(h) ++ s) ++ more>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  match complete_now:
    case False{}:
      P.Layout{sa,sb} = stores
      +short = N.lt_of_not_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s)),e)
      Waiting{waiting_body(h,la,a,p,s,lim,legal,short,sa,ain),
        nil => waiting_body(h,lb,b,q,s,lim,legal,short,sb,exhausted(lb,b,q,H.text(h) ++ s,more,nil,bin))}
    case True{}: with_payload(h,la,a,p,lb,b,q,s,more,lim,legal,e,stores,ain,bin)

def with_header(legal: Bool,+h: H.Header,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+more: String,+lim: Nat,
  +ok: {H.legal(H.size(h)) == legal : Bool},stores: P.Layout<la,a,lb,b,lim>,ain: K.Span<la,a,p,la,H.text(h) ++ s>,bin: K.Span<lb,b,q,lb,(H.text(h) ++ s) ++ more>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  match legal:
    case False{}:
      P.Layout{sa,sb} = stores
      +head = H.text(h)
      Failed{Class.invalid(h,la,a,p,C.next(Step.reader(la,a,p)),H.dispatch(h,la,a,p,s,lim,sa,ain),ok),
        Class.invalid(h,lb,b,q,C.next(Step.reader(lb,b,q)),H.dispatch(h,lb,b,q,s ++ more,lim,sb,
          transport(lb,b,q,(head ++ s) ++ more,head ++ (s ++ more),A.append_assoc(head,s,more),bin)),ok)}
    case True{}: legal_step(Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))),h,la,a,p,lb,b,q,s,more,lim,{==},ok,stores,ain,bin)

def classify(+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+more: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,ain: K.Span<la,a,p,la,s>,bin: K.Span<lb,b,q,lb,s ++ more>,head: Class.HeaderOf<s>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  match head:
    case Class.Partial{+short}: Waiting{Class.short_header(la,a,p,s,ain,short),
      nil => Class.short_header(lb,b,q,s,exhausted(lb,b,q,s,more,nil,bin),short)}
    case Class.Full{+h,+rest,+e}:
      +x = H.text(h) ++ rest
      with_header(H.legal(H.size(h)),h,la,a,p,lb,b,q,rest,more,lim,{==},stores,
        transport(la,a,p,s,x,e,ain),transport(lb,b,q,s ++ more,x ++ more,Equal.cong(String,String,y => y ++ more,s,x,e),bin))

def extend(+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+more: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,ain: K.Span<la,a,p,la,s>,bin: K.Span<lb,b,q,lb,s ++ more>) ->
  Prefix<la,a,p,lb,b,q,more,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q))>:
  classify(la,a,p,lb,b,q,s,more,lim,stores,ain,bin,Class.classify(s))
