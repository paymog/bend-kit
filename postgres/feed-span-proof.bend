import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ./feed-shape-proof.bend as S
import ./frame-next-proof.bend as Step
import ./window-proof.bend as W
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def suffix_width(+len: U32,+i: U32,+s: String,e: {U32.to_nat(len) == Nat.add(U32.to_nat(i),String.length(s)) : Nat}) ->
  {Nat.sub(U32.to_nat(len),U32.to_nat(i)) == String.length(s) : Nat}:
  %Equal.sym(Nat,U32.to_nat(len),Nat.add(U32.to_nat(i),String.length(s)),e) : {Nat.sub(_,U32.to_nat(i)) == String.length(s) : Nat}
  N.add_sub_cancel_left(U32.to_nat(i),String.length(s))

def suffix(+len: U32,+t: T.Tree<U32>,+i: U32,+s: String,v: K.Span<len,t,i,len,s>) ->
  {String.drop(F.octets(len,t),U32.to_nat(i)) == s : String}:
  K.Span{edge,_,view} = v
  +remainder = String.drop(F.octets(len,t),U32.to_nat(i))
  +k = String.length(s)
  +width = Equal.trans(Nat,String.length(remainder),Nat.sub(String.length(F.octets(len,t)),U32.to_nat(i)),k,V.drop_length(F.octets(len,t),U32.to_nat(i)),
    (%Equal.sym(Nat,String.length(F.octets(len,t)),U32.to_nat(len),V.size(len,t)) : {Nat.sub(_,U32.to_nat(i)) == k : Nat}; suffix_width(len,i,s,edge)))
  Equal.trans(String,remainder,W.after(F.octets(len,t),i,k),s,
    Equal.sym(String,String.take(remainder,k),remainder,V.take_all(remainder,k,(%Equal.sym(Nat,String.length(remainder),k,width) : N.le(_,k); N.le_refl(k)))),view)

# A reader reset to position zero carries the whole logical window.
def reset(+len: U32,+t: T.Tree<U32>,+s: String,eq: {F.pending_text(Step.reader(len,t,0)) == s : String}) -> K.Span<len,t,0,len,s>:
  +wire = F.octets(len,t)
  +drop = String.drop(wire,0n)
  +all = Equal.trans(String,wire,drop,s,Equal.sym(String,drop,wire,V.drop_zero(wire)),eq)
  +edge = Equal.trans(Nat,U32.to_nat(len),String.length(wire),String.length(s),Equal.sym(Nat,String.length(wire),U32.to_nat(len),V.size(len,t)),
    Equal.cong(String,Nat,String.length,wire,s,all))
  K.Span{edge,N.le_refl(U32.to_nat(len)),
    (%Equal.sym(String,drop,wire,V.drop_zero(wire)) : {String.take(_,String.length(s)) == s : String};
     %Equal.sym(String,wire,s,all) : {String.take(_,String.length(s)) == s : String}; V.take_all(s,String.length(s),N.le_refl(String.length(s))))}

type Fed<-r: C.Reader,-lim: Nat,-s: String> is Type:
  Fed{len: U32,t: T.Tree<U32>,shape: {r == Step.reader(len,t,0) : C.Reader},store: K.Store<len,t,lim>,span: K.Span<len,t,0,len,s>}

def receipt(-r: C.Reader,+lim: Nat,+s: String,ready: S.Ready<r,lim>,eq: {F.pending_text(r) == s : String}) -> Fed<r,lim,s>:
  S.Fed{+len,+t,+shape,store} = ready
  Fed{len,t,shape,store,reset(len,t,s,(%shape : {F.pending_text(_) == s : String}; eq))}

def feed(+la: U32,+a: T.Tree<U32>,+i: U32,+s: String,+lb: U32,+b: T.Tree<U32>,+lim: Nat,
  +ca: F.Canon(la,a),+cb: F.Canon(lb,b),+bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  v: K.Span<la,a,i,la,s>) -> Fed<C.feed(Step.reader(la,a,i),K.bytes(lb,b)),lim,s ++ F.octets(lb,b)>:
  -buf = Step.reader(la,a,i)
  +chunk = F.octets(lb,b)
  -r = C.feed(buf,K.bytes(lb,b))
  +text = Equal.trans(String,F.pending_text(r),String.drop(F.octets(la,a),U32.to_nat(i)) ++ chunk,s ++ chunk,
    V.feed(la,a,i,lb,b,lim,ca,cb,bound,cap),Equal.cong(String,String,x => x ++ chunk,String.drop(F.octets(la,a),U32.to_nat(i)),s,suffix(la,a,i,s,v)))
  receipt(r,lim,s ++ chunk,S.feed(la,a,i,lb,b,lim,ca,cb,bound,cap),text)
