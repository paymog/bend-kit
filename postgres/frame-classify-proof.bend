import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-shift-proof.bend as S
import ./window-rest-proof.bend as R
import ./frame-header-proof.bend as H
import ./frame-next-proof.bend as Step
import ./uint-proof.bend as U
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import ../lemmas/perfect.bend as NatP
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type HeaderOf<-s: String> is Data:
  Partial{short: N.lt(String.length(s),5n)}
  Full{h: H.Header,rest: String,split: {s == H.text(h) ++ rest : String}}

def classify(s: String) -> HeaderOf<s>:
  match s:
    case SNil{}: Partial{{==}}
    case SCon{_,SNil{}}: Partial{{==}}
    case SCon{_,SCon{_,SNil{}}}: Partial{{==}}
    case SCon{_,SCon{_,SCon{_,SNil{}}}}: Partial{{==}}
    case SCon{_,SCon{_,SCon{_,SCon{_,SNil{}}}}}: Partial{{==}}
    case SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SCon{Chr{e},t}}}}}: Full{H.Header{a,b,c,d,e},t,{==}}

def short_header(+len: U32,+t: Tree.Tree<U32>,+i: U32,+s: String,
  span: K.Span<len,t,i,len,s>,short: N.lt(String.length(s),5n)) ->
  {C.next(Step.reader(len,t,i)) == (Step.reader(len,t,i),C.Want{}) : C.Reader & C.Next}:
  K.Span{edge,_,_} = span
  +fit = Equal.trans(Bool,Bytes.fits(len,i,5),Nat.is_le(5n,String.length(s)),False{},
    K.span_fits(i,len,5,String.length(s),edge),N.not_le_of_lt(String.length(s),5n,short))
  %Equal.sym(Bool,Bytes.fits(len,i,5),False{},fit) : {C.next.room(_,i,len,K.bytes(len,t)) == (Step.reader(len,t,i),C.Want{}) : C.Reader & C.Next}
  {==}

def invalid(+h: H.Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,-r: C.Reader & C.Next,
  dispatch: {r == C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)) : C.Reader & C.Next},bad: {H.legal(H.size(h)) == False{} : Bool}) ->
  {r == (Step.reader(len,t,i),C.Bad{}) : C.Reader & C.Next}:
  %Equal.sym(C.Reader & C.Next,r,C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)),dispatch) : {_ == (Step.reader(len,t,i),C.Bad{}) : C.Reader & C.Next}
  %Equal.sym(Bool,H.legal(H.size(h)),False{},bad) : {C.next.size(_,H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)) == (Step.reader(len,t,i),C.Bad{}) : C.Reader & C.Next}
  {==}

def after_tag(+h: H.Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,+s: String,span: K.Span<len,t,i,len,H.text(h) ++ s>) ->
  K.Span<len,t,U32.add(i,1),len,H.length_bytes(h) ++ s>:
  +rest = H.length_bytes(h) ++ s
  %R.drop_prefix(SNil{},rest) : K.Span<len,t,U32.add(i,1),len,_>
  S.shift(len,t,i,len,H.text(h) ++ s,1,span,N.zero_le(String.length(rest)))

def fits_rest(+h: H.Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,+s: String,span: K.Span<len,t,U32.add(i,1),len,H.length_bytes(h) ++ s>) ->
  {Bytes.fits(len,U32.add(i,1),H.size(h)) == Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))) : Bool}:
  K.Span{edge,_,_} = span
  +n = U32.to_nat(H.size(h))
  %H.length_width(h) : {Bytes.fits(len,U32.add(i,1),H.size(h)) == Nat.is_le(n,Nat.add(_,String.length(s))) : Bool}
  %P.length_append(H.length_bytes(h),s) : {Bytes.fits(len,U32.add(i,1),H.size(h)) == Nat.is_le(n,_) : Bool}
  K.span_fits(U32.add(i,1),len,H.size(h),String.length(H.length_bytes(h) ++ s),edge)

def short_body(+h: H.Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,+s: String,-r: C.Reader & C.Next,
  dispatch: {r == C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)) : C.Reader & C.Next},
  legal: {H.legal(H.size(h)) == True{} : Bool},short: N.lt(Nat.add(4n,String.length(s)),U32.to_nat(H.size(h))),
  span: K.Span<len,t,i,len,H.text(h) ++ s>) -> {r == (Step.reader(len,t,i),C.Want{}) : C.Reader & C.Next}:
  +fits = Bytes.fits(len,U32.add(i,1),H.size(h))
  +spec = Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s)))
  %Equal.sym(C.Reader & C.Next,r,C.next.size(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),K.bytes(len,t)),dispatch) : {_ == (Step.reader(len,t,i),C.Want{}) : C.Reader & C.Next}
  U.await_body(H.legal(H.size(h)),H.wire_tag(h),i,len,H.size(h),Tree.reify(U32,t),legal,
    Equal.trans(Bool,fits,spec,False{},fits_rest(h,len,t,i,s,after_tag(h,len,t,i,s,span)),N.not_le_of_lt(Nat.add(4n,String.length(s)),U32.to_nat(H.size(h)),short)))
