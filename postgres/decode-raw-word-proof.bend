import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as Q
import ./decode-fields-proof.bend as D
import ./decode-octets-proof.bend as O
import ./encode-image-proof.bend as I
import ./frame-header-proof.bend as H
import ./encode-lanes-proof.bend as E
import ./encode-value-proof.bend as V
import ./octet-window-proof.bend as Oct
import ./uint-proof.bend as U
import ../bits/field-proof.bend as F
import ./window-rest-proof.bend as R
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Width is Data:
  OneByte{}
  TwoBytes{}
  FourBytes{}

def count(w: Width) -> U32:
  match w:
    case OneByte{}: 1
    case TwoBytes{}: 2
    case FourBytes{}: 4

def encode(w: Width,+n: U32) -> B.Bytes:
  match w:
    case OneByte{}: C.byte1(n)
    case TwoBytes{}: C.be16(n)
    case FourBytes{}: C.be32(n)

def text(w: Width,+n: U32) -> String:
  match w:
    case OneByte{}: V.one(n)
    case TwoBytes{}: E.m16(n)
    case FourBytes{}: E.m32(n)

def encoded(+w: Width,+n: U32,+lim: Nat,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> I.Encoded<encode(w,n),text(w,n),lim>:
  match w:
    case OneByte{}: I.byte(n,lim,N.lt_of_le_of_lt(4n,7n,lim,{==},room),cap)
    case TwoBytes{}: I.be16(n,lim,N.lt_of_le_of_lt(5n,7n,lim,{==},room),cap)
    case FourBytes{}: I.be32(n,lim,room,cap)

def replay_one(+a: U32,mask: {B.b8(a) == a : U32}) -> {V.one(U.word(SCon{Chr{a},SNil{}},0)) == SCon{Chr{a},SNil{}} : String}:
  %Equal.sym(U32,U.word(SCon{Chr{a},SNil{}},0),a,F.u32_zero_or(a)) : {V.one(_) == SCon{Chr{a},SNil{}} : String}
  Equal.cong(U32,String,c => SCon{Chr{c},SNil{}},B.b8(a),a,mask)

def replay_two(+a: U32,+b: U32,ma: {B.b8(a) == a : U32},mb: {B.b8(b) == b : U32}) ->
  {E.m16(U.word(SCon{Chr{a},SCon{Chr{b},SNil{}}},0)) == SCon{Chr{a},SCon{Chr{b},SNil{}}} : String}:
  %ma : {E.m16(U.word(SCon{Chr{_},SCon{Chr{b},SNil{}}},0)) == SCon{Chr{_},SCon{Chr{b},SNil{}}} : String}
  %mb : {E.m16(U.word(SCon{Chr{B.b8(a)},SCon{Chr{_},SNil{}}},0)) == SCon{Chr{B.b8(a)},SCon{Chr{_},SNil{}}} : String}
  O.restore2(a,b)

def replay_four(+a: U32,+b: U32,+c: U32,+d: U32,ma: {B.b8(a) == a : U32},mb: {B.b8(b) == b : U32},mc: {B.b8(c) == c : U32},md: {B.b8(d) == d : U32}) ->
  {E.m32(U.word(SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}},0)) == SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}} : String}:
  %ma : {E.m32(U.word(SCon{Chr{_},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}},0)) == SCon{Chr{_},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}} : String}
  %mb : {E.m32(U.word(SCon{Chr{B.b8(a)},SCon{Chr{_},SCon{Chr{c},SCon{Chr{d},SNil{}}}}},0)) == SCon{Chr{B.b8(a)},SCon{Chr{_},SCon{Chr{c},SCon{Chr{d},SNil{}}}}} : String}
  %mc : {E.m32(U.word(SCon{Chr{B.b8(a)},SCon{Chr{B.b8(b)},SCon{Chr{_},SCon{Chr{d},SNil{}}}}},0)) == SCon{Chr{B.b8(a)},SCon{Chr{B.b8(b)},SCon{Chr{_},SCon{Chr{d},SNil{}}}}} : String}
  %md : {E.m32(U.word(SCon{Chr{B.b8(a)},SCon{Chr{B.b8(b)},SCon{Chr{B.b8(c)},SCon{Chr{_},SNil{}}}}},0)) == SCon{Chr{B.b8(a)},SCon{Chr{B.b8(b)},SCon{Chr{B.b8(c)},SCon{Chr{_},SNil{}}}}} : String}
  O.restore4(a,b,c,d)

type Prefix<-w: Width,-s: String> is Data:
  ShortWord{short: {Nat.is_le(U32.to_nat(count(w)),String.length(s)) == False{} : Bool}}
  WordPrefix{n: U32,tail: String,wire: {s == text(w,n) ++ tail : String},value: {U.word(String.take(s,U32.to_nat(count(w))),0) == n : U32}}

def prefix_one(+s: String,oct: Oct.Octets(s)) -> Prefix<OneByte{},s>:
  match s:
    case SNil{}: ShortWord{{==}}
    case SCon{Chr{+a},+t}:
      (ma,_) = oct
      WordPrefix{U.word(SCon{Chr{a},SNil{}},0),t,
        (%Equal.sym(String,V.one(U.word(SCon{Chr{a},SNil{}},0)),SCon{Chr{a},SNil{}},replay_one(a,ma)) : {SCon{Chr{a},t} == _ ++ t : String}; {==}),
        (%Equal.sym(String,String.take(t,0n),SNil{},R.take_prefix(SNil{},t)) : {U.word(SCon{Chr{a},_},0) == U.word(SCon{Chr{a},SNil{}},0) : U32}; {==})}

def prefix_two(+s: String,oct: Oct.Octets(s)) -> Prefix<TwoBytes{},s>:
  match s:
    case SNil{}: ShortWord{{==}}
    case SCon{Chr{+a},SNil{}}: ShortWord{{==}}
    case SCon{Chr{+a},SCon{Chr{+b},+t}}:
      (ma,(mb,_)) = oct
      +p : String = SCon{Chr{a},SCon{Chr{b},SNil{}}}
      +n = U.word(p,0)
      WordPrefix{n,t,(%Equal.sym(String,E.m16(n),p,replay_two(a,b,ma,mb)) : {s == _ ++ t : String}; {==}),
        (%Equal.sym(String,String.take(t,0n),SNil{},R.take_prefix(SNil{},t)) : {U.word(SCon{Chr{a},SCon{Chr{b},_}},0) == n : U32}; {==})}

def prefix_four(+s: String,oct: Oct.Octets(s)) -> Prefix<FourBytes{},s>:
  match s:
    case SNil{}: ShortWord{{==}}
    case SCon{Chr{_},SNil{}}: ShortWord{{==}}
    case SCon{Chr{_},SCon{Chr{_},SNil{}}}: ShortWord{{==}}
    case SCon{Chr{_},SCon{Chr{_},SCon{Chr{_},SNil{}}}}: ShortWord{{==}}
    case SCon{Chr{+a},SCon{Chr{+b},SCon{Chr{+c},SCon{Chr{+d},+t}}}}:
      (ma,(mb,(mc,(md,_)))) = oct
      +p : String = SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}}
      +n = U.word(p,0)
      WordPrefix{n,t,(%Equal.sym(String,E.m32(n),p,replay_four(a,b,c,d,ma,mb,mc,md)) : {s == _ ++ t : String}; {==}),
        (%Equal.sym(String,String.take(t,0n),SNil{},R.take_prefix(SNil{},t)) : {U.word(SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},_}}}},0) == n : U32}; {==})}

def prefix(w: Width,+s: String,oct: Oct.Octets(s)) -> Prefix<w,s>:
  match w:
    case OneByte{}: prefix_one(s,oct)
    case TwoBytes{}: prefix_two(s,oct)
    case FourBytes{}: prefix_four(s,oct)

def width(+w: Width,+n: U32) -> {String.length(text(w,n)) == U32.to_nat(count(w)) : Nat}:
  match w:
    case OneByte{}: {==}
    case TwoBytes{}: {==}
    case FourBytes{}: {==}

type Scan<-w: Width,-l: U32,-t: T.Tree<U32>,-i: U32,-e: U32,-ok: Bool,-s: String> is Type:
  NoWord{bad: {C.uint(K.cur(l,t,i,e,ok),count(w)) == (K.cur(l,t,i,e,False{}),0) : C.Cur & U32}}
  GotWord{n: U32,tail: String,wire: {s == text(w,n) ++ tail : String},read: D.Read<U32,l,t,e,ok,C.uint(K.cur(l,t,i,e,ok),count(w)),n,tail>}

def scanned(+w: Width,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+s: String,+lim: Nat,
  store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,s>,p: Prefix<w,s>) -> Scan<w,l,t,i,e,ok,s>:
  match p:
    case ShortWord{short}:
      NoWord{K.uint_fail(l,t,i,e,ok,count(w),Q.at_fits(l,t,i,e,s,count(w),span,short))}
    case WordPrefix{+n,+r,+eq,+value}:
      +k = count(w)
      +text0 = text(w,n)
      +fit : N.le(U32.to_nat(k),String.length(s)) = (
        %Equal.sym(String,s,text0 ++ r,eq) : N.le(U32.to_nat(k),String.length(_));
        H.room(text0,r,U32.to_nat(k),width(w,n)))
      GotWord{n,r,eq,D.Read{U32.add(i,k),
        (%value : {C.uint(K.cur(l,t,i,e,ok),k) == (K.cur(l,t,U32.add(i,k),e,ok),_) : C.Cur & U32};
         K.uint(l,t,i,e,ok,k,s,lim,store,span,fit)),
        D.advance(l,t,i,e,text0,r,k,width(w,n),D.transport(l,t,i,e,s,text0 ++ r,eq,span))}}

def scan(+w: Width,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+s: String,+lim: Nat,store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,s>) ->
  Scan<w,l,t,i,e,ok,s>:
  scanned(w,l,t,i,e,ok,s,lim,store,span,prefix(w,s,Oct.window(l,t,i,e,s,span)))