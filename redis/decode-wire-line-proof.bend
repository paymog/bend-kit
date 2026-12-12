import Base
import ./trace-buffer-proof.bend as B
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./rebase-search-proof.bend as Rebase
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Range
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Capacity<-limit: Nat> is Data:
  Capacity{bound: N.le(limit,L.pow2(32n))}

def capacity(+limit: Nat,cap: Capacity<limit>) -> N.le(limit,L.pow2(32n)):
  Capacity{bound} = cap
  bound

def NoCR(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: +Sigma<{U32.is_eq(c,13) == False{} : Bool},_ => NoCR(t)>

def skip_from(+c: U32,+a: Char,+b: Char,+t: String,miss: {U32.is_eq(c,13) == False{} : Bool}) ->
    {Search.seek(SCon{Chr{c},SCon{a,SCon{b,t}}},"\r\n",0n) == Search.seek(SCon{Chr{c},SCon{a,SCon{b,t}}},"\r\n",1n) : Maybe<&2,Nat>}:
  +s : String = SCon{Chr{c},SCon{a,SCon{b,t}}}
  +f = String.length(t)
  +w = Search.window("\r\n",s,1n)
  +m : {Search.window("\r\n",s,0n) == False{} : Bool} = (
    %Equal.sym(Bool,U32.is_eq(c,13),False{},miss) : {Bool.and(_,Search.window("\n",s,1n)) == False{} : Bool}
    {==})
  +a0 : {Search.seek(s,"\r\n",0n) == Search.first(1n+f,Search.window("\r\n",s,0n),"\r\n",s,0n) : Maybe<&2,Nat>} = Range.seek_zero(s,"\r\n",N.succ_le_succ(1n,2n+f,N.succ_le_succ(0n,1n+f,N.zero_le(1n+f))))
  b0 : {Search.seek(s,"\r\n",1n) == Search.first(f,w,"\r\n",s,1n) : Maybe<&2,Nat>} = (
    %N.sub_zero(f) : {Search.seek(s,"\r\n",1n) == Search.first(_,w,"\r\n",s,1n) : Maybe<&2,Nat>}
    Range.seek_range(s,"\r\n",1n,N.succ_le_succ(1n,2n+f,N.succ_le_succ(0n,1n+f,N.zero_le(1n+f))),N.succ_le_succ(0n,f,N.zero_le(f))))
  %Equal.sym(Maybe<&2,Nat>,Search.seek(s,"\r\n",0n),Search.first(1n+f,Search.window("\r\n",s,0n),"\r\n",s,0n),a0) :
    {_ == Search.seek(s,"\r\n",1n) : Maybe<&2,Nat>}
  %Equal.sym(Bool,Search.window("\r\n",s,0n),False{},m) : {Search.first(1n+f,_,"\r\n",s,0n) == Search.seek(s,"\r\n",1n) : Maybe<&2,Nat>}
  Equal.sym(Maybe<&2,Nat>,Search.seek(s,"\r\n",1n),Search.first(f,w,"\r\n",s,1n),b0)

def skip_char(+c: U32,rest: String,room: N.le(2n,String.length(rest)),miss: {U32.is_eq(c,13) == False{} : Bool}) ->
    {Search.seek(SCon{Chr{c},rest},"\r\n",0n) == Search.seek(SCon{Chr{c},rest},"\r\n",1n) : Maybe<&2,Nat>}:
  match rest:
    case SNil{}: Empty.absurd({Search.seek(SCon{Chr{c},rest},"\r\n",0n) == Search.seek(SCon{Chr{c},rest},"\r\n",1n) : Maybe<&2,Nat>},N.lt_zero(1n)(N.lt_of_succ_le(1n,0n,room)))
    case SCon{a,SNil{}}: Empty.absurd({Search.seek(SCon{Chr{c},rest},"\r\n",0n) == Search.seek(SCon{Chr{c},rest},"\r\n",1n) : Maybe<&2,Nat>},N.lt_irrefl(1n)(N.lt_of_succ_le(1n,1n,room)))
    case SCon{a,SCon{b,t}}: skip_from(c,a,b,t,miss)

def room(+s: String,+tail: String) -> N.le(2n,String.length(s ++ ("\r\n" ++ tail))):
  %Equal.sym(Nat,String.length(s ++ ("\r\n" ++ tail)),Nat.add(String.length(s),String.length("\r\n" ++ tail)),P.length_append(s,"\r\n" ++ tail)) : N.le(2n,_)
  +after : Nat = 2n+String.length(tail)
  N.le_trans(2n,after,Nat.add(String.length(s),after),N.le_add_right(2n,String.length(tail)),N.le_add_left(after,String.length(s)))

def first(+body: String,+tail: String,h: NoCR(body)) ->
    {Search.seek(body ++ ("\r\n" ++ tail),"\r\n",0n) == Some{String.length(body)} : Maybe<&2,Nat>}:
  match body:
    case SNil{}:
      +s = "\r\n" ++ tail
      %Equal.sym(Maybe<&2,Nat>,Search.seek(s,"\r\n",0n),Search.first(Nat.sub(String.length(s),2n),Search.window("\r\n",s,0n),"\r\n",s,0n),
        Range.seek_zero(s,"\r\n",N.le_add_right(2n,String.length(tail)))) : {_ == Some{0n} : Maybe<&2,Nat>}
      Hit.first_true(Nat.sub(String.length(s),2n),"\r\n",s,0n)
    case SCon{Chr{+c},+t}:
      (miss,more) = h
      +s = t ++ ("\r\n" ++ tail)
      +wire : String = SCon{Chr{c},s}
      %Equal.sym(Maybe<&2,Nat>,Search.seek(wire,"\r\n",0n),Search.seek(wire,"\r\n",1n),skip_char(c,s,room(t,tail),miss)) :
        {_ == Some{1n+String.length(t)} : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,Search.seek(wire,"\r\n",1n),Rebase.shift(1n,Search.seek(s,"\r\n",0n)),Rebase.one(s,Chr{c},0n)) :
        {_ == Some{1n+String.length(t)} : Maybe<&2,Nat>}
      Equal.cong(Maybe<&2,Nat>,Maybe<&2,Nat>,r => Rebase.shift(1n,r),Search.seek(s,"\r\n",0n),Some{String.length(t)},first(t,tail,more))

def at(+prefix: String,+body: String,+tail: String,h: NoCR(body)) ->
    {Search.seek(prefix ++ (body ++ ("\r\n" ++ tail)),"\r\n",String.length(prefix)) == Some{Nat.add(String.length(prefix),String.length(body))} : Maybe<&2,Nat>}:
  +s = body ++ ("\r\n" ++ tail)
  +i = String.length(prefix)
  %N.add_zero(i) : {Search.seek(prefix ++ s,"\r\n",_) == Some{Nat.add(i,String.length(body))} : Maybe<&2,Nat>}
  %Equal.sym(Maybe<&2,Nat>,Search.seek(prefix ++ s,"\r\n",Nat.add(i,0n)),Rebase.shift(i,Search.seek(s,"\r\n",0n)),Rebase.prepend(prefix,s,0n)) :
    {_ == Some{Nat.add(i,String.length(body))} : Maybe<&2,Nat>}
  Equal.cong(Maybe<&2,Nat>,Maybe<&2,Nat>,r => Rebase.shift(i,r),Search.seek(s,"\r\n",0n),Some{String.length(body)},first(body,tail,h))

def seek_at(+wire: String,+prefix: String,+body: String,+tail: String,+s: Nat,+e: Nat,
    joined: {prefix ++ (body ++ ("\r\n" ++ tail)) == wire : String},
    start: {String.length(prefix) == s : Nat},end: {Nat.add(String.length(prefix),String.length(body)) == e : Nat},clean: NoCR(body)) ->
    {Search.seek(wire,"\r\n",s) == Some{e} : Maybe<&2,Nat>}:
  %joined : {Search.seek(_,"\r\n",s) == Some{e} : Maybe<&2,Nat>}
  %start : {Search.seek(prefix ++ (body ++ ("\r\n" ++ tail)),"\r\n",_) == Some{e} : Maybe<&2,Nat>}
  %end : {Search.seek(prefix ++ (body ++ ("\r\n" ++ tail)),"\r\n",String.length(prefix)) == Some{_} : Maybe<&2,Nat>}
  at(prefix,body,tail,clean)

def scan(+len: U32,+a: Tree.Tree<U32>,+s: U32,+e: U32,+limit: Nat,
    valid: B.Valid<len,a,limit>,+fits: N.le(limit,L.pow2(32n)),needle: N.lt(2n,limit),
    logical: {Search.seek(B.Text(len,a),"\r\n",U32.to_nat(s)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(D.Buf(len,a),"\r\n",s) == (D.Buf(len,a),Some{e}) : Bytes.Bytes & Maybe<&2,U32>}:
  B.Valid{canon,size} = valid
  pose : {Search.result(Bytes.find.from(D.Buf(len,a),"\r\n",s)) == Search.position(Some{e}) : Maybe<&2,Nat>} =
    Equal.trans(Maybe<&2,Nat>,Search.result(Bytes.find.from(D.Buf(len,a),"\r\n",s)),Search.seek(B.Text(len,a),"\r\n",U32.to_nat(s)),Some{U32.to_nat(e)},
      Search.seek_linked_tree(len,a,"\r\n",s,Blob.shape(len,a,canon),limit,size,fits,needle),logical)
  D.reify_result(len,a,"\r\n",s,Some{e},pose)

def tag_at(+prefix: String,+tag: U32,+tail: String) -> {Model.byte_at(prefix ++ SCon{Chr{tag},tail},String.length(prefix)) == tag : U32}:
  +s : String = SCon{Chr{tag},tail}
  +n = String.length(prefix)
  Equal.trans(U32,Model.byte_at(prefix ++ s,n),Model.byte_at(s,Nat.sub(n,n)),tag,Model.byte_at_right(prefix,s,n,N.le_refl(n)),
    Equal.cong(Nat,U32,Model.byte_at(s),Nat.sub(n,n),0n,N.sub_self(n)))

def peek_tag(+len: U32,+a: Tree.Tree<U32>,+i: U32,+tag: U32,+limit: Nat,valid: B.Valid<len,a,limit>,
    +cap: Capacity<limit>,inside: N.lt(U32.to_nat(i),U32.to_nat(len)),
    semantic: {Model.byte_at(B.Text(len,a),U32.to_nat(i)) == tag : U32}) ->
    {P.peek(a,i) == tag : U32}:
  B.Valid{+canon,+size} = valid
  +shape = Blob.shape(len,a,canon)
  +pos = U32.to_nat(i)
  +visible = Search.visible(len,a)
  Equal.trans(U32,P.peek(a,i),Model.byte_at(visible,pos),tag,
    Search.index(len,a,i,Reverse.shape_of_canon(Local.depth(Local.words(len)),a,len,shape),limit,size,capacity(limit,cap),inside),
    (%D.linked_visible(len,a,limit,shape,size,capacity(limit,cap)) : {Model.byte_at(_,pos) == tag : U32}; semantic))
