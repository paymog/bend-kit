import Base
import ../bytes/search-proof.bend as Search
import ../bytes/canonical-model.bend as Model
import bend-mathlib@0.8.0.0/nat.bend as N
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/hub-proof.bend as Hub

def shift(+by: Nat,r: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  match r:
    case None{}: None{}
    case Some{i}: Some{Nat.add(by,i)}

def shift_zero(r: Maybe<&2,Nat>) -> {shift(0n,r) == r : Maybe<&2,Nat>}:
  match r:
    case None{}: {==}
    case Some{i}: {==}

def shift_succ(+by: Nat,r: Maybe<&2,Nat>) -> {shift(1n+by,r) == shift(1n,shift(by,r)) : Maybe<&2,Nat>}:
  match r:
    case None{}: {==}
    case Some{i}: {==}

def byte_succ(c: Char,+s: String,+i: Nat) -> {Model.byte_at(SCon{c,s},1n+i) == Model.byte_at(s,i) : U32}:
  match c:
    case Chr{x}: {==}

def window(needle: String,+c: Char,+s: String,+i: Nat) ->
    {Search.window(needle,SCon{c,s},1n+i) == Search.window(needle,s,i) : Bool}:
  match needle:
    case SNil{}: {==}
    case SCon{Chr{+d},+tail}:
      +hit = U32.is_eq(Model.byte_at(s,i),d)
      %Equal.sym(U32,Model.byte_at(SCon{c,s},1n+i),Model.byte_at(s,i),byte_succ(c,s,i)) :
        {Bool.and(U32.is_eq(_,d),Search.window(tail,SCon{c,s},1n+(1n+i))) == Bool.and(hit,Search.window(tail,s,1n+i)) : Bool}
      Equal.cong(Bool,Bool,b => Bool.and(hit,b),Search.window(tail,SCon{c,s},1n+(1n+i)),
        Search.window(tail,s,1n+i),window(tail,c,s,1n+i))

def first(f: Nat,hit: Bool,+needle: String,+c: Char,+s: String,+i: Nat) ->
    {Search.first(f,hit,needle,SCon{c,s},1n+i) == shift(1n,Search.first(f,hit,needle,s,i)) : Maybe<&2,Nat>}:
  match f hit:
    case 0n True{}: {==}
    case 0n False{}: {==}
    case 1n+k True{}: {==}
    case 1n+ +k False{}:
      %Equal.sym(Bool,Search.window(needle,SCon{c,s},1n+(1n+i)),Search.window(needle,s,1n+i),window(needle,c,s,1n+i)) :
        {Search.first(k,_,needle,SCon{c,s},1n+(1n+i)) == shift(1n,Search.first(k,Search.window(needle,s,1n+i),needle,s,1n+i)) : Maybe<&2,Nat>}
      first(k,Search.window(needle,s,1n+i),needle,c,s,1n+i)

def range(past: Bool,+f: Nat,+c: Char,+s: String,+i: Nat) ->
    {Search.first_range(False{},past,f,"\r\n",SCon{c,s},1n+i) == shift(1n,Search.first_range(False{},past,f,"\r\n",s,i)) : Maybe<&2,Nat>}:
  match past:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool,Search.window("\r\n",SCon{c,s},1n+i),Search.window("\r\n",s,i),window("\r\n",c,s,i)) :
        {Search.first(f,_,"\r\n",SCon{c,s},1n+i) == shift(1n,Search.first(f,Search.window("\r\n",s,i),"\r\n",s,i)) : Maybe<&2,Nat>}
      first(f,Search.window("\r\n",s,i),"\r\n",c,s,i)

def one(s: String,+c: Char,+i: Nat) ->
    {Search.seek(SCon{c,s},"\r\n",1n+i) == shift(1n,Search.seek(s,"\r\n",i)) : Maybe<&2,Nat>}:
  match s:
    case SNil{}: {==}
    case SCon{h,SNil{}}: {==}
    case SCon{+h,SCon{+j,+t}}:
      +k = String.length(t)
      +r : String = SCon{h,SCon{j,t}}
      %Equal.sym(Bool,Nat.is_lt(k,0n),False{},N.not_lt_of_le(0n,k,N.zero_le(k))) :
        {Search.first_range(False{},Nat.is_lt(k,i),Nat.sub(k,i),"\r\n",SCon{c,r},1n+i) ==
          shift(1n,Search.first_range(_,Nat.is_lt(Nat.sub(k,0n),i),Nat.sub(Nat.sub(k,0n),i),"\r\n",r,i)) : Maybe<&2,Nat>}
      %Equal.sym(Nat,Nat.sub(k,0n),k,N.sub_zero(k)) :
        {Search.first_range(False{},Nat.is_lt(k,i),Nat.sub(k,i),"\r\n",SCon{c,r},1n+i) ==
          shift(1n,Search.first_range(False{},Nat.is_lt(_,i),Nat.sub(_,i),"\r\n",r,i)) : Maybe<&2,Nat>}
      range(Nat.is_lt(k,i),Nat.sub(k,i),c,r,i)

def prepend(prior: String,+s: String,+i: Nat) ->
    {Search.seek(prior ++ s,"\r\n",Nat.add(String.length(prior),i)) == shift(String.length(prior),Search.seek(s,"\r\n",i)) : Maybe<&2,Nat>}:
  match prior:
    case SNil{}: Equal.sym(Maybe<&2,Nat>,shift(0n,Search.seek(s,"\r\n",i)),Search.seek(s,"\r\n",i),shift_zero(Search.seek(s,"\r\n",i)))
    case SCon{+c,+t}:
      +off = String.length(t)
      +j = Nat.add(off,i)
      +whole = t ++ s
      +r = Search.seek(s,"\r\n",i)
      %Equal.sym(Maybe<&2,Nat>,Search.seek(SCon{c,whole},"\r\n",1n+j),shift(1n,Search.seek(whole,"\r\n",j)),one(whole,c,j)) :
        {_ == shift(1n+off,r) : Maybe<&2,Nat>}
      %Equal.sym(Maybe<&2,Nat>,shift(1n+off,r),shift(1n,shift(off,r)),shift_succ(off,r)) :
        {shift(1n,Search.seek(whole,"\r\n",j)) == _ : Maybe<&2,Nat>}
      Equal.cong(Maybe<&2,Nat>,Maybe<&2,Nat>,p => shift(1n,p),Search.seek(whole,"\r\n",j),shift(off,r),prepend(t,s,i))

def offset_sum(+i: U32,+cut: U32,+p: Nat, offset: {U32.to_nat(cut) == p : Nat}, +in_suffix: N.le(U32.to_nat(cut),U32.to_nat(i))) ->
    {Nat.add(p,U32.to_nat(U32.sub(i,cut))) == U32.to_nat(i) : Nat}:
  +x = U32.to_nat(i)
  +c = U32.to_nat(cut)
  +j = U32.to_nat(U32.sub(i,cut))
  %offset : {Nat.add(_,j) == x : Nat}
  %Equal.sym(Nat,j,Nat.sub(x,c),L.u32_sub_nat(i,cut,in_suffix)) : {Nat.add(c,_) == x : Nat}
  N.add_sub_of_le(c,x,in_suffix)

def compacted(+i: U32,+cut: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,
    ca: D.Shape(old,a), cb: D.Shape(len,b), sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    offset: {U32.to_nat(cut) == String.length(prior) : Nat},in_suffix: N.le(U32.to_nat(cut),U32.to_nat(i))) ->
    {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",i)) ==
      shift(String.length(prior),Search.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(i,cut)))) : Maybe<&2,Nat>}:
  +p = Bytes.to_string(D.Buf(old,a))
  +q = Bytes.to_string(D.Buf(len,b))
  +j = U32.sub(i,cut)
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +k = String.length(prior)
  +old_peek = Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",i))
  +new_peek = Search.result(Bytes.find.from(D.Buf(len,b),"\r\n",j))
  %Equal.sym(Maybe<&2,Nat>,old_peek,Search.seek(p,"\r\n",x),Search.seek_linked_tree(old,a,"\r\n",i,ca,limit,sa,fits,width)) :
    {_ == shift(k,new_peek) : Maybe<&2,Nat>}
  %Equal.sym(Maybe<&2,Nat>,new_peek,Search.seek(q,"\r\n",y),Search.seek_linked_tree(len,b,"\r\n",j,cb,limit,sb,fits,width)) :
    {Search.seek(p,"\r\n",x) == shift(k,_) : Maybe<&2,Nat>}
  %Equal.sym(String,p,prior ++ q,content) : {Search.seek(_,"\r\n",x) == shift(k,Search.seek(q,"\r\n",y)) : Maybe<&2,Nat>}
  %offset_sum(i,cut,k,offset,in_suffix) : {Search.seek(prior ++ q,"\r\n",_) == shift(k,Search.seek(q,"\r\n",y)) : Maybe<&2,Nat>}
  prepend(prior,q,y)

def shifted_window(prior: String,+needle: String,+s: String,+i: Nat) ->
    {Search.window(needle,prior ++ s,Nat.add(String.length(prior),i)) == Search.window(needle,s,i) : Bool}:
  match prior:
    case SNil{}: {==}
    case SCon{+c,+t}:
      +j = Nat.add(String.length(t),i)
      %Equal.sym(Bool,Search.window(needle,SCon{c,t ++ s},1n+j),Search.window(needle,t ++ s,j),window(needle,c,t ++ s,j)) :
        {_ == Search.window(needle,s,i) : Bool}
      shifted_window(t,needle,s,i)

def compacted_crlf(+i: U32,+j: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),+sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    offset: {U32.to_nat(i) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat},
    ra: N.le(Nat.add(2n,U32.to_nat(i)),U32.to_nat(old)),rb: N.le(Nat.add(2n,U32.to_nat(j)),U32.to_nat(len))) ->
    {Hub.find_match("\r\n",a,i) == Hub.find_match("\r\n",b,j) : Bool}:
  +p = Search.visible(old,a)
  +q = Search.visible(len,b)
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +left = Bytes.to_string(D.Buf(old,a))
  +right = Bytes.to_string(D.Buf(len,b))
  +h : {p == prior ++ q : String} = (
    %D.linked_visible(old,a,limit,ca,sa,fits) : {_ == prior ++ q : String}
    %D.linked_visible(len,b,limit,cb,sb,fits) : {left == prior ++ _ : String}
    content)
  %Equal.sym(Bool,Hub.find_match("\r\n",a,i),Search.window("\r\n",p,x),Search.window_tree("\r\n",old,a,i,ca,limit,sa,fits,ra)) :
    {_ == Hub.find_match("\r\n",b,j) : Bool}
  %Equal.sym(Bool,Hub.find_match("\r\n",b,j),Search.window("\r\n",q,y),Search.window_tree("\r\n",len,b,j,cb,limit,sb,fits,rb)) :
    {Search.window("\r\n",p,x) == _ : Bool}
  %Equal.sym(String,p,prior ++ q,h) : {Search.window("\r\n",_,x) == Search.window("\r\n",q,y) : Bool}
  %Equal.sym(Nat,x,Nat.add(String.length(prior),y),offset) : {Search.window("\r\n",prior ++ q,_) == Search.window("\r\n",q,y) : Bool}
  shifted_window(prior,"\r\n",q,y)
