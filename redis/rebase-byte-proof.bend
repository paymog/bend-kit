import Base
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./numeric-prefix-proof.bend as Num
import ./pure.bend as R
import ../bytes/hub-proof.bend as Hub
import ./pause-proof.bend as Pause

def linked_index(+i: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    +canon: D.Shape(len,t),+size: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    inside: N.lt(U32.to_nat(i),U32.to_nat(len))) ->
    {Packed.peek(t,i) == Model.byte_at(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)) : U32}:
  +d = Local.depth(Local.words(len))
  %Equal.sym(String,Bytes.to_string(D.Buf(len,t)),Search.visible(len,t),D.linked_visible(len,t,limit,canon,size,fits)) :
    {Packed.peek(t,i) == Model.byte_at(_,U32.to_nat(i)) : U32}
  Search.index(len,t,i,Reverse.shape_of_canon(d,t,len,canon),limit,size,fits,inside)

def aligned(+i: U32,+j: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    offset: {U32.to_nat(i) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat},
    ia: N.lt(U32.to_nat(i),U32.to_nat(old)),ib: N.lt(U32.to_nat(j),U32.to_nat(len))) ->
    {Packed.peek(a,i) == Packed.peek(b,j) : U32}:
  +p = Bytes.to_string(D.Buf(old,a))
  +q = Bytes.to_string(D.Buf(len,b))
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +k = String.length(prior)
  +z = Nat.add(k,y)
  %Equal.sym(U32,Packed.peek(a,i),Model.byte_at(p,x),linked_index(i,old,a,limit,ca,sa,fits,ia)) :
    {_ == Packed.peek(b,j) : U32}
  %Equal.sym(U32,Packed.peek(b,j),Model.byte_at(q,y),linked_index(j,len,b,limit,cb,sb,fits,ib)) :
    {Model.byte_at(p,x) == _ : U32}
  %Equal.sym(String,p,prior ++ q,content) : {Model.byte_at(_,x) == Model.byte_at(q,y) : U32}
  %Equal.sym(Nat,x,z,offset) : {Model.byte_at(prior ++ q,_) == Model.byte_at(q,y) : U32}
  %N.add_sub_cancel(y,k) : {Model.byte_at(prior ++ q,z) == Model.byte_at(q,_) : U32}
  %N.add_comm(k,y) : {Model.byte_at(prior ++ q,z) == Model.byte_at(q,Nat.sub(_,k)) : U32}
  Model.byte_at_right(prior,q,z,N.le_add_right(k,y))

def room_head(+f: Nat,+i: U32,+end: U32,room: N.le(Nat.add(1n+f,U32.to_nat(i)),U32.to_nat(end))) ->
    N.le(1n+U32.to_nat(i),U32.to_nat(end)):
  +p = U32.to_nat(i)
  +n = U32.to_nat(end)
  N.le_trans(1n+p,1n+Nat.add(f,p),n,N.succ_le_succ(p,Nat.add(f,p),Packed.le_add_left(p,f)),room)

def room_tail(+f: Nat,+i: U32,+end: U32,bump: {U32.to_nat(U32.add(i,1)) == 1n+U32.to_nat(i) : Nat},
    room: N.le(Nat.add(1n+f,U32.to_nat(i)),U32.to_nat(end))) ->
    N.le(Nat.add(f,U32.to_nat(U32.add(i,1))),U32.to_nat(end)):
  +p = U32.to_nat(i)
  +n = U32.to_nat(end)
  %Equal.sym(Nat,U32.to_nat(U32.add(i,1)),1n+p,bump) : N.le(Nat.add(f,_),n)
  %Equal.sym(Nat,Nat.add(f,1n+p),1n+Nat.add(f,p),N.add_succ(f,p)) : N.le(_,n)
  room

def scan(n: Nat,+i: U32,+j: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),+sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    +offset: {U32.to_nat(i) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat},
    +ra: N.le(Nat.add(n,U32.to_nat(i)),U32.to_nat(old)),+rb: N.le(Nat.add(n,U32.to_nat(j)),U32.to_nat(len))) ->
    Num.observations(n,a,b,i,j):
  match n:
    case 0n: Unit{}
    case 1n+ +f:
      +ha = room_head(f,i,old,ra)
      +hb = room_head(f,j,len,rb)
      +ai = Packed.add_one_nat(i,N.lt_of_le_of_lt(1n+U32.to_nat(i),U32.to_nat(old),L.pow2(32n),ha,L.u32_to_nat_lt(old)))
      +bj = Packed.add_one_nat(j,N.lt_of_le_of_lt(1n+U32.to_nat(j),U32.to_nat(len),L.pow2(32n),hb,L.u32_to_nat_lt(len)))
      +k = String.length(prior)
      +x = U32.to_nat(i)
      +y = U32.to_nat(j)
      +step = Equal.cong(Nat,Nat,p => 1n+p,x,Nat.add(k,y),offset)
      next : {U32.to_nat(U32.add(i,1)) == Nat.add(k,U32.to_nat(U32.add(j,1))) : Nat} = (
        %Equal.sym(Nat,U32.to_nat(U32.add(i,1)),1n+x,ai) : {_ == Nat.add(k,U32.to_nat(U32.add(j,1))) : Nat}
        %Equal.sym(Nat,U32.to_nat(U32.add(j,1)),1n+y,bj) : {1n+x == Nat.add(k,_) : Nat}
        %Equal.sym(Nat,Nat.add(k,1n+y),1n+Nat.add(k,y),N.add_succ(k,y)) : {1n+x == _ : Nat}
        step)
      +ia = N.lt_of_lt_of_le(x,1n+x,U32.to_nat(old),N.lt_succ_self(x),ha)
      +ib = N.lt_of_lt_of_le(y,1n+y,U32.to_nat(len),N.lt_succ_self(y),hb)
      (aligned(i,j,prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,offset,ia,ib),
        scan(f,U32.add(i,1),U32.add(j,1),prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,next,
          room_tail(f,i,old,ai,ra),room_tail(f,j,len,bj,rb)))

def minus_shift(k: Nat,+x: Nat,+y: Nat) ->
    {Nat.sub(Nat.add(k,x),Nat.add(k,y)) == Nat.sub(x,y) : Nat}:
  match k:
    case 0n: {==}
    case 1n+t: minus_shift(t,x,y)

def same_width(+k: Nat,+s: U32,+e: U32,+i: U32,+j: U32,
    start: {U32.to_nat(s) == Nat.add(k,U32.to_nat(i)) : Nat},
    end: {U32.to_nat(e) == Nat.add(k,U32.to_nat(j)) : Nat},
    ea: N.le(U32.to_nat(s),U32.to_nat(e)),eb: N.le(U32.to_nat(i),U32.to_nat(j))) ->
    {U32.sub(e,s) == U32.sub(j,i) : U32}:
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +u = U32.to_nat(i)
  +v = U32.to_nat(j)
  +n = U32.sub(e,s)
  +m = U32.sub(j,i)
  L.u32_to_nat_inj(n,m,
    %Equal.sym(Nat,U32.to_nat(n),Nat.sub(y,x),L.u32_sub_nat(e,s,ea)) : {_ == U32.to_nat(m) : Nat}
    %Equal.sym(Nat,U32.to_nat(m),Nat.sub(v,u),L.u32_sub_nat(j,i,eb)) : {Nat.sub(y,x) == _ : Nat}
    %Equal.sym(Nat,x,Nat.add(k,u),start) : {Nat.sub(y,_) == Nat.sub(v,u) : Nat}
    %Equal.sym(Nat,y,Nat.add(k,v),end) : {Nat.sub(_,Nat.add(k,u)) == Nat.sub(v,u) : Nat}
    minus_shift(k,v,u))

def cmp_shift(k: Nat,+x: Nat,+y: Nat) ->
    {Nat.cmp(Nat.add(k,x),Nat.add(k,y)) == Nat.cmp(x,y) : Cmp}:
  match k:
    case 0n: {==}
    case 1n+t: cmp_shift(t,x,y)

def same_cmp(+k: Nat,+s: U32,+e: U32,+i: U32,+j: U32,
    start: {U32.to_nat(s) == Nat.add(k,U32.to_nat(i)) : Nat},
    end: {U32.to_nat(e) == Nat.add(k,U32.to_nat(j)) : Nat}) ->
    {U32.cmp(s,e) == U32.cmp(i,j) : Cmp}:
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +u = U32.to_nat(i)
  +v = U32.to_nat(j)
  %Equal.sym(Cmp,U32.cmp(s,e),Nat.cmp(x,y),L.u32_cmp_nat(s,e)) : {_ == U32.cmp(i,j) : Cmp}
  %Equal.sym(Cmp,U32.cmp(i,j),Nat.cmp(u,v),L.u32_cmp_nat(i,j)) : {Nat.cmp(x,y) == _ : Cmp}
  %Equal.sym(Nat,x,Nat.add(k,u),start) : {Nat.cmp(_,y) == Nat.cmp(u,v) : Cmp}
  %Equal.sym(Nat,y,Nat.add(k,v),end) : {Nat.cmp(Nat.add(k,u),_) == Nat.cmp(u,v) : Cmp}
  cmp_shift(k,u,v)

def same_lt(+k: Nat,+s: U32,+e: U32,+i: U32,+j: U32,
    start: {U32.to_nat(s) == Nat.add(k,U32.to_nat(i)) : Nat},
    end: {U32.to_nat(e) == Nat.add(k,U32.to_nat(j)) : Nat}) ->
    {U32.is_lt(s,e) == U32.is_lt(i,j) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_lt,U32.cmp(s,e),U32.cmp(i,j),same_cmp(k,s,e,i,j,start,end))

def same_eq(+k: Nat,+s: U32,+e: U32,+i: U32,+j: U32,
    start: {U32.to_nat(s) == Nat.add(k,U32.to_nat(i)) : Nat},
    end: {U32.to_nat(e) == Nat.add(k,U32.to_nat(j)) : Nat}) ->
    {U32.is_eq(s,e) == U32.is_eq(i,j) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(s,e),U32.cmp(i,j),same_cmp(k,s,e,i,j,start,end))

def span_room(+s: U32,+e: U32,+len: U32,+start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.le(U32.to_nat(e),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(U32.sub(e,s)),U32.to_nat(s)),U32.to_nat(len)):
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +n = U32.to_nat(len)
  %Equal.sym(Nat,U32.to_nat(U32.sub(e,s)),Nat.sub(y,x),L.u32_sub_nat(e,s,start)) : N.le(Nat.add(_,x),n)
  %Equal.sym(Nat,Nat.add(Nat.sub(y,x),x),y,N.sub_add_cancel(y,x,start)) : N.le(_,n)
  end

def digits(+neg: Bool,+s: U32,+e: U32,+i: U32,+j: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,
    +len: U32,+b: Tree.Tree<U32>,+limit: Nat,+ca: D.Shape(old,a),+cb: D.Shape(len,b),
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),fits: N.le(limit,L.pow2(32n)),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    +start: {U32.to_nat(s) == Nat.add(String.length(prior),U32.to_nat(i)) : Nat},
    end: {U32.to_nat(e) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat},
    +ea: N.le(U32.to_nat(s),U32.to_nat(e)),+eb: N.le(U32.to_nat(i),U32.to_nat(j)),
    ba: N.le(U32.to_nat(e),U32.to_nat(old)),bb: N.le(U32.to_nat(j),U32.to_nat(len))) ->
    {Num.take_num(R.num.digits(neg,Tree.reify(U32,a),old,s,e)) ==
      Num.take_num(R.num.digits(neg,Tree.reify(U32,b),len,i,j)) : R.Num}:
  +n = U32.sub(e,s)
  +m = U32.sub(j,i)
  +size = same_width(String.length(prior),s,e,i,j,start,end,ea,eb)
  +right : N.le(Nat.add(U32.to_nat(n),U32.to_nat(i)),U32.to_nat(len)) = (
    %Equal.sym(U32,n,m,size) : N.le(Nat.add(U32.to_nat(_),U32.to_nat(i)),U32.to_nat(len))
    span_room(i,j,len,eb,bb))
  Num.digits_aligned(neg,s,e,i,j,old,a,len,b,size,
    scan(U32.to_nat(n),s,i,prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,start,span_room(s,e,old,ea,ba),right))

def pick_offset(neg: Bool,+s: U32,+e: U32,+i: U32,+j: U32,+k: Nat,+c: U32,
    start: {U32.to_nat(s) == Nat.add(k,U32.to_nat(i)) : Nat},
    a: {Bool.and(U32.is_eq(c,45),U32.is_lt(s,e)) == neg : Bool},
    b: {Bool.and(U32.is_eq(c,45),U32.is_lt(i,j)) == neg : Bool}) ->
    {U32.to_nat(Bool.pick(U32,neg,U32.add(s,1),s)) ==
      Nat.add(k,U32.to_nat(Bool.pick(U32,neg,U32.add(i,1),i))) : Nat}:
  match neg:
    case False{}: start
    case True{}:
      +x = U32.to_nat(s)
      +y = U32.to_nat(i)
      +es = U32.to_nat(e)
      +ej = U32.to_nat(j)
      +hs : N.lt(x,es) = (%L.u32_is_lt_nat(s,e) : {_ == True{} : Bool}; Model.and_right(U32.is_eq(c,45),U32.is_lt(s,e),a))
      +hi : N.lt(y,ej) = (%L.u32_is_lt_nat(i,j) : {_ == True{} : Bool}; Model.and_right(U32.is_eq(c,45),U32.is_lt(i,j),b))
      +as = Packed.add_one_nat(s,N.lt_of_le_of_lt(1n+x,es,L.pow2(32n),N.succ_le_of_lt(x,es,hs),L.u32_to_nat_lt(e)))
      +bi = Packed.add_one_nat(i,N.lt_of_le_of_lt(1n+y,ej,L.pow2(32n),N.succ_le_of_lt(y,ej,hi),L.u32_to_nat_lt(j)))
      %Equal.sym(Nat,U32.to_nat(U32.add(s,1)),1n+x,as) : {_ == Nat.add(k,U32.to_nat(U32.add(i,1))) : Nat}
      %Equal.sym(Nat,U32.to_nat(U32.add(i,1)),1n+y,bi) : {1n+x == Nat.add(k,_) : Nat}
      %Equal.sym(Nat,Nat.add(k,1n+y),1n+Nat.add(k,y),N.add_succ(k,y)) : {1n+x == _ : Nat}
      Equal.cong(Nat,Nat,p => 1n+p,x,Nat.add(k,y),start)

def number(+s: U32,+e: U32,+i: U32,+j: U32,+prior: String,+old: U32,+a: Tree.Tree<U32>,
    +len: U32,+b: Tree.Tree<U32>,+limit: Nat,+ca: D.Shape(old,a),+cb: D.Shape(len,b),
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),+sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    +start: {U32.to_nat(s) == Nat.add(String.length(prior),U32.to_nat(i)) : Nat},
    +end: {U32.to_nat(e) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat},
    +ea: N.le(U32.to_nat(s),U32.to_nat(e)),+eb: N.le(U32.to_nat(i),U32.to_nat(j)),
    +ba: N.lt(U32.to_nat(e),U32.to_nat(old)),+bb: N.lt(U32.to_nat(j),U32.to_nat(len))) ->
    {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),i,j)) : R.Num}:
  +c = Packed.peek(a,s)
  +d = Packed.peek(b,i)
  +k = String.length(prior)
  +neg = Bool.and(U32.is_eq(c,45),U32.is_lt(s,e))
  +test = Bool.and(U32.is_eq(c,45),U32.is_lt(i,j))
  +p = Bool.pick(U32,neg,U32.add(s,1),s)
  +q = Bool.pick(U32,neg,U32.add(i,1),i)
  +same = aligned(s,i,prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,start,
    N.lt_of_le_of_lt(U32.to_nat(s),U32.to_nat(e),U32.to_nat(old),ea,ba),
    N.lt_of_le_of_lt(U32.to_nat(i),U32.to_nat(j),U32.to_nat(len),eb,bb))
  +sign = Equal.cong(Bool,Bool,h => Bool.and(U32.is_eq(c,45),h),U32.is_lt(s,e),U32.is_lt(i,j),same_lt(k,s,e,i,j,start,end))
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,a),s),(Tree.reify(U32,a),c),Hub.peek(a,s)) :
    {Num.take_num(R.num.sign(old,s,e,_)) == Num.take_num(R.num(D.Buf(len,b),i,j)) : R.Num}
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,b),i),(Tree.reify(U32,b),d),Hub.peek(b,i)) :
    {Num.take_num(R.num.digits(neg,Tree.reify(U32,a),old,p,e)) == Num.take_num(R.num.sign(len,i,j,_)) : R.Num}
  %same : {Num.take_num(R.num.digits(neg,Tree.reify(U32,a),old,p,e)) == Num.take_num(R.num.sign(len,i,j,(Tree.reify(U32,b),_))) : R.Num}
  %sign : {Num.take_num(R.num.digits(neg,Tree.reify(U32,a),old,p,e)) ==
    Num.take_num(R.num.digits(_,Tree.reify(U32,b),len,Bool.pick(U32,_,U32.add(i,1),i),j)) : R.Num}
  +back = Equal.sym(Bool,neg,test,sign)
  digits(neg,p,e,q,j,prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,pick_offset(neg,s,e,i,j,k,c,start,{==},back),end,
    Num.sign_cursor(neg,s,e,c,ea,{==}),Num.sign_cursor(neg,i,j,c,eb,back),
    N.le_of_lt(U32.to_nat(e),U32.to_nat(old),ba),N.le_of_lt(U32.to_nat(j),U32.to_nat(len),bb))

def room_shift(+old: U32,+len: U32,+i: U32,+j: U32,+n: U32,+k: Nat,
    offset: {U32.to_nat(i) == Nat.add(k,U32.to_nat(j)) : Nat},
    length: {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat}) ->
    {Bytes.fits(old,i,n) == Bytes.fits(len,j,n) : Bool}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +x = U32.to_nat(old)
  +y = U32.to_nat(len)
  +w = U32.to_nat(n)
  +z = Nat.add(b,w)
  %Equal.sym(Bool,Bytes.fits(old,i,n),Nat.is_le(Nat.add(a,w),x),Pause.fits(old,i,n)) : {_ == Bytes.fits(len,j,n) : Bool}
  %Equal.sym(Bool,Bytes.fits(len,j,n),Nat.is_le(z,y),Pause.fits(len,j,n)) : {Nat.is_le(Nat.add(a,w),x) == _ : Bool}
  %Equal.sym(Nat,a,Nat.add(k,b),offset) : {Nat.is_le(Nat.add(_,w),x) == Nat.is_le(z,y) : Bool}
  %Equal.sym(Nat,x,Nat.add(k,y),length) : {Nat.is_le(Nat.add(Nat.add(k,b),w),_) == Nat.is_le(z,y) : Bool}
  %Equal.sym(Nat,Nat.add(Nat.add(k,b),w),Nat.add(k,z),N.add_assoc(k,b,w)) : {Nat.is_le(_,Nat.add(k,y)) == Nat.is_le(z,y) : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_le,Nat.cmp(Nat.add(k,z),Nat.add(k,y)),Nat.cmp(z,y),cmp_shift(k,z,y))

def length_shift(+prior: String,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,
    ca: D.Shape(old,a),cb: D.Shape(len,b),sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String}) ->
    {U32.to_nat(old) == Nat.add(String.length(prior),U32.to_nat(len)) : Nat}:
  +p = Bytes.to_string(D.Buf(old,a))
  +q = Bytes.to_string(D.Buf(len,b))
  +x = U32.to_nat(old)
  +y = U32.to_nat(len)
  +k = String.length(prior)
  %D.linked_length(old,a,limit,ca,sa,fits) : {_ == Nat.add(k,y) : Nat}
  %D.linked_length(len,b,limit,cb,sb,fits) : {String.length(p) == Nat.add(k,_) : Nat}
  %Equal.sym(String,p,prior ++ q,content) : {String.length(_) == Nat.add(k,String.length(q)) : Nat}
  Packed.length_append(prior,q)

def advance_offset(+i: U32,+j: U32,+n: U32,+k: Nat,
    offset: {U32.to_nat(i) == Nat.add(k,U32.to_nat(j)) : Nat},
    a: N.lt(Nat.add(U32.to_nat(i),U32.to_nat(n)),L.pow2(32n)),
    b: N.lt(Nat.add(U32.to_nat(j),U32.to_nat(n)),L.pow2(32n))) ->
    {U32.to_nat(U32.add(i,n)) == Nat.add(k,U32.to_nat(U32.add(j,n))) : Nat}:
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +w = U32.to_nat(n)
  %Equal.sym(Nat,U32.to_nat(U32.add(i,n)),Nat.add(x,w),L.u32_add_nat(i,n,a)) : {_ == Nat.add(k,U32.to_nat(U32.add(j,n))) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.add(j,n)),Nat.add(y,w),L.u32_add_nat(j,n,b)) : {Nat.add(x,w) == Nat.add(k,_) : Nat}
  %Equal.sym(Nat,x,Nat.add(k,y),offset) : {Nat.add(_,w) == Nat.add(k,Nat.add(y,w)) : Nat}
  N.add_assoc(k,y,w)

def word_offset(+i: U32,+j: U32,+cut: U32,
    +offset: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat}) ->
    {U32.sub(i,cut) == j : U32}:
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +k = U32.to_nat(cut)
  +bound : N.le(k,x) = (%Equal.sym(Nat,x,Nat.add(k,y),offset) : N.le(k,_); N.le_add_right(k,y))
  L.u32_to_nat_inj(U32.sub(i,cut),j,
    %Equal.sym(Nat,U32.to_nat(U32.sub(i,cut)),Nat.sub(x,k),L.u32_sub_nat(i,cut,bound)) : {_ == y : Nat}
    %Equal.sym(Nat,x,Nat.add(k,y),offset) : {Nat.sub(_,k) == y : Nat}
    %N.add_comm(y,k) : {Nat.sub(_,k) == y : Nat}
    N.add_sub_cancel(y,k))
