import Base
import ./pure.bend as R
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ./delimiter-proof.bend as D
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(r: Array<U32> & U32 & U32 & Bool) -> U32 & U32 & Bool:
  (a,hi,lo,ok) = r
  (hi,lo,ok)

def peek_prefix(+i: U32, +old: U32, +a: Tree.Tree<U32>, +len: U32, +b: Tree.Tree<U32>, +tail: String,
    +limit: Nat, +ca: D.Shape(old,a), +cb: D.Shape(len,b), +fits: N.le(limit,L.pow2(32n)),
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    +inside: N.lt(U32.to_nat(i),U32.to_nat(old))) ->
    {Packed.peek(a,i) == Packed.peek(b,i) : U32}:
  +da = Local.depth(Local.words(old))
  +db = Local.depth(Local.words(len))
  +x = U32.to_nat(i)
  +left = Search.visible(old,a)
  +right = Search.visible(len,b)
  +size = Search.visible_len(old,a,Reverse.shape_of_canon(da,a,old,ca),limit,sa,fits)
  +in_left : N.lt(x,String.length(left)) = (%Equal.sym(Nat,String.length(left),U32.to_nat(old),size) : N.lt(x,_); inside)
  +in_right = N.lt_of_lt_of_le(x,U32.to_nat(old),U32.to_nat(len),inside,extends)
  %Equal.sym(U32,Packed.peek(a,i),Model.byte_at(left,x),
    Search.index(old,a,i,Reverse.shape_of_canon(da,a,old,ca),limit,sa,fits,inside)) : {_ == Packed.peek(b,i) : U32}
  %Equal.sym(U32,Packed.peek(b,i),Model.byte_at(right,x),
    Search.index(len,b,i,Reverse.shape_of_canon(db,b,len,cb),limit,sb,fits,in_right)) : {Model.byte_at(left,x) == _ : U32}
  %Equal.sym(String,right,left ++ tail,joined) : {Model.byte_at(left,x) == Model.byte_at(_,x) : U32}
  Equal.sym(U32,Model.byte_at(left ++ tail,x),Model.byte_at(left,x),Model.byte_at_left(left,tail,x,in_left))

def observations(n: Nat,+a: Tree.Tree<U32>,+b: Tree.Tree<U32>,+i: U32,+j: U32) -> Type:
  match n:
    case 0n: Unit
    case 1n+f:
      {Packed.peek(a,i) == Packed.peek(b,j) : U32} & observations(f,a,b,U32.add(i,1),U32.add(j,1))

def fold_aligned(n: Nat,+i: U32,+j: U32,+hi: U32,+lo: U32,+ok: Bool,+a: Tree.Tree<U32>,+b: Tree.Tree<U32>,
    same: observations(n,a,b,i,j)) ->
    {value(R.num.go(n,Bytes.peek(Tree.reify(U32,a),i),i,hi,lo,ok)) ==
      value(R.num.go(n,Bytes.peek(Tree.reify(U32,b),j),j,hi,lo,ok)) : U32 & U32 & Bool}:
  match n:
    case 0n:
      x = Tree.reify(U32,a)
      y = Tree.reify(U32,b)
      %Equal.sym(Array<U32> & U32,Bytes.peek(x,i),(x,Packed.peek(a,i)),Hub.peek(a,i)) :
        {value(R.num.go(0n,_,i,hi,lo,ok)) == value(R.num.go(0n,Bytes.peek(y,j),j,hi,lo,ok)) : U32 & U32 & Bool}
      %Equal.sym(Array<U32> & U32,Bytes.peek(y,j),(y,Packed.peek(b,j)),Hub.peek(b,j)) :
        {value(R.num.go(0n,(x,Packed.peek(a,i)),i,hi,lo,ok)) == value(R.num.go(0n,_,j,hi,lo,ok)) : U32 & U32 & Bool}
      {==}
    case 1n+ +f:
      (here,rest) = same
      x = Tree.reify(U32,a)
      y = Tree.reify(U32,b)
      +c = Packed.peek(a,i)
      +d = U32.sub(c,48)
      +p0 = ((lo .&. 65535) * 10 + d : U32)
      +p1 = ((lo >> 16n) * 10 + (p0 >> 16n) : U32)
      +upper = (hi * 10 + (p1 >> 16n) : U32)
      +lower = ((p1 << 16n) .|. (p0 .&. 65535) : U32)
      +valid = Bool.and(ok,U32.is_lt(d,10))
      %Equal.sym(Array<U32> & U32,Bytes.peek(x,i),(x,c),Hub.peek(a,i)) :
        {value(R.num.go(1n+f,_,i,hi,lo,ok)) == value(R.num.go(1n+f,Bytes.peek(y,j),j,hi,lo,ok)) : U32 & U32 & Bool}
      %Equal.sym(Array<U32> & U32,Bytes.peek(y,j),(y,Packed.peek(b,j)),Hub.peek(b,j)) :
        {value(R.num.go(1n+f,(x,c),i,hi,lo,ok)) == value(R.num.go(1n+f,_,j,hi,lo,ok)) : U32 & U32 & Bool}
      %here : {value(R.num.go(1n+f,(x,c),i,hi,lo,ok)) == value(R.num.go(1n+f,(y,_),j,hi,lo,ok)) : U32 & U32 & Bool}
      fold_aligned(f,U32.add(i,1),U32.add(j,1),upper,lower,valid,a,b,rest)

def prefix_observations(n: Nat,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String, +limit: Nat, +ca: D.Shape(old,a), +cb: D.Shape(len,b), +fits: N.le(limit,L.pow2(32n)),
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    +joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    +room: N.le(Nat.add(n,U32.to_nat(i)),U32.to_nat(old))) ->
    observations(n,a,b,i,i):
  match n:
    case 0n: Unit{}
    case 1n+ +f:
      +p = U32.to_nat(i)
      +j = U32.add(i,1)
      +end = U32.to_nat(old)
      +room1 = N.le_trans(1n+p,1n+Nat.add(f,p),end,N.succ_le_succ(p,Nat.add(f,p),Packed.le_add_left(p,f)),room)
      +bump = Packed.add_one_nat(i,N.lt_of_le_of_lt(1n+p,end,L.pow2(32n),room1,L.u32_to_nat_lt(old)))
      +inside = N.lt_of_lt_of_le(p,1n+p,end,N.lt_succ_self(p),room1)
      +rest : N.le(Nat.add(f,U32.to_nat(j)),end) = (
        %Equal.sym(Nat,U32.to_nat(j),1n+p,bump) : N.le(Nat.add(f,_),end)
        %Equal.sym(Nat,Nat.add(f,1n+p),1n+Nat.add(f,p),N.add_succ(f,p)) : N.le(_,end)
        room)
      (peek_prefix(i,old,a,len,b,tail,limit,ca,cb,fits,sa,sb,extends,joined,inside),
        prefix_observations(f,j,old,a,len,b,tail,limit,ca,cb,fits,sa,sb,extends,joined,rest))

def take_num(r: Bytes.Bytes & R.Num) -> R.Num:
  (b,n) = r
  n

def fields(+neg: Bool, r: U32 & U32 & Bool) -> R.Num:
  (hi,lo,ok) = r
  R.Num{neg,hi,lo,ok}

def fin_value(+neg: Bool, +len: U32, r: Array<U32> & U32 & U32 & Bool) ->
    {take_num(R.num.fin(neg,len,r)) == fields(neg,value(r)) : R.Num}:
  (b,hi,lo,ok) = r
  {==}

def digits_aligned(+neg: Bool,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    width: {U32.sub(e,s) == U32.sub(j,i) : U32},
    seen: observations(U32.to_nat(U32.sub(e,s)),a,b,s,i)) ->
    {take_num(R.num.digits(neg,Tree.reify(U32,a),old,s,e)) ==
      take_num(R.num.digits(neg,Tree.reify(U32,b),len,i,j)) : R.Num}:
  +k = U32.sub(e,s)
  +n = U32.to_nat(k)
  +ok = Bool.and(U32.is_lt(0,k),U32.is_le(k,19))
  left = R.num.go(n,Bytes.peek(Tree.reify(U32,a),s),s,0,0,ok)
  right = R.num.go(n,Bytes.peek(Tree.reify(U32,b),i),i,0,0,ok)
  %width : {take_num(R.num.digits(neg,Tree.reify(U32,a),old,s,e)) ==
    take_num(R.num.fin(neg,len,R.num.go(U32.to_nat(_),Bytes.peek(Tree.reify(U32,b),i),i,0,0,
      Bool.and(U32.is_lt(0,_),U32.is_le(_,19))))) : R.Num}
  %Equal.sym(R.Num,take_num(R.num.fin(neg,old,left)),fields(neg,value(left)),fin_value(neg,old,left)) :
    {_ == take_num(R.num.fin(neg,len,right)) : R.Num}
  %Equal.sym(R.Num,take_num(R.num.fin(neg,len,right)),fields(neg,value(right)),fin_value(neg,len,right)) :
    {fields(neg,value(left)) == _ : R.Num}
  Equal.cong(U32 & U32 & Bool,R.Num,fields(neg),value(left),value(right),fold_aligned(n,s,i,0,0,ok,a,b,seen))

def digits(+neg: Bool, +s: U32, +e: U32, +old: U32, +a: Tree.Tree<U32>, +len: U32, +b: Tree.Tree<U32>,
    +tail: String, +limit: Nat, +ca: D.Shape(old,a), +cb: D.Shape(len,b), +fits: N.le(limit,L.pow2(32n)),
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    +start: N.le(U32.to_nat(s),U32.to_nat(e)), end: N.le(U32.to_nat(e),U32.to_nat(old))) ->
    {take_num(R.num.digits(neg,Tree.reify(U32,a),old,s,e)) ==
      take_num(R.num.digits(neg,Tree.reify(U32,b),len,s,e)) : R.Num}:
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +k = U32.sub(e,s)
  +n = U32.to_nat(k)
  +room : N.le(Nat.add(n,x),U32.to_nat(old)) = (
    %Equal.sym(Nat,n,Nat.sub(y,x),L.u32_sub_nat(e,s,start)) : N.le(Nat.add(_,x),U32.to_nat(old))
    %Equal.sym(Nat,Nat.add(Nat.sub(y,x),x),y,N.sub_add_cancel(y,x,start)) : N.le(_,U32.to_nat(old))
    end)
  digits_aligned(neg,s,e,s,e,old,a,len,b,{==},prefix_observations(n,s,old,a,len,b,tail,limit,ca,cb,fits,sa,sb,extends,joined,room))

def sign_cursor(neg: Bool, +s: U32, +e: U32, +c: U32,
    start: N.le(U32.to_nat(s),U32.to_nat(e)),
    neg_test: {Bool.and(U32.is_eq(c,45),U32.is_lt(s,e)) == neg : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32,neg,U32.add(s,1),s)),U32.to_nat(e)):
  match neg:
    case False{}: start
    case True{}:
      +x = U32.to_nat(s)
      +y = U32.to_nat(e)
      +less : N.lt(x,y) = (%L.u32_is_lt_nat(s,e) : {_ == True{} : Bool}; Model.and_right(U32.is_eq(c,45),U32.is_lt(s,e),neg_test))
      +bound = N.succ_le_of_lt(x,y,less)
      %Equal.sym(Nat,U32.to_nat(U32.add(s,1)),1n+x,
        Packed.add_one_nat(s,N.lt_of_le_of_lt(1n+x,y,L.pow2(32n),bound,L.u32_to_nat_lt(e)))) : N.le(_,y)
      bound

def num_prefix(+s: U32, +e: U32, +old: U32, +a: Tree.Tree<U32>, +len: U32, +b: Tree.Tree<U32>,
    +tail: String, +limit: Nat, +ca: D.Shape(old,a), +cb: D.Shape(len,b), +fits: N.le(limit,L.pow2(32n)),
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    +joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    +start: N.le(U32.to_nat(s),U32.to_nat(e)), +end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    {take_num(R.num(D.Buf(old,a),s,e)) == take_num(R.num(D.Buf(len,b),s,e)) : R.Num}:
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +p = U32.to_nat(old)
  +inside = N.lt_of_le_of_lt(x,y,p,start,end)
  +c = Packed.peek(a,s)
  +neg = Bool.and(U32.is_eq(c,45),U32.is_lt(s,e))
  +first = Bool.pick(U32,neg,U32.add(s,1),s)
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,a),s),(Tree.reify(U32,a),c),Hub.peek(a,s)) :
    {take_num(R.num.sign(old,s,e,_)) == take_num(R.num(D.Buf(len,b),s,e)) : R.Num}
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,b),s),(Tree.reify(U32,b),Packed.peek(b,s)),Hub.peek(b,s)) :
    {take_num(R.num.digits(neg,Tree.reify(U32,a),old,first,e)) == take_num(R.num.sign(len,s,e,_)) : R.Num}
  %peek_prefix(s,old,a,len,b,tail,limit,ca,cb,fits,sa,sb,extends,joined,inside) :
    {take_num(R.num.digits(neg,Tree.reify(U32,a),old,first,e)) == take_num(R.num.sign(len,s,e,(Tree.reify(U32,b),_))) : R.Num}
  digits(neg,first,e,old,a,len,b,tail,limit,ca,cb,fits,sa,sb,extends,joined,
    sign_cursor(neg,s,e,c,start,{==}),N.le_of_lt(y,p,end))

def raw_array(r: Array<U32> & U32 & U32 & Bool) -> Array<U32>:
  (a,hi,lo,ok) = r
  a

def array_fold_of(n: Nat, +i: U32, +hi: U32, +lo: U32, +ok: Bool, +t: Tree.Tree<U32>) ->
    {raw_array(R.num.go(n,(Tree.reify(U32,t),Packed.peek(t,i)),i,hi,lo,ok)) == Tree.reify(U32,t) : Array<U32>}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      +j = U32.add(i,1)
      +d = U32.sub(Packed.peek(t,i),48)
      +p0 = ((lo .&. 65535) * 10 + d : U32)
      +p1 = ((lo >> 16n) * 10 + (p0 >> 16n) : U32)
      +high = (hi * 10 + (p1 >> 16n) : U32)
      +low = ((p1 << 16n) .|. (p0 .&. 65535) : U32)
      +good = Bool.and(ok,U32.is_lt(d,10))
      %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),j),(Tree.reify(U32,t),Packed.peek(t,j)),Hub.peek(t,j)) :
        {raw_array(R.num.go(f,_,j,high,low,good)) == Tree.reify(U32,t) : Array<U32>}
      array_fold_of(f,j,high,low,good,t)

def array_fold(n: Nat, +i: U32, +hi: U32, +lo: U32, +ok: Bool, +t: Tree.Tree<U32>) ->
    {raw_array(R.num.go(n,Bytes.peek(Tree.reify(U32,t),i),i,hi,lo,ok)) == Tree.reify(U32,t) : Array<U32>}:
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),i),(Tree.reify(U32,t),Packed.peek(t,i)),Hub.peek(t,i)) :
    {raw_array(R.num.go(n,_,i,hi,lo,ok)) == Tree.reify(U32,t) : Array<U32>}
  array_fold_of(n,i,hi,lo,ok,t)

def fin_pair(+neg: Bool, +len: U32, r: Array<U32> & U32 & U32 & Bool) ->
    {R.num.fin(neg,len,r) == (Bytes.Bytes{len,raw_array(r)},fields(neg,value(r))) : Bytes.Bytes & R.Num}:
  (a,hi,lo,ok) = r
  {==}

def digits_pair(+neg: Bool, +len: U32, +t: Tree.Tree<U32>, +s: U32, +e: U32) ->
    {R.num.digits(neg,Tree.reify(U32,t),len,s,e) ==
      (D.Buf(len,t),take_num(R.num.digits(neg,Tree.reify(U32,t),len,s,e))) : Bytes.Bytes & R.Num}:
  +k = U32.sub(e,s)
  +n = U32.to_nat(k)
  +ok = Bool.and(U32.is_lt(0,k),U32.is_le(k,19))
  -r = R.num.go(n,Bytes.peek(Tree.reify(U32,t),s),s,0,0,ok)
  %Equal.sym(R.Num,take_num(R.num.fin(neg,len,r)),fields(neg,value(r)),fin_value(neg,len,R.num.go(n,Bytes.peek(Tree.reify(U32,t),s),s,0,0,ok))) :
    {R.num.digits(neg,Tree.reify(U32,t),len,s,e) == (D.Buf(len,t),_) : Bytes.Bytes & R.Num}
  %array_fold(n,s,0,0,ok,t) :
    {R.num.fin(neg,len,R.num.go(n,Bytes.peek(Tree.reify(U32,t),s),s,0,0,ok)) ==
      (Bytes.Bytes{len,_},fields(neg,value(R.num.go(n,Bytes.peek(Tree.reify(U32,t),s),s,0,0,ok)))) : Bytes.Bytes & R.Num}
  fin_pair(neg,len,R.num.go(n,Bytes.peek(Tree.reify(U32,t),s),s,0,0,ok))

def num_pair(+len: U32,+t: Tree.Tree<U32>,+s: U32,+e: U32) ->
    {R.num(D.Buf(len,t),s,e) == (D.Buf(len,t),take_num(R.num(D.Buf(len,t),s,e))) : Bytes.Bytes & R.Num}:
  +c = Packed.peek(t,s)
  +neg = Bool.and(U32.is_eq(c,45),U32.is_lt(s,e))
  +first = Bool.pick(U32,neg,U32.add(s,1),s)
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),s),(Tree.reify(U32,t),c),Hub.peek(t,s)) :
    {R.num.sign(len,s,e,_) == (D.Buf(len,t),take_num(R.num.sign(len,s,e,_))) : Bytes.Bytes & R.Num}
  digits_pair(neg,len,t,first,e)
