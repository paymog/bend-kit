import Base
import ./pure.bend as R
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-resume-proof.bend as Resume
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def present(m: Maybe<&2,Nat>) -> Type:
  match m:
    case None{}: Empty
    case Some{i}: Unit

def immediate(f: Nat, needle: String, s: String, i: Nat) ->
    {Search.first(f,True{},needle,s,i) == Some{i} : Maybe<&2,Nat>}:
  match f:
    case 0n: {==}
    case 1n+k: {==}

def first(f: Nat, hit: Bool, +extra: Nat, +needle: String, +prefix: String, +tail: String, +i: Nat,
    room: N.le(Nat.add(f,Nat.add(String.length(needle),i)),String.length(prefix)),
    found: present(Search.first(f,hit,needle,prefix,i))) ->
    {Search.first(Nat.add(f,extra),hit,needle,prefix ++ tail,i) == Search.first(f,hit,needle,prefix,i) : Maybe<&2,Nat>}:
  match f hit:
    case 0n False{}:
      Empty.absurd({Search.first(extra,False{},needle,prefix ++ tail,i) == None{} : Maybe<&2,Nat>},found)
    case 0n True{}: immediate(extra,needle,prefix ++ tail,i)
    case 1n+p True{}: {==}
    case 1n+ +p False{}:
      +n = String.length(needle)
      +len = String.length(prefix)
      +j : Nat = 1n+i
      +step : N.le(Nat.add(p,Nat.add(n,j)),len) = (
        %Equal.sym(Nat,Nat.add(p,Nat.add(n,j)),1n+Nat.add(p,Nat.add(n,i)),Search.advance_room(p,n,i)) : N.le(_,len)
        room)
      +fits = N.le_trans(Nat.add(n,j),Nat.add(p,Nat.add(n,j)),len,Packed.le_add_left(Nat.add(n,j),p),step)
      %Equal.sym(Bool,Search.window(needle,prefix ++ tail,j),Search.window(needle,prefix,j),Prefix.window_prefix(needle,prefix,tail,j,fits)) :
        {Search.first(Nat.add(p,extra),_,needle,prefix ++ tail,j) == Search.first(p,Search.window(needle,prefix,j),needle,prefix,j) : Maybe<&2,Nat>}
      first(p,Search.window(needle,prefix,j),extra,needle,prefix,tail,j,step,found)

def seek(+needle: String, +prefix: String, +tail: String, +start: Nat,
    +h: N.le(String.length(needle),String.length(prefix)), +i: N.le(start,Nat.sub(String.length(prefix),String.length(needle))),
    found: present(Search.seek(prefix,needle,start))) ->
    {Search.seek(prefix ++ tail,needle,start) == Search.seek(prefix,needle,start) : Maybe<&2,Nat>}:
  +p = String.length(prefix)
  +t = String.length(tail)
  +k = String.length(needle)
  +last = Nat.sub(p,k)
  +f = Nat.sub(last,start)
  +s = prefix ++ tail
  +newlast = Nat.sub(String.length(s),k)
  +elast : {newlast == Nat.add(last,t) : Nat} = (
    %Equal.sym(Nat,String.length(s),Nat.add(p,t),Packed.length_append(prefix,tail)) : {Nat.sub(_,k) == Nat.add(last,t) : Nat}
    Resume.appended_last(p,k,t,h))
  +j : N.le(start,newlast) = (
    %Equal.sym(Nat,newlast,Nat.add(last,t),elast) : N.le(start,_)
    N.le_trans(start,last,Nat.add(last,t),i,N.le_add_right(last,t)))
  +fuel : {Nat.sub(newlast,start) == Nat.add(f,t) : Nat} = (
    %Equal.sym(Nat,newlast,Nat.add(last,t),elast) : {Nat.sub(_,start) == Nat.add(f,t) : Nat}
    Resume.appended_last(last,start,t,i))
  +room : N.le(Nat.add(f,Nat.add(k,start)),p) = (
    %Equal.sym(Nat,Nat.add(f,Nat.add(k,start)),Nat.add(Nat.add(f,start),k),
      Equal.trans(Nat,Nat.add(f,Nat.add(k,start)),Nat.add(f,Nat.add(start,k)),Nat.add(Nat.add(f,start),k),
        Equal.cong(Nat,Nat,x => Nat.add(f,x),Nat.add(k,start),Nat.add(start,k),N.add_comm(k,start)),
        Equal.sym(Nat,Nat.add(Nat.add(f,start),k),Nat.add(f,Nat.add(start,k)),N.add_assoc(f,start,k)))) : N.le(_,p)
    %Equal.sym(Nat,Nat.add(f,start),last,N.sub_add_cancel(last,start,i)) : N.le(Nat.add(_,k),p)
    %Equal.sym(Nat,Nat.add(last,k),p,N.sub_add_cancel(p,k,h)) : N.le(_,p)
    N.le_refl(p))
  +fit = N.le_trans(Nat.add(k,start),Nat.add(f,Nat.add(k,start)),p,Packed.le_add_left(Nat.add(k,start),f),room)
  +old = Prefix.seek_range(prefix,needle,start,h,i)
  +new = Prefix.seek_range(s,needle,start,Resume.appended_room(prefix,tail,k,h),j)
  +hit = Search.window(needle,prefix,start)
  %Equal.sym(Maybe<&2,Nat>,Search.seek(s,needle,start),Search.first(Nat.sub(newlast,start),Search.window(needle,s,start),needle,s,start),new) : {_ == Search.seek(prefix,needle,start) : Maybe<&2,Nat>}
  %Equal.sym(Maybe<&2,Nat>,Search.seek(prefix,needle,start),Search.first(f,hit,needle,prefix,start),old) :
    {Search.first(Nat.sub(newlast,start),Search.window(needle,s,start),needle,s,start) == _ : Maybe<&2,Nat>}
  %Equal.sym(Nat,Nat.sub(newlast,start),Nat.add(f,t),fuel) :
    {Search.first(_,Search.window(needle,s,start),needle,s,start) == Search.first(f,hit,needle,prefix,start) : Maybe<&2,Nat>}
  %Equal.sym(Bool,Search.window(needle,s,start),hit,Prefix.window_prefix(needle,prefix,tail,start,fit)) :
    {Search.first(Nat.add(f,t),_,needle,s,start) == Search.first(f,hit,needle,prefix,start) : Maybe<&2,Nat>}
  first(f,hit,t,needle,prefix,tail,start,room,(%old : present(_); found))

def Buf(+len: U32, t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len,Tree.reify(U32,t)}

def Shape(+len: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical.go(Local.depth(Local.words(len)),Tree.reify(U32,t),len) == True{} : Bool}

def packed(+needle: String, +i: U32, +old: U32, +prior: Tree.Tree<U32>, +len: U32, +tree: Tree.Tree<U32>,
    +tail: String, +limit: Nat, +a: Shape(old,prior), +b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit), +new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)), +width: N.lt(String.length(needle),limit),
    joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    +room: N.le(String.length(needle),String.length(Bytes.to_string(Buf(old,prior)))),
    +start: N.le(U32.to_nat(i),Nat.sub(String.length(Bytes.to_string(Buf(old,prior))),String.length(needle))),
    found: present(Search.result(Bytes.find.from(Buf(old,prior),needle,i)))) ->
    {Search.result(Bytes.find.from(Buf(len,tree),needle,i)) ==
      Search.result(Bytes.find.from(Buf(old,prior),needle,i)) : Maybe<&2,Nat>}:
  +prefix = Bytes.to_string(Buf(old,prior))
  +whole = Bytes.to_string(Buf(len,tree))
  +j = U32.to_nat(i)
  +ea = Search.seek_linked_tree(old,prior,needle,i,a,limit,old_bound,fits,width)
  +eb = Search.seek_linked_tree(len,tree,needle,i,b,limit,new_bound,fits,width)
  %Equal.sym(Maybe<&2,Nat>,Search.result(Bytes.find.from(Buf(len,tree),needle,i)),Search.seek(whole,needle,j),eb) :
    {_ == Search.result(Bytes.find.from(Buf(old,prior),needle,i)) : Maybe<&2,Nat>}
  %Equal.sym(Maybe<&2,Nat>,Search.result(Bytes.find.from(Buf(old,prior),needle,i)),Search.seek(prefix,needle,j),ea) :
    {Search.seek(whole,needle,j) == _ : Maybe<&2,Nat>}
  %Equal.sym(String,whole,prefix ++ tail,joined) : {Search.seek(_,needle,j) == Search.seek(prefix,needle,j) : Maybe<&2,Nat>}
  seek(needle,prefix,tail,j,room,start,(%ea : present(_); found))

# Once every fitting window in the old prefix misses, only starts at or after
# the overlap can match. Start is the first byte after the RESP type byte.
def resume(+needle: String, +prefix: String, +suffix: String, +start: Nat, +extra: Nat,
    +length: {String.length(suffix) == 1n+extra : Nat},
    +h: N.le(String.length(needle),String.length(prefix)),
    +i: N.le(start,Nat.sub(String.length(prefix),String.length(needle))),
    miss: {Search.seek(prefix,needle,start) == None{} : Maybe<&2,Nat>}) ->
    {Search.seek(prefix ++ suffix,needle,start) ==
      Search.seek(prefix ++ suffix,needle,1n+Nat.sub(String.length(prefix),String.length(needle))) : Maybe<&2,Nat>}:
  +p = String.length(prefix)
  +k = String.length(needle)
  +last = Nat.sub(p,k)
  +r : Nat = 1n+last
  +f = Nat.sub(last,start)
  +s = prefix ++ suffix
  +end = Nat.sub(String.length(s),k)
  +end_position : {end == Nat.add(r,extra) : Nat} = (
    %Equal.sym(Nat,String.length(s),Nat.add(p,String.length(suffix)),Packed.length_append(prefix,suffix)) :
      {Nat.sub(_,k) == Nat.add(r,extra) : Nat}
    %Equal.sym(Nat,String.length(suffix),1n+extra,length) : {Nat.sub(Nat.add(p,_),k) == Nat.add(r,extra) : Nat}
    %Equal.sym(Nat,Nat.sub(Nat.add(p,1n+extra),k),Nat.add(last,1n+extra),Resume.appended_last(p,k,1n+extra,h)) :
      {_ == Nat.add(r,extra) : Nat}
    N.add_succ(last,extra))
  +resume_bound : N.le(r,end) = (
    %Equal.sym(Nat,end,Nat.add(r,extra),end_position) : N.le(r,_)
    N.le_add_right(r,extra))
  +start_bound = N.le_trans(start,r,end,N.le_trans(start,last,r,i,N.le_of_lt(last,r,N.lt_succ_self(last))),resume_bound)
  +resume_fuel : {Nat.sub(end,r) == extra : Nat} = (
    %Equal.sym(Nat,end,Nat.add(r,extra),end_position) : {Nat.sub(_,r) == extra : Nat}
    N.add_sub_cancel_left(r,extra))
  +last_start : {Nat.add(1n+f,start) == r : Nat} = (
    %Equal.sym(Nat,Nat.add(f,start),last,N.sub_add_cancel(last,start,i)) : {1n+_ == r : Nat}
    {==})
  +start_fuel : {Nat.sub(end,start) == Nat.add(1n+f,extra) : Nat} = (
    %Equal.sym(Nat,end,Nat.add(r,extra),end_position) : {Nat.sub(_,start) == Nat.add(1n+f,extra) : Nat}
    %last_start : {Nat.sub(Nat.add(_,extra),start) == Nat.add(1n+f,extra) : Nat}
    %Equal.sym(Nat,Nat.sub(Nat.add(Nat.add(1n+f,start),extra),start),Nat.add(Nat.sub(Nat.add(1n+f,start),start),extra),
      Resume.appended_last(Nat.add(1n+f,start),start,extra,Packed.le_add_left(start,1n+f))) :
      {_ == Nat.add(1n+f,extra) : Nat}
    Equal.cong(Nat,Nat,x => Nat.add(x,extra),Nat.sub(Nat.add(1n+f,start),start),1n+f,N.add_sub_cancel(1n+f,start)))
  +room : N.le(Nat.add(f,Nat.add(k,start)),p) = (
    %Equal.sym(Nat,Nat.add(k,start),Nat.add(start,k),N.add_comm(k,start)) : N.le(Nat.add(f,_),p)
    %N.add_assoc(f,start,k) : N.le(_,p)
    %Equal.sym(Nat,Nat.add(f,start),last,N.sub_add_cancel(last,start,i)) : N.le(Nat.add(_,k),p)
    %Equal.sym(Nat,Nat.add(last,k),p,N.sub_add_cancel(p,k,h)) : N.le(_,p)
    N.le_refl(p))
  +fit = N.le_trans(Nat.add(k,start),Nat.add(f,Nat.add(k,start)),p,Packed.le_add_left(Nat.add(k,start),f),room)
  +within = Resume.appended_room(prefix,suffix,k,h)
  +a = Prefix.seek_range(s,needle,start,within,start_bound)
  +b = Prefix.seek_range(s,needle,r,within,resume_bound)
  +hit = Search.window(needle,prefix,start)
  %Equal.sym(Maybe<&2,Nat>,Search.seek(s,needle,start),Search.first(Nat.sub(end,start),Search.window(needle,s,start),needle,s,start),a) :
    {_ == Search.seek(s,needle,r) : Maybe<&2,Nat>}
  %Equal.sym(Maybe<&2,Nat>,Search.seek(s,needle,r),Search.first(Nat.sub(end,r),Search.window(needle,s,r),needle,s,r),b) :
    {Search.first(Nat.sub(end,start),Search.window(needle,s,start),needle,s,start) == _ : Maybe<&2,Nat>}
  %Equal.sym(Nat,Nat.sub(end,start),Nat.add(1n+f,extra),start_fuel) :
    {Search.first(_,Search.window(needle,s,start),needle,s,start) == Search.first(Nat.sub(end,r),Search.window(needle,s,r),needle,s,r) : Maybe<&2,Nat>}
  %Equal.sym(Nat,Nat.sub(end,r),extra,resume_fuel) :
    {Search.first(Nat.add(1n+f,extra),Search.window(needle,s,start),needle,s,start) == Search.first(_,Search.window(needle,s,r),needle,s,r) : Maybe<&2,Nat>}
  %last_start : {Search.first(Nat.add(1n+f,extra),Search.window(needle,s,start),needle,s,start) == Search.first(extra,Search.window(needle,s,_),needle,s,_) : Maybe<&2,Nat>}
  %Equal.sym(Bool,Search.window(needle,s,start),hit,Prefix.window_prefix(needle,prefix,suffix,start,fit)) :
    {Search.first(Nat.add(1n+f,extra),_,needle,s,start) == Search.first(extra,Search.window(needle,s,Nat.add(1n+f,start)),needle,s,Nat.add(1n+f,start)) : Maybe<&2,Nat>}
  Prefix.skip(f,hit,extra,needle,prefix,suffix,start,room,
    (%Prefix.seek_range(prefix,needle,start,h,i) : {_ == None{} : Maybe<&2,Nat>}; miss))

def restore(n: Maybe<&2,Nat>) -> Maybe<&2,U32>:
  match n:
    case None{}: None{}
    case Some{i}: Some{U32.from_nat(i)}

def restore_position(+m: Maybe<&2,U32>) -> {restore(Search.position(m)) == m : Maybe<&2,U32>}:
  match m:
    case None{}: {==}
    case Some{+i}:
      Equal.cong(U32,Maybe<&2,U32>,x => Some{x},U32.from_nat(U32.to_nat(i)),i,L.u32_from_to_nat(i))

def same_at(+len: U32, +tree: Tree.Tree<U32>, +needle: String, +i: U32, +j: U32,
    e: {Search.result(Bytes.find.from(Buf(len,tree),needle,i)) ==
      Search.result(Bytes.find.from(Buf(len,tree),needle,j)) : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),needle,i) == Bytes.find.from(Buf(len,tree),needle,j) : Bytes.Bytes & Maybe<&2,U32>}:
  +a = Hub.find_from_tree(len,tree,needle,i)
  +b = Hub.find_from_tree(len,tree,needle,j)
  +ea = Hub.find_from_bridge(len,tree,needle,i)
  +eb = Hub.find_from_bridge(len,tree,needle,j)
  +pos : {Search.position(a) == Search.position(b) : Maybe<&2,Nat>} = (
    %ea : {Search.result(_) == Search.position(b) : Maybe<&2,Nat>}
    %eb : {Search.result(Bytes.find.from(Buf(len,tree),needle,i)) == Search.result(_) : Maybe<&2,Nat>}
    e)
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(Buf(len,tree),needle,i),(Buf(len,tree),a),ea) :
    {_ == Bytes.find.from(Buf(len,tree),needle,j) : Bytes.Bytes & Maybe<&2,U32>}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(Buf(len,tree),needle,j),(Buf(len,tree),b),eb) :
    {(Buf(len,tree),a) == _ : Bytes.Bytes & Maybe<&2,U32>}
  %restore_position(a) : {(Buf(len,tree),_) == (Buf(len,tree),b) : Bytes.Bytes & Maybe<&2,U32>}
  %restore_position(b) : {(Buf(len,tree),restore(Search.position(a))) == (Buf(len,tree),_) : Bytes.Bytes & Maybe<&2,U32>}
  Equal.cong(Maybe<&2,Nat>,Bytes.Bytes & Maybe<&2,U32>,p => (Buf(len,tree),restore(p)),Search.position(a),Search.position(b),pos)

def resume_packed(+needle: String, +i: U32, +j: U32, +old: U32, +prior: Tree.Tree<U32>, +len: U32, +tree: Tree.Tree<U32>,
    +tail: String, +extra: Nat, +limit: Nat, +a: Shape(old,prior), +b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit), +new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)), +width: N.lt(String.length(needle),limit),
    joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    after: {String.length(tail) == 1n+extra : Nat},
    +room: N.le(String.length(needle),String.length(Bytes.to_string(Buf(old,prior)))),
    +start: N.le(U32.to_nat(i),Nat.sub(String.length(Bytes.to_string(Buf(old,prior))),String.length(needle))),
    at: {U32.to_nat(j) == 1n+Nat.sub(String.length(Bytes.to_string(Buf(old,prior))),String.length(needle)) : Nat},
    miss: {Search.result(Bytes.find.from(Buf(old,prior),needle,i)) == None{} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),needle,i) == Bytes.find.from(Buf(len,tree),needle,j) : Bytes.Bytes & Maybe<&2,U32>}:
  +prefix = Bytes.to_string(Buf(old,prior))
  +whole = Bytes.to_string(Buf(len,tree))
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +first = Search.seek_linked_tree(len,tree,needle,i,b,limit,new_bound,fits,width)
  +second = Search.seek_linked_tree(len,tree,needle,j,b,limit,new_bound,fits,width)
  +earlier = Search.seek_linked_tree(old,prior,needle,i,a,limit,old_bound,fits,width)
  +old_miss : {Search.seek(prefix,needle,x) == None{} : Maybe<&2,Nat>} = (%earlier : {_ == None{} : Maybe<&2,Nat>}; miss)
  +same : {Search.result(Bytes.find.from(Buf(len,tree),needle,i)) ==
      Search.result(Bytes.find.from(Buf(len,tree),needle,j)) : Maybe<&2,Nat>} = (
    %Equal.sym(Maybe<&2,Nat>,Search.result(Bytes.find.from(Buf(len,tree),needle,i)),Search.seek(whole,needle,x),first) :
      {_ == Search.result(Bytes.find.from(Buf(len,tree),needle,j)) : Maybe<&2,Nat>}
    %Equal.sym(Maybe<&2,Nat>,Search.result(Bytes.find.from(Buf(len,tree),needle,j)),Search.seek(whole,needle,y),second) :
      {Search.seek(whole,needle,x) == _ : Maybe<&2,Nat>}
    %Equal.sym(String,whole,prefix ++ tail,joined) : {Search.seek(_,needle,x) == Search.seek(_,needle,y) : Maybe<&2,Nat>}
    %Equal.sym(Nat,y,1n+Nat.sub(String.length(prefix),String.length(needle)),at) :
      {Search.seek(prefix ++ tail,needle,x) == Search.seek(prefix ++ tail,needle,_) : Maybe<&2,Nat>}
    resume(needle,prefix,tail,x,extra,after,room,start,old_miss))
  same_at(len,tree,needle,i,j,same)

def line_state(+fuel: Nat, +kind: U32, +pos: U32, +i: U32, +j: U32, -stack: List<&1,R.Frame>,
    +len: U32, +tree: Tree.Tree<U32>,
    e: {Bytes.find.from(Buf(len,tree),"\r\n",i) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}) ->
    {R.run.state(1n+fuel,(Buf(len,tree),R.SLine{kind,pos,i,stack})) ==
      R.run.state(1n+fuel,(Buf(len,tree),R.SLine{kind,pos,j,stack})) : Bytes.Bytes & R.St}:
  %e : {R.run.state(fuel,R.head.eol(kind,pos,stack,Bytes.find.from(Buf(len,tree),"\r\n",i))) ==
    R.run.state(fuel,R.head.eol(kind,pos,stack,_)) : Bytes.Bytes & R.St}
  {==}
