import Base
import ./pure.bend as R
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-resume-proof.bend as Resume
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/append-proof.bend as Packed
import ../bytes/reverse-proof.bend as Reverse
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

def linked_visible(+len: U32, +tree: Tree.Tree<U32>, +limit: Nat, +shape: Shape(len,tree),
    +size: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n))) ->
    {Bytes.to_string(Buf(len,tree)) == Search.visible(len,tree) : String}:
  +d = Local.depth(Local.words(len))
  +s = Search.visible(len,tree)
  Equal.trans(String,Bytes.to_string(Buf(len,tree)),Packed.to_string(len,tree),s,
    Hub.to_string.tree(len,tree),
    Reverse.to_string_take(d,tree,len,Reverse.shape_of_canon(d,tree,len,shape),Reverse.depth_of(len,limit,size,fits),
      Reverse.cap_of(len,limit,size,fits),L.u32_to_nat_lt(len)))

def linked_length(+len: U32, +tree: Tree.Tree<U32>, +limit: Nat, +shape: Shape(len,tree),
    +size: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n))) ->
    {String.length(Bytes.to_string(Buf(len,tree))) == U32.to_nat(len) : Nat}:
  +d = Local.depth(Local.words(len))
  +s = Search.visible(len,tree)
  +exact = linked_visible(len,tree,limit,shape,size,fits)
  %Equal.sym(String,Bytes.to_string(Buf(len,tree)),s,exact) : {String.length(_) == U32.to_nat(len) : Nat}
  Search.visible_len(len,tree,Reverse.shape_of_canon(d,tree,len,shape),limit,size,fits)

def crlf_overlap(p: Nat, +s: Nat, h: N.lt(s,Nat.sub(p,1n))) ->
    N.le(2n,p) & N.le(s,Nat.sub(p,2n)) & {Nat.sub(p,1n) == 1n+Nat.sub(p,2n) : Nat}:
  match p:
    case 0n: Empty.absurd(N.le(2n,0n) & N.le(s,0n) & {0n == 1n : Nat},N.lt_zero(s,h))
    case 1n: Empty.absurd(N.le(2n,1n) & N.le(s,0n) & {0n == 1n : Nat},N.lt_zero(s,h))
    case 2n+ +k:
      (N.succ_le_succ(1n,1n+k,N.succ_le_succ(0n,k,N.zero_le(k))),
        (%Equal.sym(Nat,Nat.sub(k,0n),k,N.sub_zero(k)) : N.le(s,_); N.le_of_lt_succ(s,k,h)),
        Equal.cong(Nat,Nat,x => 1n+x,k,Nat.sub(k,0n),Equal.sym(Nat,Nat.sub(k,0n),k,N.sub_zero(k))))

def max_pick(a: U32, b: U32) -> {U32.max(a,b) == Bool.pick(U32,U32.is_lt(a,b),b,a) : U32}:
  match a b:
    case U32{x} U32{y}: {==}

def selected(take: Bool, +s: U32, +j: U32, +len: U32, +tree: Tree.Tree<U32>,
    e: {U32.is_lt(s,j) == take : Bool},
    proof: N.lt(U32.to_nat(s),U32.to_nat(j)) ->
      {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",Bool.pick(U32,take,j,s)) : Bytes.Bytes & Maybe<&2,U32>}:
  match take:
    case False{}: {==}
    case True{}:
      proof(Equal.trans(Bool,Nat.is_lt(U32.to_nat(s),U32.to_nat(j)),U32.is_lt(s,j),True{},
        Equal.sym(Bool,U32.is_lt(s,j),Nat.is_lt(U32.to_nat(s),U32.to_nat(j)),L.u32_is_lt_nat(s,j)),e))

def at_overlap(take: Bool, +s: U32, +j: U32, +len: U32, +tree: Tree.Tree<U32>,
    +e: {U32.is_lt(s,j) == take : Bool},
    proof: N.lt(U32.to_nat(s),U32.to_nat(j)) ->
      {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",U32.max(s,j)) : Bytes.Bytes & Maybe<&2,U32>}:
  %Equal.sym(U32,U32.max(s,j),Bool.pick(U32,U32.is_lt(s,j),j,s),max_pick(s,j)) :
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",_) : Bytes.Bytes & Maybe<&2,U32>}
  %Equal.sym(Bool,U32.is_lt(s,j),take,e) :
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",Bool.pick(U32,_,j,s)) : Bytes.Bytes & Maybe<&2,U32>}
  selected(take,s,j,len,tree,e,proof)

def resume_crlf_fit(+s: U32, +j: U32, +old: U32, +prior: Tree.Tree<U32>, +len: U32, +tree: Tree.Tree<U32>,
    +tail: String, +extra: Nat, +limit: Nat, +a: Shape(old,prior), +b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit), +new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)), width: N.lt(2n,limit),
    joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    after: {String.length(tail) == 1n+extra : Nat},
    miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)) == None{} : Maybe<&2,Nat>},
    sub: {U32.to_nat(j) == Nat.sub(U32.to_nat(old),1n) : Nat},
    bounds: N.le(2n,U32.to_nat(old)) & N.le(U32.to_nat(s),Nat.sub(U32.to_nat(old),2n)) &
      {Nat.sub(U32.to_nat(old),1n) == 1n+Nat.sub(U32.to_nat(old),2n) : Nat}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) ==
      Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}:
  (room,start,edge) = bounds
  +p = U32.to_nat(old)
  +x = U32.to_nat(s)
  +n = String.length(Bytes.to_string(Buf(old,prior)))
  +length = linked_length(old,prior,limit,a,old_bound,fits)
  +exact = Equal.sym(Nat,n,p,length)
  resume_packed("\r\n",s,j,old,prior,len,tree,tail,extra,limit,a,b,old_bound,new_bound,fits,width,joined,after,
    (%exact : N.le(2n,_); room),
    (%exact : N.le(x,Nat.sub(_,2n)); start),
    (%exact : {U32.to_nat(j) == 1n+Nat.sub(_,2n) : Nat}
     Equal.trans(Nat,U32.to_nat(j),Nat.sub(p,1n),1n+Nat.sub(p,2n),sub,edge)),miss)

def resume_crlf(+s: U32, +old: U32, +prior: Tree.Tree<U32>, +len: U32, +tree: Tree.Tree<U32>,
    +tail: String, +extra: Nat, +limit: Nat, +a: Shape(old,prior), +b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit), +new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)), width: N.lt(2n,limit),
    positive: N.le(1n,U32.to_nat(old)),
    joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    after: {String.length(tail) == 1n+extra : Nat},
    miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)) == None{} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) ==
      Bytes.find.from(Buf(len,tree),"\r\n",U32.max(s,U32.sub(old,1))) : Bytes.Bytes & Maybe<&2,U32>}:
  +j = U32.sub(old,1)
  +p = U32.to_nat(old)
  +x = U32.to_nat(s)
  +sub = L.u32_sub_nat(old,1,positive)
  at_overlap(U32.is_lt(s,j),s,j,len,tree,{==},h =>
    +above : N.lt(x,Nat.sub(p,1n)) = (%sub : N.lt(x,_); h)
    resume_crlf_fit(s,j,old,prior,len,tree,tail,extra,limit,a,b,old_bound,new_bound,fits,width,joined,after,
      miss,sub,crlf_overlap(p,x,above)))

def replace_buffer(b: Bytes.Bytes, r: Bytes.Bytes & R.St) -> Bytes.Bytes & R.St:
  (prior,state) = r
  (b,state)

# head.wait preserves the original type byte and aggregate stack. Only the
# earliest still-viable CRLF candidate moves when a nonempty suffix arrives.
def resume_head_wait(+fuel: Nat, +kind: U32, +pos: U32, -stack: List<&1,R.Frame>,
    +old: U32, +prior: Tree.Tree<U32>, +len: U32, +tree: Tree.Tree<U32>,
    +tail: String, +extra: Nat, +limit: Nat, +a: Shape(old,prior), +b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit), +new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)), width: N.lt(2n,limit), positive: N.le(1n,U32.to_nat(old)),
    joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    after: {String.length(tail) == 1n+extra : Nat},
    miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",U32.add(pos,1))) == None{} : Maybe<&2,Nat>}) ->
    {R.run.state(1n+fuel,(Buf(len,tree),R.SLine{kind,pos,U32.add(pos,1),stack})) ==
      R.run.state(1n+fuel,replace_buffer(Buf(len,tree),
        R.run.state(1n,R.head.wait(kind,pos,stack,(Buf(old,prior),old))))) : Bytes.Bytes & R.St}:
  +s = U32.add(pos,1)
  line_state(fuel,kind,pos,s,U32.max(s,U32.sub(old,1)),stack,len,tree,
    resume_crlf(s,old,prior,len,tree,tail,extra,limit,a,b,old_bound,new_bound,fits,width,positive,joined,after,miss))

def joined_visible(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    ca: Shape(old,a), cb: Shape(len,b), sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    sb: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n)),
    joined: {Bytes.to_string(Buf(len,b)) == Bytes.to_string(Buf(old,a)) ++ tail : String}) ->
    {Search.visible(len,b) == Search.visible(old,a) ++ tail : String}:
  %linked_visible(len,b,limit,cb,sb,fits) : {_ == Search.visible(old,a) ++ tail : String}
  %linked_visible(old,a,limit,ca,sa,fits) : {Bytes.to_string(Buf(len,b)) == _ ++ tail : String}
  joined

def visible_window(+needle: String,+i: Nat,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    ca: Shape(old,a), sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), fits: N.le(limit,L.pow2(32n)),
    joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    room: N.le(Nat.add(String.length(needle),i),U32.to_nat(old))) ->
    {Search.window(needle,Search.visible(len,b),i) == Search.window(needle,Search.visible(old,a),i) : Bool}:
  +p = Search.visible(old,a)
  +d = Local.depth(Local.words(old))
  %Equal.sym(String,Search.visible(len,b),p ++ tail,joined) : {Search.window(needle,_,i) == Search.window(needle,p,i) : Bool}
  +length = Search.visible_len(old,a,Reverse.shape_of_canon(d,a,old,ca),limit,sa,fits)
  Prefix.window_prefix(needle,p,tail,i,
    (%Equal.sym(Nat,String.length(p),U32.to_nat(old),length) : N.le(Nat.add(String.length(needle),i),_); room))

def crlf_bridge(+len: U32,+t: Tree.Tree<U32>,+i: U32) ->
    {R.crlf.at(Buf(len,t),i) == (Buf(len,t),Hub.find_match("\r\n",t,i)) : Bytes.Bytes & Bool}:
  %Equal.sym(Array<U32> & Bool,Bytes.at(Tree.reify(U32,t),"\r\n",i),(Tree.reify(U32,t),Hub.find_match("\r\n",t,i)),
    Hub.find_match_bridge("\r\n",t,i)) : {Bytes.at.fin(len,_) == (Buf(len,t),Hub.find_match("\r\n",t,i)) : Bytes.Bytes & Bool}
  {==}

def crlf_prefix(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +ca: Shape(old,a), cb: Shape(len,b), +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    sb: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n)),
    extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    joined: {Search.visible(len,b) == Search.visible(old,a) ++ tail : String},
    +room: N.le(Nat.add(2n,U32.to_nat(i)),U32.to_nat(old))) ->
    {Hub.find_match("\r\n",b,i) == Hub.find_match("\r\n",a,i) : Bool}:
  +x = U32.to_nat(i)
  +p = Search.visible(old,a)
  +q = Search.visible(len,b)
  +inside = N.le_trans(Nat.add(2n,x),U32.to_nat(old),U32.to_nat(len),room,extends)
  %Equal.sym(Bool,Hub.find_match("\r\n",b,i),Search.window("\r\n",q,x),Search.window_tree("\r\n",len,b,i,cb,limit,sb,fits,inside)) :
    {_ == Hub.find_match("\r\n",a,i) : Bool}
  %Equal.sym(Bool,Hub.find_match("\r\n",a,i),Search.window("\r\n",p,x),Search.window_tree("\r\n",old,a,i,ca,limit,sa,fits,room)) :
    {Search.window("\r\n",q,x) == _ : Bool}
  visible_window("\r\n",x,old,a,len,b,tail,limit,ca,sa,fits,joined,room)

def reify_result(+len: U32,+t: Tree.Tree<U32>,+needle: String,+i: U32,+expected: Maybe<&2,U32>,
    found: {Search.result(Bytes.find.from(Buf(len,t),needle,i)) == Search.position(expected) : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,t),needle,i) == (Buf(len,t),expected) : Bytes.Bytes & Maybe<&2,U32>}:
  +m = Hub.find_from_tree(len,t,needle,i)
  +bridge = Hub.find_from_bridge(len,t,needle,i)
  +pos : {Search.position(m) == Search.position(expected) : Maybe<&2,Nat>} = (
    %bridge : {Search.result(_) == Search.position(expected) : Maybe<&2,Nat>}
    found)
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(Buf(len,t),needle,i),(Buf(len,t),m),bridge) :
    {_ == (Buf(len,t),expected) : Bytes.Bytes & Maybe<&2,U32>}
  %restore_position(m) : {(Buf(len,t),_) == (Buf(len,t),expected) : Bytes.Bytes & Maybe<&2,U32>}
  %restore_position(expected) : {(Buf(len,t),restore(Search.position(m))) == (Buf(len,t),_) : Bytes.Bytes & Maybe<&2,U32>}
  Equal.cong(Maybe<&2,Nat>,Bytes.Bytes & Maybe<&2,U32>,p => (Buf(len,t),restore(p)),Search.position(m),Search.position(expected),pos)

def keep_delimiter(+i: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat, ca: Shape(old,a), cb: Shape(len,b),
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    fits: N.le(limit,L.pow2(32n)), width: N.lt(2n,limit),
    joined: {Bytes.to_string(Buf(len,b)) == Bytes.to_string(Buf(old,a)) ++ tail : String},
    room: N.le(2n,String.length(Bytes.to_string(Buf(old,a)))),
    start: N.le(U32.to_nat(i),Nat.sub(String.length(Bytes.to_string(Buf(old,a))),2n)),
    +found: {Search.result(Bytes.find.from(Buf(old,a),"\r\n",i)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,b),"\r\n",i) == (Buf(len,b),Some{e}) : Bytes.Bytes & Maybe<&2,U32>}:
  +there = Search.result(Bytes.find.from(Buf(old,a),"\r\n",i))
  witness : present(there) = (%Equal.sym(Maybe<&2,Nat>,there,Some{U32.to_nat(e)},found) : present(_); Unit{})
  reify_result(len,b,"\r\n",i,Some{e},
    Equal.trans(Maybe<&2,Nat>,Search.result(Bytes.find.from(Buf(len,b),"\r\n",i)),there,Some{U32.to_nat(e)},
      packed("\r\n",i,old,a,len,b,tail,limit,ca,cb,sa,sb,fits,width,joined,room,start,witness),found))

def hit_after(f: Nat, hit: Bool,+needle: String,+s: String,+i: Nat,+e: Nat,
    found: {Search.first(f,hit,needle,s,i) == Some{e} : Maybe<&2,Nat>}) -> N.le(i,e):
  match f hit:
    case 0n True{}:
      %found : N.le(i,Hit.index(_))
      N.le_refl(i)
    case 1n+p True{}:
      %found : N.le(i,Hit.index(_))
      N.le_refl(i)
    case 0n False{}:
      Empty.absurd(N.le(i,e),Prefix.some_not_none(e,Equal.sym(Maybe<&2,Nat>,None{},Some{e},found)))
    case 1n+ +p False{}:
      N.le_trans(i,1n+i,e,N.le_of_lt(i,1n+i,N.lt_succ_self(i)),hit_after(p,Search.window(needle,s,1n+i),needle,s,1n+i,e,found))

def hit_in_range(short: Bool,past: Bool,+needle: String,+s: String,+i: Nat,+e: Nat,
    short_test: {Nat.is_lt(String.length(s),String.length(needle)) == short : Bool},
    past_test: {Nat.is_lt(Nat.sub(String.length(s),String.length(needle)),i) == past : Bool},
    +found: {Search.first_range(short,past,Nat.sub(Nat.sub(String.length(s),String.length(needle)),i),needle,s,i) ==
      Some{e} : Maybe<&2,Nat>}) ->
    N.le(String.length(needle),String.length(s)) &
    N.le(i,Nat.sub(String.length(s),String.length(needle))) &
    N.le(i,e) & N.le(Nat.add(e,String.length(needle)),String.length(s)):
  match short past:
    case True{} _:
      Empty.absurd(N.le(String.length(needle),String.length(s)) & N.le(i,Nat.sub(String.length(s),String.length(needle))) &
        N.le(i,e) & N.le(Nat.add(e,String.length(needle)),String.length(s)),
        Prefix.some_not_none(e,Equal.sym(Maybe<&2,Nat>,None{},Some{e},found)))
    case False{} True{}:
      Empty.absurd(N.le(String.length(needle),String.length(s)) & N.le(i,Nat.sub(String.length(s),String.length(needle))) &
        N.le(i,e) & N.le(Nat.add(e,String.length(needle)),String.length(s)),
        Prefix.some_not_none(e,Equal.sym(Maybe<&2,Nat>,None{},Some{e},found)))
    case False{} False{}:
      +k = String.length(needle)
      +n = String.length(s)
      +last = Nat.sub(n,k)
      +span = Nat.sub(last,i)
      +fit = N.le_of_not_lt(n,k,short_test)
      +start = N.le_of_not_lt(last,i,past_test)
      +end : N.le(e,last) = (%N.sub_add_cancel(last,i,start) : N.le(e,_); Hit.hit_bound(span,Search.window(needle,s,i),needle,s,i,e,found))
      +within : N.le(Nat.add(e,k),n) = (%N.sub_add_cancel(n,k,fit) : N.le(Nat.add(e,k),_); N.add_le_add_right(e,last,k,end))
      (fit,start,hit_after(span,Search.window(needle,s,i),needle,s,i,e,found),within)

def seek_bounds(+needle: String,+s: String,+i: Nat,+e: Nat,
    found: {Search.seek(s,needle,i) == Some{e} : Maybe<&2,Nat>}) ->
    N.le(String.length(needle),String.length(s)) &
    N.le(i,Nat.sub(String.length(s),String.length(needle))) &
    N.le(i,e) & N.le(Nat.add(e,String.length(needle)),String.length(s)):
  +k = String.length(needle)
  +n = String.length(s)
  hit_in_range(Nat.is_lt(n,k),Nat.is_lt(Nat.sub(n,k),i),needle,s,i,e,{==},{==},found)

def past_hit(+n: Nat,+i: Nat,+e: Nat,h: N.lt(Nat.sub(n,2n),i),
    bounds: N.le(2n,n) & N.le(i,Nat.sub(n,2n)) & N.le(i,e) & N.le(Nat.add(e,2n),n)) ->
    {Some{e} == None{} : Maybe<&2,Nat>}:
  (room,start,lo,hi) = bounds
  Empty.absurd({Some{e} == None{} : Maybe<&2,Nat>},
    N.lt_irrefl(i)(N.lt_of_le_of_lt(i,Nat.sub(n,2n),i,start,h)))

def seek_past_result(m: Maybe<&2,Nat>,+s: String,+i: Nat,h: N.lt(Nat.sub(String.length(s),2n),i),
    exact: {Search.seek(s,"\r\n",i) == m : Maybe<&2,Nat>}) -> {m == None{} : Maybe<&2,Nat>}:
  match m:
    case None{}: {==}
    case Some{+e}: past_hit(String.length(s),i,e,h,seek_bounds("\r\n",s,i,e,exact))

def seek_past(+s: String,+i: Nat,h: N.lt(Nat.sub(String.length(s),2n),i)) ->
    {Search.seek(s,"\r\n",i) == None{} : Maybe<&2,Nat>}:
  seek_past_result(Search.seek(s,"\r\n",i),s,i,h,{==})

def empty_search(+x: String,+n: Nat,+i: Nat,+p: Nat,+length: {String.length(x) == n : Nat},
    +at: {p == Nat.sub(n,1n) : Nat},+edge: {Nat.sub(n,1n) == 1n+Nat.sub(n,2n) : Nat},
    miss: {Search.seek(x,"\r\n",i) == None{} : Maybe<&2,Nat>}) ->
    {Search.seek(x,"\r\n",i) == Search.seek(x,"\r\n",p) : Maybe<&2,Nat>}:
  +past : N.lt(Nat.sub(String.length(x),2n),p) = (
    %Equal.sym(Nat,String.length(x),n,length) : N.lt(Nat.sub(_,2n),p)
    %Equal.sym(Nat,p,Nat.sub(n,1n),at) : N.lt(Nat.sub(n,2n),_)
    %Equal.sym(Nat,Nat.sub(n,1n),1n+Nat.sub(n,2n),edge) : N.lt(Nat.sub(n,2n),_)
    N.lt_succ_self(Nat.sub(n,2n)))
  Equal.trans(Maybe<&2,Nat>,Search.seek(x,"\r\n",i),None{},Search.seek(x,"\r\n",p),miss,
    Equal.sym(Maybe<&2,Nat>,Search.seek(x,"\r\n",p),None{},seek_past(x,p,past)))

def linked_same(+x: String,+y: String,+i: Nat,+j: Nat,+same: {y == x : String},
    +first: Maybe<&2,Nat>,+second: Maybe<&2,Nat>,
    a: {first == Search.seek(y,"\r\n",i) : Maybe<&2,Nat>},b: {second == Search.seek(y,"\r\n",j) : Maybe<&2,Nat>},
    eq: {Search.seek(x,"\r\n",i) == Search.seek(x,"\r\n",j) : Maybe<&2,Nat>}) ->
    {first == second : Maybe<&2,Nat>}:
  Equal.trans(Maybe<&2,Nat>,first,Search.seek(x,"\r\n",i),second,
    Equal.trans(Maybe<&2,Nat>,first,Search.seek(y,"\r\n",i),Search.seek(x,"\r\n",i),a,
      Equal.cong(String,Maybe<&2,Nat>,s => Search.seek(s,"\r\n",i),y,x,same)),
    Equal.trans(Maybe<&2,Nat>,Search.seek(x,"\r\n",i),Search.seek(x,"\r\n",j),second,eq,
      Equal.sym(Maybe<&2,Nat>,second,Search.seek(x,"\r\n",j),
        Equal.trans(Maybe<&2,Nat>,second,Search.seek(y,"\r\n",j),Search.seek(x,"\r\n",j),b,
          Equal.cong(String,Maybe<&2,Nat>,s => Search.seek(s,"\r\n",j),y,x,same)))))

def pull_miss(+x: String,+i: Nat,+r: Maybe<&2,Nat>,linked: {r == Search.seek(x,"\r\n",i) : Maybe<&2,Nat>},
    miss: {r == None{} : Maybe<&2,Nat>}) -> {Search.seek(x,"\r\n",i) == None{} : Maybe<&2,Nat>}:
  Equal.trans(Maybe<&2,Nat>,Search.seek(x,"\r\n",i),r,None{},Equal.sym(Maybe<&2,Nat>,r,Search.seek(x,"\r\n",i),linked),miss)

def empty_equality(+s: U32,+j: U32,+len: U32,+tree: Tree.Tree<U32>,+limit: Nat,+b: Shape(len,tree),
    +bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),
    +x: String,+same: {Bytes.to_string(Buf(len,tree)) == x : String},
    eq: {Search.seek(x,"\r\n",U32.to_nat(s)) == Search.seek(x,"\r\n",U32.to_nat(j)) : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}:
  +y = Bytes.to_string(Buf(len,tree))
  +first = Search.result(Bytes.find.from(Buf(len,tree),"\r\n",s))
  +second = Search.result(Bytes.find.from(Buf(len,tree),"\r\n",j))
  same_at(len,tree,"\r\n",s,j,linked_same(x,y,U32.to_nat(s),U32.to_nat(j),same,first,second,
    Search.seek_linked_tree(len,tree,"\r\n",s,b,limit,bound,fits,width),
    Search.seek_linked_tree(len,tree,"\r\n",j,b,limit,bound,fits,width),eq))

def empty_overlap(+s: U32,+j: U32,+old: U32,+prior: Tree.Tree<U32>,+len: U32,+tree: Tree.Tree<U32>,
    +limit: Nat,+a: Shape(old,prior),+b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit),+new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),
    +same: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) : String},
    +last: {U32.to_nat(j) == Nat.sub(U32.to_nat(old),1n) : Nat},
    +edge: {Nat.sub(U32.to_nat(old),1n) == 1n+Nat.sub(U32.to_nat(old),2n) : Nat},
    +miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)) == None{} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}:
  +x = Bytes.to_string(Buf(old,prior))
  +i = U32.to_nat(s)
  empty_equality(s,j,len,tree,limit,b,new_bound,fits,width,x,same,
    empty_search(x,U32.to_nat(old),i,U32.to_nat(j),linked_length(old,prior,limit,a,old_bound,fits),last,edge,
      pull_miss(x,i,Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)),
        Search.seek_linked_tree(old,prior,"\r\n",s,a,limit,old_bound,fits,width),miss)))

def empty_overlap_at(+s: U32,+j: U32,+old: U32,+prior: Tree.Tree<U32>,+len: U32,+tree: Tree.Tree<U32>,
    +limit: Nat,+a: Shape(old,prior),+b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit),+new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)),width: N.lt(2n,limit),
    +same: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) : String},
    +last: {U32.to_nat(j) == Nat.sub(U32.to_nat(old),1n) : Nat},
    bounds: N.le(2n,U32.to_nat(old)) & N.le(U32.to_nat(s),Nat.sub(U32.to_nat(old),2n)) &
      {Nat.sub(U32.to_nat(old),1n) == 1n+Nat.sub(U32.to_nat(old),2n) : Nat},
    miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)) == None{} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",j) : Bytes.Bytes & Maybe<&2,U32>}:
  (room,start,edge) = bounds
  empty_overlap(s,j,old,prior,len,tree,limit,a,b,old_bound,new_bound,fits,width,same,last,edge,miss)

def joined_empty(+x: String,+y: String,+tail: String,joined: {y == x ++ tail : String},empty: {tail == "" : String}) ->
    {y == x : String}:
  Equal.trans(String,y,x ++ tail,x,joined,Equal.trans(String,x ++ tail,x ++ "",x,
    Equal.cong(String,String,s => x ++ s,tail,"",empty),Resume.append_nil(x)))

type Suffix<-tail: String> is Data:
  EmptySuffix{same: {tail == "" : String}}
  NonemptySuffix{+extra: Nat, length: {String.length(tail) == 1n+extra : Nat}}

def resume_crlf_suffix(+s: U32,+old: U32,+prior: Tree.Tree<U32>,+len: U32,+tree: Tree.Tree<U32>,
    +tail: String,+limit: Nat,+a: Shape(old,prior),+b: Shape(len,tree),
    +old_bound: N.lt(Nat.add(U32.to_nat(old),3n),limit),+new_bound: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),positive: N.le(1n,U32.to_nat(old)),
    +joined: {Bytes.to_string(Buf(len,tree)) == Bytes.to_string(Buf(old,prior)) ++ tail : String},
    suffix: Suffix<tail>,+miss: {Search.result(Bytes.find.from(Buf(old,prior),"\r\n",s)) == None{} : Maybe<&2,Nat>}) ->
    {Bytes.find.from(Buf(len,tree),"\r\n",s) == Bytes.find.from(Buf(len,tree),"\r\n",U32.max(s,U32.sub(old,1))) : Bytes.Bytes & Maybe<&2,U32>}:
  match suffix:
    case NonemptySuffix{+extra,length}:
      resume_crlf(s,old,prior,len,tree,tail,extra,limit,a,b,old_bound,new_bound,fits,width,positive,joined,length,miss)
    case EmptySuffix{+empty}:
      +same = joined_empty(Bytes.to_string(Buf(old,prior)),Bytes.to_string(Buf(len,tree)),tail,joined,empty)
      +j = U32.sub(old,1)
      +last = L.u32_sub_nat(old,1,positive)
      at_overlap(U32.is_lt(s,j),s,j,len,tree,{==},h =>
        +above : N.lt(U32.to_nat(s),Nat.sub(U32.to_nat(old),1n)) = (%last : N.lt(U32.to_nat(s),_); h)
        empty_overlap_at(s,j,old,prior,len,tree,limit,a,b,old_bound,new_bound,fits,width,same,last,crlf_overlap(U32.to_nat(old),U32.to_nat(s),above),miss))
