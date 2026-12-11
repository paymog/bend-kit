import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./item-prefix-proof.bend as Item
import ./numeric-prefix-proof.bend as Num
import ./payload-prefix-proof.bend as Payload
import ./pause-proof.bend as Pause
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Extension<-old: U32,-a: Tree.Tree<U32>,-len: U32,-b: Tree.Tree<U32>,-tail: String,-limit: Nat> is Data:
  Extension{ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    cb: {Local.canonical(Local.Bytes{len,Tree.reify(U32,b)}) == True{} : Bool},
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    fits: N.le(limit,L.pow2(32n)), extends: N.le(U32.to_nat(old),U32.to_nat(len)),
    joined: {Bytes.to_string(D.Buf(len,b)) == Bytes.to_string(D.Buf(old,a)) ++ tail : String}}

def shape(+len: U32,+t: Tree.Tree<U32>,canonical: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool}) -> D.Shape(len,t):
  Model.and_right(U32.is_le(len,4294967292),Local.canonical.go(Local.depth(Local.words(len)),Tree.reify(U32,t),len),canonical)

def same_slice(+i: U32,+n: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Extension<old,a,len,b,tail,limit>, room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old))) ->
    Item.same_payload(i,n,old,a,len,b):
  Extension{+ca,cb,+sa,sb,+fits,extends,joined} = env
  +x = Nat.add(U32.to_nat(i),U32.to_nat(n))
  Payload.stable(i,n,old,a,len,b,tail,limit,ca,cb,sa,sb,fits,joined,
    (%Equal.sym(Nat,String.length(Bytes.to_string(D.Buf(old,a))),U32.to_nat(old),D.linked_length(old,a,limit,shape(old,a,ca),sa,fits)) : N.le(x,_); room))

def increasing(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Extension<old,a,len,b,tail,limit>) -> N.le(U32.to_nat(old),U32.to_nat(len)):
  Extension{ca,cb,sa,sb,fits,extends,joined} = env
  extends

def same_peek(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Extension<old,a,len,b,tail,limit>, inside: N.lt(U32.to_nat(i),U32.to_nat(old))) ->
    {Packed.peek(a,i) == Packed.peek(b,i) : U32}:
  Extension{ca,cb,+sa,+sb,+fits,extends,joined} = env
  +aa = shape(old,a,ca)
  +bb = shape(len,b,cb)
  Num.peek_prefix(i,old,a,len,b,tail,limit,aa,bb,fits,sa,sb,extends,D.joined_visible(old,a,len,b,tail,limit,aa,bb,sa,sb,fits,joined),inside)

def add_bounded(+a: U32,+b: U32,+len: U32, room: N.le(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(len))) ->
    {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a,b,N.lt_of_le_of_lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(len),L.pow2(32n),room,L.u32_to_nat_lt(len)))

def verb_observations(ok: Bool,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +env: Extension<old,a,len,b,tail,limit>, +room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old)),
    test: {U32.is_le(4,n) == ok : Bool}) -> Item.verb_evidence(ok,n,i,old,a,len,b):
  match ok:
    case False{}: Unit{}
    case True{}:
      +x = U32.to_nat(i)
      +y = U32.to_nat(n)
      +m = U32.to_nat(old)
      +width : N.le(4n,y) = (%L.u32_is_le_nat(4,n) : {_ == True{} : Bool}; test)
      +part = N.le_trans(Nat.add(x,4n),Nat.add(x,y),m,N.add_le_add_left(4n,y,x,width),room)
      +fmt = N.le_trans(Nat.add(x,3n),Nat.add(x,4n),m,N.add_le_add_left(3n,4n,x,{==}),part)
      +colon = U32.add(i,3)
      +first = U32.add(i,4)
      +last = U32.sub(n,4)
      +ec = add_bounded(i,3,old,fmt)
      +ef = add_bounded(i,4,old,part)
      +er = L.u32_sub_nat(n,4,width)
      +p = U32.to_nat(colon)
      +inside : N.lt(p,m) = (
        %Equal.sym(Nat,p,Nat.add(x,3n),ec) : N.lt(_,m)
        N.lt_of_succ_le(Nat.add(x,3n),m,(%N.add_succ(x,3n) : N.le(_,m); part)))
      +body : N.le(Nat.add(U32.to_nat(first),U32.to_nat(last)),m) = (
        %Equal.sym(Nat,U32.to_nat(first),Nat.add(x,4n),ef) : N.le(Nat.add(_,U32.to_nat(last)),m)
        %Equal.sym(Nat,U32.to_nat(last),Nat.sub(y,4n),er) : N.le(Nat.add(Nat.add(x,4n),_),m)
        %Equal.sym(Nat,Nat.add(Nat.add(x,4n),Nat.sub(y,4n)),Nat.add(x,Nat.add(4n,Nat.sub(y,4n))),N.add_assoc(x,4n,Nat.sub(y,4n))) : N.le(_,m)
        %Equal.sym(Nat,Nat.add(4n,Nat.sub(y,4n)),y,N.add_sub_of_le(4n,y,width)) : N.le(Nat.add(x,_),m)
        room)
      (inside,N.lt_of_lt_of_le(p,m,U32.to_nat(len),inside,increasing(old,a,len,b,tail,limit,env)),
        same_peek(colon,old,a,len,b,tail,limit,env,inside),same_slice(i,3,old,a,len,b,tail,limit,env,fmt),
        same_slice(first,last,old,a,len,b,tail,limit,env,body))

def observations(kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Extension<old,a,len,b,tail,limit>, room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old))) ->
    Item.blob_evidence(kind,n,i,old,a,len,b):
  match kind:
    case Item.BulkKind{}: same_slice(i,n,old,a,len,b,tail,limit,env,room)
    case Item.ErrorKind{}: same_slice(i,n,old,a,len,b,tail,limit,env,room)
    case Item.VerbatimKind{}: verb_observations(U32.is_le(4,n),n,i,old,a,len,b,tail,limit,env,room,{==})

def same_crlf(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Extension<old,a,len,b,tail,limit>, room: N.le(Nat.add(2n,U32.to_nat(i)),U32.to_nat(old))) ->
    {Hub.find_match("\r\n",b,i) == Hub.find_match("\r\n",a,i) : Bool}:
  Extension{ca,cb,+sa,+sb,+fits,extends,joined} = env
  +aa = shape(old,a,ca)
  +bb = shape(len,b,cb)
  D.crlf_prefix(i,old,a,len,b,tail,limit,aa,bb,sa,sb,fits,extends,D.joined_visible(old,a,len,b,tail,limit,aa,bb,sa,sb,fits,joined),room)

def checked(ok: Bool,kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    evidence: Item.blob_evidence(kind,n,i,old,a,len,b)) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.crlf(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),ok))) ==
      R.blob.crlf(Item.blob_tag(kind),n,i,stack,(D.Buf(len,b),ok)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}: Item.blob_value(kind,n,i,old,a,len,b,stack,evidence)

def framed(+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    same: {Hub.find_match("\r\n",b,U32.add(i,n)) == Hub.find_match("\r\n",a,U32.add(i,n)) : Bool},
    evidence: Item.blob_evidence(kind,n,i,old,a,len,b)) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.fit(True{},Item.blob_tag(kind),n,i,stack,D.Buf(old,a))) ==
      R.blob.fit(True{},Item.blob_tag(kind),n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  +tag = Item.blob_tag(kind)
  +j = U32.add(i,n)
  +x = Hub.find_match("\r\n",a,j)
  +y = Hub.find_match("\r\n",b,j)
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(old,a),j),(D.Buf(old,a),x),D.crlf_bridge(old,a,j)) :
    {D.replace_buffer(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,_)) == R.blob.crlf(tag,n,i,stack,R.crlf.at(D.Buf(len,b),j)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(len,b),j),(D.Buf(len,b),y),D.crlf_bridge(len,b,j)) :
    {D.replace_buffer(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,(D.Buf(old,a),x))) == R.blob.crlf(tag,n,i,stack,_) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,y,x,same) :
    {D.replace_buffer(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,(D.Buf(old,a),x))) == R.blob.crlf(tag,n,i,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  checked(x,kind,n,i,old,a,len,b,stack,evidence)

def complete(+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>, +env: Extension<old,a,len,b,tail,limit>,
    +room: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(old))) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),old))) ==
      R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}:
  +tag = Item.blob_tag(kind)
  +x = U32.to_nat(i)
  +y = U32.to_nat(n)
  +p = U32.to_nat(old)
  +q = U32.to_nat(len)
  +xy = Nat.add(x,y)
  +j = U32.add(i,n)
  +width = U32.add(n,2)
  +cap = N.le_trans(xy,Nat.add(xy,2n),p,N.le_add_right(xy,2n),room)
  +ej = add_bounded(i,n,old,cap)
  +capw : N.le(Nat.add(x,Nat.add(y,2n)),p) = (%N.add_assoc(x,y,2n) : N.le(_,p); room)
  +width_cap = N.le_trans(Nat.add(y,2n),Nat.add(x,Nat.add(y,2n)),p,N.le_add_left(Nat.add(y,2n),x),capw)
  +ew = add_bounded(n,2,old,width_cap)
  +range : N.le(Nat.add(x,U32.to_nat(width)),p) = (%Equal.sym(Nat,U32.to_nat(width),Nat.add(y,2n),ew) : N.le(Nat.add(x,_),p); capw)
  +afit : {Bytes.fits(old,i,width) == True{} : Bool} = (%Equal.sym(Bool,Bytes.fits(old,i,width),Nat.is_le(Nat.add(x,U32.to_nat(width)),p),Pause.fits(old,i,width)) : {_ == True{} : Bool}; range)
  +bfit : {Bytes.fits(len,i,width) == True{} : Bool} = (
    %Equal.sym(Bool,Bytes.fits(len,i,width),Nat.is_le(Nat.add(x,U32.to_nat(width)),q),Pause.fits(len,i,width)) : {_ == True{} : Bool}
    N.le_trans(Nat.add(x,U32.to_nat(width)),p,q,range,increasing(old,a,len,b,tail,limit,env)))
  +crlf_room : N.le(Nat.add(2n,U32.to_nat(j)),p) = (
    %Equal.sym(Nat,U32.to_nat(j),xy,ej) : N.le(Nat.add(2n,_),p)
    %Equal.sym(Nat,Nat.add(2n,xy),Nat.add(xy,2n),N.add_comm(2n,xy)) : N.le(_,p)
    room)
  %Equal.sym(Bool,Bytes.fits(old,i,width),True{},afit) :
    {D.replace_buffer(D.Buf(len,b),R.blob.fit(_,tag,n,i,stack,D.Buf(old,a))) == R.blob.room(tag,n,i,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,Bytes.fits(len,i,width),True{},bfit) :
    {D.replace_buffer(D.Buf(len,b),R.blob.fit(True{},tag,n,i,stack,D.Buf(old,a))) == R.blob.fit(_,tag,n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
  framed(kind,n,i,old,a,len,b,stack,same_crlf(j,old,a,len,b,tail,limit,env,crlf_room),observations(kind,n,i,old,a,len,b,tail,limit,env,cap))

def required(nil: Bool,bad: Bool,+i: U32,+n: U32,+old: U32) -> Type:
  match nil bad:
    case False{} False{}: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(old))
    case _ _: Unit

def complete_count(nil: Bool,bad: Bool,+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Extension<old,a,len,b,tail,limit>,
    bad_test: {U32.is_eq(n,4294967294) == bad : Bool},
    room: required(nil,bad,i,n,old)) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.nil(nil,Item.blob_tag(kind),n,i,stack,D.Buf(old,a))) ==
      R.blob.nil(nil,Item.blob_tag(kind),n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match nil bad:
    case True{} _: {==}
    case False{} False{}:
      %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},bad_test) :
        {D.replace_buffer(D.Buf(len,b),R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(old,a))) ==
          R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      complete(kind,n,i,old,a,len,b,tail,limit,stack,env,room)
    case False{} True{}:
      %Equal.sym(Bool,U32.is_eq(n,4294967294),True{},bad_test) :
        {D.replace_buffer(D.Buf(len,b),R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(old,a))) ==
          R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      {==}

def numeric_header(+kind: Item.BlobKind,+next: U32,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Extension<old,a,len,b,tail,limit>,
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num},
    room: required(U32.is_eq(R.len.of(Num.take_num(R.num(D.Buf(old,a),s,e))),4294967295),
      U32.is_eq(R.len.of(Num.take_num(R.num(D.Buf(old,a),s,e))),4294967294),next,R.len.of(Num.take_num(R.num(D.Buf(old,a),s,e))),old)) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.st(Item.blob_tag(kind),next,stack,R.num(D.Buf(old,a),s,e))) ==
      R.blob.st(Item.blob_tag(kind),next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}:
  +tag = Item.blob_tag(kind)
  +x = Num.take_num(R.num(D.Buf(old,a),s,e))
  +y = Num.take_num(R.num(D.Buf(len,b),s,e))
  +n = R.len.of(x)
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),x),Num.num_pair(old,a,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.blob.st(tag,next,stack,_)) == R.blob.st(tag,next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),s,e),(D.Buf(len,b),y),Num.num_pair(len,b,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.blob.st(tag,next,stack,(D.Buf(old,a),x))) == R.blob.st(tag,next,stack,_) : Bytes.Bytes & R.St}
  %same : {D.replace_buffer(D.Buf(len,b),R.blob.st(tag,next,stack,(D.Buf(old,a),x))) == R.blob.st(tag,next,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  complete_count(U32.is_eq(n,4294967295),U32.is_eq(n,4294967294),kind,n,next,old,a,len,b,tail,limit,stack,env,{==},room)

def live_header(+kind: U32,+next: U32,+len: U32,+t: Tree.Tree<U32>,+s: U32,+e: U32,-stack: List<&1,R.Frame>,+n: U32,
    decoded: {R.len.of(Num.take_num(R.num(D.Buf(len,t),s,e))) == n : U32},
    not_nil: {U32.is_eq(n,4294967295) == False{} : Bool}, not_bad: {U32.is_eq(n,4294967294) == False{} : Bool}) ->
    {R.blob.st(kind,next,stack,R.num(D.Buf(len,t),s,e)) ==
      R.blob.room(kind,n,next,stack,(D.Buf(len,t),len)) : Bytes.Bytes & R.St}:
  +x = Num.take_num(R.num(D.Buf(len,t),s,e))
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,t),s,e),(D.Buf(len,t),x),Num.num_pair(len,t,s,e)) :
    {R.blob.st(kind,next,stack,_) == R.blob.room(kind,n,next,stack,(D.Buf(len,t),len)) : Bytes.Bytes & R.St}
  %Equal.sym(U32,R.len.of(x),n,decoded) : {R.blob.nil(U32.is_eq(_,4294967295),kind,_,next,stack,D.Buf(len,t)) ==
    R.blob.room(kind,n,next,stack,(D.Buf(len,t),len)) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,U32.is_eq(n,4294967295),False{},not_nil) :
    {R.blob.nil(_,kind,n,next,stack,D.Buf(len,t)) == R.blob.room(kind,n,next,stack,(D.Buf(len,t),len)) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},not_bad) :
    {R.blob.bad(_,kind,n,next,stack,D.Buf(len,t)) == R.blob.room(kind,n,next,stack,(D.Buf(len,t),len)) : Bytes.Bytes & R.St}
  {==}

def resume_header(+fuel: Nat,+kind: U32,+n: U32,+next: U32,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    -stack: List<&1,R.Frame>,+decoded: {R.len.of(Num.take_num(R.num(D.Buf(old,a),s,e))) == n : U32},
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num},
    +not_nil: {U32.is_eq(n,4294967295) == False{} : Bool}, +not_bad: {U32.is_eq(n,4294967294) == False{} : Bool},
    pending: {Bytes.fits(old,next,U32.add(n,2)) == False{} : Bool}) ->
    {R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(1n,R.blob.st(kind,next,stack,R.num(D.Buf(old,a),s,e))))) ==
      R.run.state(fuel,R.blob.st(kind,next,stack,R.num(D.Buf(len,b),s,e))) : Bytes.Bytes & R.St}:
  +x = Num.take_num(R.num(D.Buf(old,a),s,e))
  +y = Num.take_num(R.num(D.Buf(len,b),s,e))
  +width = U32.add(n,2)
  +new : {R.len.of(y) == n : U32} = (%same : {R.len.of(_) == n : U32}; decoded)
  %Equal.sym(Bytes.Bytes & R.St,R.blob.st(kind,next,stack,R.num(D.Buf(old,a),s,e)),R.blob.room(kind,n,next,stack,(D.Buf(old,a),old)),
    live_header(kind,next,old,a,s,e,stack,n,decoded,not_nil,not_bad)) :
    {R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(1n,_))) ==
      R.run.state(fuel,R.blob.st(kind,next,stack,R.num(D.Buf(len,b),s,e))) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.St,R.blob.st(kind,next,stack,R.num(D.Buf(len,b),s,e)),R.blob.room(kind,n,next,stack,(D.Buf(len,b),len)),
    live_header(kind,next,len,b,s,e,stack,n,new,not_nil,not_bad)) :
    {R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(1n,R.blob.room(kind,n,next,stack,(D.Buf(old,a),old))))) ==
      R.run.state(fuel,_) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,Bytes.fits(old,next,width),False{},pending) :
    {R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(1n,R.blob.fit(_,kind,n,next,stack,D.Buf(old,a))))) ==
      R.run.state(fuel,R.blob.room(kind,n,next,stack,(D.Buf(len,b),len))) : Bytes.Bytes & R.St}
  {==}
