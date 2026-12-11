import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./rebase-byte-proof.bend as Byte
import ./payload-prefix-proof.bend as Payload
import ./item-prefix-proof.bend as Item
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ./rebase-search-proof.bend as Search
import ./pause-proof.bend as Pause
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Unlike feed's shift, a driver simulation also relates transient and terminal states.
def shifted(s: R.St,+cut: U32) -> R.St:
  match s:
    case R.SHead{+i,stack}: R.SHead{U32.sub(i,cut),stack}
    case R.SLine{k,+i,+scan,stack}: R.SLine{k,U32.sub(i,cut),U32.sub(scan,cut),stack}
    case R.SBlob{k,n,+i,stack}: R.SBlob{k,n,U32.sub(i,cut),stack}
    case R.SWait{state}: R.SWait{shifted(state,cut)}
    case R.SDone{v,+i,stack}: R.SDone{v,U32.sub(i,cut),stack}
    case R.SOk{v,+i}: R.SOk{v,U32.sub(i,cut)}
    case R.SMore{}: R.SMore{}
    case R.SBad{}: R.SBad{}

def done_last(last: Bool,+kind: U32,+left: U32,-xs: List<&1,R.Val>,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {shifted(R.done.last(last,kind,left,xs,i,stack),cut) == R.done.last(last,kind,left,xs,U32.sub(i,cut),stack) : R.St}:
  match last:
    case False{}: {==}
    case True{}: {==}

def done(stack: List<&1,R.Frame>,-v: R.Val,+i: U32,+cut: U32) ->
    {shifted(R.done(stack,v,i),cut) == R.done(stack,v,U32.sub(i,cut)) : R.St}:
  match stack:
    case Nil{}: {==}
    case Con{R.Frame{+kind,+left,xs},rest}:
      done_last(U32.is_eq(left,1),kind,left,Con{v,xs},i,cut,rest)

def park_blob(+old: U32,+len: U32,+b: Tree.Tree<U32>,+cut: U32,+prefix: Nat,
    +kind: U32,+n: U32,+i: U32,+f: Nat,-stack: List<&1,R.Frame>,
    offset: {U32.to_nat(i) == Nat.add(prefix,U32.to_nat(U32.sub(i,cut))) : Nat},
    length: {U32.to_nat(old) == Nat.add(prefix,U32.to_nat(len)) : Nat},
    pending: {Bytes.fits(old,i,U32.add(n,2)) == False{} : Bool}) ->
    {R.run.state(2n+f,(D.Buf(len,b),R.SBlob{kind,n,U32.sub(i,cut),stack})) ==
      (D.Buf(len,b),R.state.shift(R.SBlob{kind,n,i,stack},cut)) : Bytes.Bytes & R.St}:
  +w = U32.add(n,2)
  +j = U32.sub(i,cut)
  +test = Byte.room_shift(old,len,i,j,w,prefix,offset,length)
  +need : {Bytes.fits(len,j,w) == False{} : Bool} = (%test : {_ == False{} : Bool}; pending)
  %Equal.sym(Bool,Bytes.fits(len,j,w),False{},need) :
    {R.run.state(1n+f,R.blob.fit(_,kind,n,j,stack,D.Buf(len,b))) == (D.Buf(len,b),R.SBlob{kind,n,j,stack}) : Bytes.Bytes & R.St}
  {==}

def buffer_shift(b: Bytes.Bytes,r: Bytes.Bytes & R.St,+cut: U32) -> Bytes.Bytes & R.St:
  (old,s) = r
  (b,shifted(s,cut))

def blob_done(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +kind: U32,+n: U32,+i: U32,+j: U32,+after: U32,+next: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(after,cut) == next : U32},
    bytes: {Bytes.snd(Bytes.slice(D.Buf(old,a),i,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),j,n)) : Bytes.Bytes}) ->
    {buffer_shift(D.Buf(len,b),R.blob.done(kind,after,stack,Bytes.slice(D.Buf(old,a),i,n)),cut) ==
      R.blob.done(kind,next,stack,Bytes.slice(D.Buf(len,b),j,n)) : Bytes.Bytes & R.St}:
  -p = Bytes.snd(Bytes.slice(D.Buf(old,a),i,n))
  -q = Bytes.snd(Bytes.slice(D.Buf(len,b),j,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(old,a),i,n),(D.Buf(old,a),p),Payload.slice_pair(i,n,old,a)) :
    {buffer_shift(D.Buf(len,b),R.blob.done(kind,after,stack,_),cut) ==
      R.blob.done(kind,next,stack,Bytes.slice(D.Buf(len,b),j,n)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,b),j,n),(D.Buf(len,b),q),Payload.slice_pair(j,n,len,b)) :
    {(D.Buf(len,b),R.SDone{R.blob.mk(kind,p),U32.sub(after,cut),stack}) == R.blob.done(kind,next,stack,_) : Bytes.Bytes & R.St}
  %at : {(D.Buf(len,b),R.SDone{R.blob.mk(kind,p),U32.sub(after,cut),stack}) ==
    (D.Buf(len,b),R.SDone{R.blob.mk(kind,q),_,stack}) : Bytes.Bytes & R.St}
  Equal.cong(Bytes.Bytes,Bytes.Bytes & R.St,x => (D.Buf(len,b),R.SDone{R.blob.mk(kind,x),U32.sub(after,cut),stack}),p,q,bytes)

def verb_ok(ok: Bool,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +n: U32,+i: U32,+j: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32},
    fmt: {Bytes.snd(Bytes.slice(D.Buf(old,a),i,3)) == Bytes.snd(Bytes.slice(D.Buf(len,b),j,3)) : Bytes.Bytes},
    body: {Bytes.snd(Bytes.slice(D.Buf(old,a),U32.add(i,4),U32.sub(n,4))) ==
      Bytes.snd(Bytes.slice(D.Buf(len,b),U32.add(j,4),U32.sub(n,4))) : Bytes.Bytes}) ->
    {buffer_shift(D.Buf(len,b),R.verb.ok(ok,n,i,stack,D.Buf(old,a)),cut) ==
      R.verb.ok(ok,n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}:
      -f = Bytes.snd(Bytes.slice(D.Buf(old,a),i,3))
      -g = Bytes.snd(Bytes.slice(D.Buf(len,b),j,3))
      -p = Bytes.snd(Bytes.slice(D.Buf(old,a),U32.add(i,4),U32.sub(n,4)))
      -q = Bytes.snd(Bytes.slice(D.Buf(len,b),U32.add(j,4),U32.sub(n,4)))
      +x = U32.add(U32.add(i,n),2)
      +y = U32.add(U32.add(j,n),2)
      %Equal.sym(Bytes.Bytes & R.St,R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(old,a),i,3)),
        (D.Buf(old,a),R.SDone{R.Verbatim{f,p},x,stack}),Item.verb_parts(old,a,n,i,stack)) :
        {buffer_shift(D.Buf(len,b),_,cut) == R.verb.ok(True{},n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      %Equal.sym(Bytes.Bytes & R.St,R.verb.fmt(n,j,stack,Bytes.slice(D.Buf(len,b),j,3)),
        (D.Buf(len,b),R.SDone{R.Verbatim{g,q},y,stack}),Item.verb_parts(len,b,n,j,stack)) :
        {(D.Buf(len,b),R.SDone{R.Verbatim{f,p},U32.sub(x,cut),stack}) == _ : Bytes.Bytes & R.St}
      %at : {(D.Buf(len,b),R.SDone{R.Verbatim{f,p},U32.sub(x,cut),stack}) ==
        (D.Buf(len,b),R.SDone{R.Verbatim{g,q},_,stack}) : Bytes.Bytes & R.St}
      %fmt : {(D.Buf(len,b),R.SDone{R.Verbatim{f,p},U32.sub(x,cut),stack}) ==
        (D.Buf(len,b),R.SDone{R.Verbatim{_,q},U32.sub(x,cut),stack}) : Bytes.Bytes & R.St}
      %body : {(D.Buf(len,b),R.SDone{R.Verbatim{f,p},U32.sub(x,cut),stack}) ==
        (D.Buf(len,b),R.SDone{R.Verbatim{f,_},U32.sub(x,cut),stack}) : Bytes.Bytes & R.St}
      {==}

def verb_observations(ok: Bool,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32) -> Type:
  match ok:
    case False{}: Unit
    case True{}:
      +x = U32.add(i,3)
      +y = U32.add(j,3)
      N.lt(U32.to_nat(x),U32.to_nat(old)) & N.lt(U32.to_nat(y),U32.to_nat(len)) &
      {Packed.peek(a,x) == Packed.peek(b,y) : U32} &
      {Bytes.snd(Bytes.slice(D.Buf(old,a),i,3)) == Bytes.snd(Bytes.slice(D.Buf(len,b),j,3)) : Bytes.Bytes} &
      {Bytes.snd(Bytes.slice(D.Buf(old,a),U32.add(i,4),U32.sub(n,4))) ==
        Bytes.snd(Bytes.slice(D.Buf(len,b),U32.add(j,4),U32.sub(n,4))) : Bytes.Bytes}

def verb_ready(ok: Bool,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +n: U32,+i: U32,+j: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32},
    seen: verb_observations(ok,old,a,len,b,n,i,j)) ->
    {buffer_shift(D.Buf(len,b),R.verb.len(ok,n,i,stack,D.Buf(old,a)),cut) ==
      R.verb.len(ok,n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}:
      (ia,ib,colon,fmt,body) = seen
      +x = U32.add(i,3)
      +y = U32.add(j,3)
      +u = Packed.peek(a,x)
      +v = Packed.peek(b,y)
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),x),(D.Buf(old,a),u),Item.byte_pair(old,a,x,ia)) :
        {buffer_shift(D.Buf(len,b),R.verb.colon(n,i,stack,_),cut) == R.verb.len(True{},n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),y),(D.Buf(len,b),v),Item.byte_pair(len,b,y,ib)) :
        {buffer_shift(D.Buf(len,b),R.verb.colon(n,i,stack,(D.Buf(old,a),u)),cut) == R.verb.colon(n,j,stack,_) : Bytes.Bytes & R.St}
      %colon : {buffer_shift(D.Buf(len,b),R.verb.colon(n,i,stack,(D.Buf(old,a),u)),cut) ==
        R.verb.colon(n,j,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
      verb_ok(U32.is_eq(u,58),old,a,len,b,n,i,j,cut,stack,at,fmt,body)

def payload(kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32) -> Type:
  match kind:
    case Item.VerbatimKind{}: verb_observations(U32.is_le(4,n),old,a,len,b,n,i,j)
    case _:
      {Bytes.snd(Bytes.slice(D.Buf(old,a),i,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),j,n)) : Bytes.Bytes}

def blob_value(kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +n: U32,+i: U32,+j: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32},
    seen: payload(kind,old,a,len,b,n,i,j)) ->
    {buffer_shift(D.Buf(len,b),R.blob.val(Item.blob_tag(kind),n,i,stack,D.Buf(old,a)),cut) ==
      R.blob.val(Item.blob_tag(kind),n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match kind:
    case Item.BulkKind{}: blob_done(old,a,len,b,0,n,i,j,U32.add(U32.add(i,n),2),U32.add(U32.add(j,n),2),cut,stack,at,seen)
    case Item.ErrorKind{}: blob_done(old,a,len,b,1,n,i,j,U32.add(U32.add(i,n),2),U32.add(U32.add(j,n),2),cut,stack,at,seen)
    case Item.VerbatimKind{}: verb_ready(U32.is_le(4,n),old,a,len,b,n,i,j,cut,stack,at,seen)

def blob_delimited(ok: Bool,+kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +n: U32,+i: U32,+j: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32},
    seen: payload(kind,old,a,len,b,n,i,j)) ->
    {buffer_shift(D.Buf(len,b),R.blob.crlf(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),ok)),cut) ==
      R.blob.crlf(Item.blob_tag(kind),n,j,stack,(D.Buf(len,b),ok)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}: blob_value(kind,old,a,len,b,n,i,j,cut,stack,at,seen)

def blob_present(+kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +n: U32,+i: U32,+j: U32,+cut: U32,-stack: List<&1,R.Frame>,
    crlf: {Hub.find_match("\r\n",a,U32.add(i,n)) == Hub.find_match("\r\n",b,U32.add(j,n)) : Bool},
    at: {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32},
    seen: payload(kind,old,a,len,b,n,i,j)) ->
    {buffer_shift(D.Buf(len,b),R.blob.fit(True{},Item.blob_tag(kind),n,i,stack,D.Buf(old,a)),cut) ==
      R.blob.fit(True{},Item.blob_tag(kind),n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  +x = U32.add(i,n)
  +y = U32.add(j,n)
  +tag = Item.blob_tag(kind)
  +u = Hub.find_match("\r\n",a,x)
  +v = Hub.find_match("\r\n",b,y)
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(old,a),x),(D.Buf(old,a),u),D.crlf_bridge(old,a,x)) :
    {buffer_shift(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,_),cut) ==
      R.blob.fit(True{},tag,n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(len,b),y),(D.Buf(len,b),v),D.crlf_bridge(len,b,y)) :
    {buffer_shift(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,(D.Buf(old,a),u)),cut) ==
      R.blob.crlf(tag,n,j,stack,_) : Bytes.Bytes & R.St}
  %crlf : {buffer_shift(D.Buf(len,b),R.blob.crlf(tag,n,i,stack,(D.Buf(old,a),u)),cut) ==
    R.blob.crlf(tag,n,j,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  blob_delimited(u,kind,old,a,len,b,n,i,j,cut,stack,at,seen)

def expand_width(+x: Nat,+y: Nat,+z: Nat,+w: Nat,
    ew: {w == Nat.add(y,2n) : Nat},room: N.le(Nat.add(x,w),z)) ->
    N.le(Nat.add(Nat.add(x,y),2n),z):
  %Equal.sym(Nat,Nat.add(Nat.add(x,y),2n),Nat.add(x,Nat.add(y,2n)),N.add_assoc(x,y,2n)) : N.le(_,z)
  %ew : N.le(Nat.add(x,_),z)
  room

def room_true(+i: U32,+w: U32,+len: U32,test: {Bytes.fits(len,i,w) == True{} : Bool}) ->
    N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(len)):
  %Pause.fits(len,i,w) : {_ == True{} : Bool}
  test

def fit_room(+i: U32,+n: U32,+len: U32,+safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),
    test: {Bytes.fits(len,i,U32.add(n,2)) == True{} : Bool}) ->
    N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(len)):
  +x = U32.to_nat(i)
  +y = U32.to_nat(n)
  +z = U32.to_nat(len)
  +w = U32.to_nat(U32.add(n,2))
  +two : {U32.to_nat(2) == 2n : Nat} = {==}
  +bound : N.lt(Nat.add(y,U32.to_nat(2)),L.pow2(32n)) = (%Equal.sym(Nat,U32.to_nat(2),2n,two) : N.lt(Nat.add(y,_),L.pow2(32n)); safe)
  +word : {w == Nat.add(y,U32.to_nat(2)) : Nat} = L.u32_add_nat(n,2,bound)
  +exact : {w == Nat.add(y,2n) : Nat} = (%two : {w == Nat.add(y,_) : Nat}; word)
  expand_width(x,y,z,w,exact,room_true(i,U32.add(n,2),len,test))

def body_room(+i: U32,+n: U32,+len: U32,
    room: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len)):
  +p = Nat.add(U32.to_nat(i),U32.to_nat(n))
  N.le_trans(p,Nat.add(p,2n),U32.to_nat(len),N.le_add_right(p,2n),room)

def delimiter_room(+i: U32,+n: U32,+len: U32,
    +room: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(len))) ->
    N.le(Nat.add(2n,U32.to_nat(U32.add(i,n))),U32.to_nat(len)):
  +p = Nat.add(U32.to_nat(i),U32.to_nat(n))
  +m = U32.to_nat(len)
  +s = U32.to_nat(U32.add(i,n))
  +bounded = N.lt_of_le_of_lt(p,m,L.pow2(32n),body_room(i,n,len,room),L.u32_to_nat_lt(len))
  %Equal.sym(Nat,s,p,L.u32_add_nat(i,n,bounded)) : N.le(Nat.add(2n,_),m)
  %N.add_comm(p,2n) : N.le(_,m)
  room

def below_word(+n: Nat,+len: U32,h: N.le(n,U32.to_nat(len))) -> N.lt(n,L.pow2(32n)):
  N.lt_of_le_of_lt(n,U32.to_nat(len),L.pow2(32n),h,L.u32_to_nat_lt(len))

def blob_end(+i: U32,+j: U32,+n: U32,+cut: U32,+old: U32,+len: U32,
    start: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    +ra: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(old)),
    +rb: N.le(Nat.add(Nat.add(U32.to_nat(j),U32.to_nat(n)),2n),U32.to_nat(len))) ->
    {U32.sub(U32.add(U32.add(i,n),2),cut) == U32.add(U32.add(j,n),2) : U32}:
  +x = U32.add(i,n)
  +y = U32.add(j,n)
  +p = Nat.add(U32.to_nat(i),U32.to_nat(n))
  +q = Nat.add(U32.to_nat(j),U32.to_nat(n))
  +a = below_word(p,old,body_room(i,n,old,ra))
  +b = below_word(q,len,body_room(j,n,len,rb))
  +k = U32.to_nat(cut)
  +two : {U32.to_nat(2) == 2n : Nat} = {==}
  +xa : N.lt(Nat.add(U32.to_nat(x),U32.to_nat(2)),L.pow2(32n)) = (
    %Equal.sym(Nat,U32.to_nat(2),2n,two) : N.lt(Nat.add(U32.to_nat(x),_),L.pow2(32n))
    %Equal.sym(Nat,U32.to_nat(x),p,L.u32_add_nat(i,n,a)) : N.lt(Nat.add(_,2n),L.pow2(32n))
    below_word(Nat.add(p,2n),old,ra))
  +yb : N.lt(Nat.add(U32.to_nat(y),U32.to_nat(2)),L.pow2(32n)) = (
    %Equal.sym(Nat,U32.to_nat(2),2n,two) : N.lt(Nat.add(U32.to_nat(y),_),L.pow2(32n))
    %Equal.sym(Nat,U32.to_nat(y),q,L.u32_add_nat(j,n,b)) : N.lt(Nat.add(_,2n),L.pow2(32n))
    below_word(Nat.add(q,2n),len,rb))
  Byte.word_offset(U32.add(x,2),U32.add(y,2),cut,
    Byte.advance_offset(x,y,2,k,Byte.advance_offset(i,j,n,k,start,a,b),xa,yb))

def blob_fit(ok: Bool,+kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    +n: U32,+i: U32,-stack: List<&1,R.Frame>,
    +safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),
    +start: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(U32.sub(i,cut))) : Nat},
    +prior: String,+limit: Nat,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),+sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    ra: {Bytes.fits(old,i,U32.add(n,2)) == ok : Bool},rb: {Bytes.fits(len,U32.sub(i,cut),U32.add(n,2)) == ok : Bool},
    seen: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old)) ->
      N.le(Nat.add(U32.to_nat(U32.sub(i,cut)),U32.to_nat(n)),U32.to_nat(len)) ->
      payload(kind,old,a,len,b,n,i,U32.sub(i,cut))) ->
    {buffer_shift(D.Buf(len,b),R.blob.fit(ok,Item.blob_tag(kind),n,i,stack,D.Buf(old,a)),cut) ==
      R.blob.fit(ok,Item.blob_tag(kind),n,U32.sub(i,cut),stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}:
      +j = U32.sub(i,cut)
      +x = U32.add(i,n)
      +y = U32.add(j,n)
      +k = U32.to_nat(cut)
      +p = Nat.add(U32.to_nat(i),U32.to_nat(n))
      +q = Nat.add(U32.to_nat(j),U32.to_nat(n))
      +a_room = fit_room(i,n,old,safe,ra)
      +b_room = fit_room(j,n,len,safe,rb)
      +new_body = body_room(j,n,len,b_room)
      +shift = Byte.advance_offset(i,j,n,k,start,below_word(p,old,body_room(i,n,old,a_room)),below_word(q,len,new_body))
      +off : {U32.to_nat(x) == Nat.add(String.length(prior),U32.to_nat(y)) : Nat} = (
        %prefix : {U32.to_nat(x) == Nat.add(_,U32.to_nat(y)) : Nat}
        shift)
      +same = Search.compacted_crlf(x,y,prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content,off,
        delimiter_room(i,n,old,a_room),delimiter_room(j,n,len,b_room))
      blob_present(kind,old,a,len,b,n,i,j,cut,stack,same,blob_end(i,j,n,cut,old,len,start,a_room,b_room),
        seen(body_room(i,n,old,a_room),new_body))

def blob_room(+kind: Item.BlobKind,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    +n: U32,+i: U32,-stack: List<&1,R.Frame>,
    safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),
    +start: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(U32.sub(i,cut))) : Nat},
    +prior: String,+limit: Nat,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),+sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    seen: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old)) ->
      N.le(Nat.add(U32.to_nat(U32.sub(i,cut)),U32.to_nat(n)),U32.to_nat(len)) ->
      payload(kind,old,a,len,b,n,i,U32.sub(i,cut))) ->
    {buffer_shift(D.Buf(len,b),R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),old)),cut) ==
      R.blob.room(Item.blob_tag(kind),n,U32.sub(i,cut),stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}:
  +j = U32.sub(i,cut)
  +tag = Item.blob_tag(kind)
  +w = U32.add(n,2)
  +x = Bytes.fits(old,i,w)
  +y = Bytes.fits(len,j,w)
  +k = U32.to_nat(cut)
  +length : {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat} = (
    %Equal.sym(Nat,k,String.length(prior),prefix) : {U32.to_nat(old) == Nat.add(_,U32.to_nat(len)) : Nat}
    Byte.length_shift(prior,old,a,len,b,limit,ca,cb,sa,sb,fits,content))
  +same = Byte.room_shift(old,len,i,j,w,k,start,length)
  %same : {buffer_shift(D.Buf(len,b),R.blob.fit(x,tag,n,i,stack,D.Buf(old,a)),cut) ==
    R.blob.fit(_,tag,n,j,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
  blob_fit(x,kind,old,a,len,b,cut,n,i,stack,safe,start,prior,limit,ca,cb,sa,sb,fits,content,prefix,{==},
    Equal.sym(Bool,x,y,same),seen)
