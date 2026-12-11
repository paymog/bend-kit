import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./rebase-byte-proof.bend as Byte
import ./payload-prefix-proof.bend as Payload
import ./item-prefix-proof.bend as Item
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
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
