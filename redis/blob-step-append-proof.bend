import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./run-fuel-proof.bend as Fuel
import ./nonpark-proof.bend as Stop
import ./driver-rebase-proof.bend as Driver
import ./blob-prefix-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ./numeric-prefix-proof.bend as Num
import ./length-range-proof.bend as Count
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def waiting(s: R.St) -> Bool:
  match s:
    case R.SHead{i,stack}: True{}
    case R.SLine{t,i,scan,stack}: True{}
    case R.SBlob{k,n,i,stack}: True{}
    case _: False{}

def Resume(+f: Nat,-step: Bytes.Bytes & R.St,-wait: Bytes.Bytes & R.St) -> Type:
  {R.run.state(f,step) == R.run.state(1n+f,wait) : Bytes.Bytes & R.St} &
  {Fuel.halted(f,step) == Fuel.halted(1n+f,wait) : Bool}

# A native transition either survives append or left a phase that can replay it.
type Move<-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St> is Type:
  Same{exact: {D.replace_buffer(after,left) == right : Bytes.Bytes & R.St},live: Stop.step(left)}
  Parked{-state: R.St,waiting: {waiting(state) == True{} : Bool},exact: {left == (before,R.SWait{state}) : Bytes.Bytes & R.St},
    resume: @+f: Nat -> Resume(f,right,(after,state))}

def blob_case(fits: Bool,+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),
    +test: {Bytes.fits(old,i,U32.add(n,2)) == fits : Bool}) ->
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),old)),
      R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(len,b),len))>:
  match fits:
    case True{}:
      +k = Item.blob_tag(kind)
      +w = U32.add(n,2)
      h : {D.replace_buffer(D.Buf(len,b),R.blob.fit(True{},k,n,i,stack,D.Buf(old,a))) ==
          R.blob.room(k,n,i,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St} = (
        %test : {D.replace_buffer(D.Buf(len,b),R.blob.fit(_,k,n,i,stack,D.Buf(old,a))) ==
          R.blob.room(k,n,i,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}
        Blob.complete(kind,n,i,old,a,len,b,tail,limit,stack,env,Driver.fit_room(i,n,old,safe,test)))
      %Equal.sym(Bool,Bytes.fits(old,i,w),True{},test) :
        Move<D.Buf(old,a),D.Buf(len,b),R.blob.fit(_,k,n,i,stack,D.Buf(old,a)),R.blob.room(k,n,i,stack,(D.Buf(len,b),len))>
      Same{h,Stop.blob_crlf(kind,n,i,stack,R.crlf.at(D.Buf(old,a),U32.add(i,n)))}
    case False{}:
      +k = Item.blob_tag(kind)
      +w = U32.add(n,2)
      %Equal.sym(Bool,Bytes.fits(old,i,w),False{},test) :
        Move<D.Buf(old,a),D.Buf(len,b),R.blob.fit(_,k,n,i,stack,D.Buf(old,a)),R.blob.room(k,n,i,stack,(D.Buf(len,b),len))>
      Parked{R.SBlob{k,n,i,stack},{==},{==},f => ({==},{==})}

def blob(+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n))) ->
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),old)),
      R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(len,b),len))>:
  blob_case(Bytes.fits(old,i,U32.add(n,2)),kind,n,i,old,a,len,b,tail,limit,stack,env,safe,{==})

def count(nil: Bool,bad: Bool,+kind: Item.BlobKind,+num: R.Num,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,
    no_nil: {U32.is_eq(R.len.of(num),4294967295) == nil : Bool},+no_bad: {U32.is_eq(R.len.of(num),4294967294) == bad : Bool}) ->
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.nil(nil,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(old,a)),
      R.blob.nil(nil,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(len,b))>:
  match nil bad:
    case True{} _: Same{{==},Stop.null(U32.is_eq(Item.blob_tag(kind),0),i,stack)}
    case False{} True{}:
      %Equal.sym(Bool,U32.is_eq(R.len.of(num),4294967294),True{},no_bad) :
        Move<D.Buf(old,a),D.Buf(len,b),R.blob.bad(_,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(old,a)),
          R.blob.bad(_,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(len,b))>
      Same{{==},Unit{}}
    case False{} False{}:
      %Equal.sym(Bool,U32.is_eq(R.len.of(num),4294967294),False{},no_bad) :
        Move<D.Buf(old,a),D.Buf(len,b),R.blob.bad(_,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(old,a)),
          R.blob.bad(_,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(len,b))>
      blob(kind,R.len.of(num),i,old,a,len,b,tail,limit,stack,env,Count.live(num,no_nil,no_bad))

def header(+kind: Item.BlobKind,+s: U32,+e: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num}) ->
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.st(Item.blob_tag(kind),i,stack,R.num(D.Buf(old,a),s,e)),
      R.blob.st(Item.blob_tag(kind),i,stack,R.num(D.Buf(len,b),s,e))>:
  +k = Item.blob_tag(kind)
  +u = Num.take_num(R.num(D.Buf(old,a),s,e))
  +v = Num.take_num(R.num(D.Buf(len,b),s,e))
  +n = R.len.of(u)
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),u),Num.num_pair(old,a,s,e)) :
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.st(k,i,stack,_),R.blob.st(k,i,stack,R.num(D.Buf(len,b),s,e))>
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),s,e),(D.Buf(len,b),v),Num.num_pair(len,b,s,e)) :
    Move<D.Buf(old,a),D.Buf(len,b),R.blob.st(k,i,stack,(D.Buf(old,a),u)),R.blob.st(k,i,stack,_)>
  %same : Move<D.Buf(old,a),D.Buf(len,b),R.blob.st(k,i,stack,(D.Buf(old,a),u)),R.blob.st(k,i,stack,(D.Buf(len,b),_))>
  count(U32.is_eq(n,4294967295),U32.is_eq(n,4294967294),kind,u,i,old,a,len,b,tail,limit,stack,env,{==},{==})
