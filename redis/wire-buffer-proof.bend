import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/PROOF.bend as CheckedBytes
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def append_length(+a: U32,+b: U32,+limit: Nat,
    room: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),3n),limit), fits: N.le(limit,L.pow2(32n))) ->
    {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +n = Nat.add(U32.to_nat(a),U32.to_nat(b))
  +m = Nat.add(n,3n)
  L.u32_add_nat(a,b,N.lt_of_lt_of_le(n,limit,L.pow2(32n),N.lt_of_le_of_lt(n,m,limit,N.le_add_right(n,3n),room),fits))

def append_extension.of(+old: U32,+a: Tree.Tree<U32>,+chunk: U32,+b: Tree.Tree<U32>,+limit: Nat,
    ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(old),U32.to_nat(chunk)),3n),limit), +fits: N.le(limit,L.pow2(32n)),
    results: {Local.to_string(Local.Bytes{U32.add(old,chunk),Tree.reify(U32,Packed.append(old,a,chunk,b))}) ==
      Local.to_string(Local.Bytes{old,Tree.reify(U32,a)}) ++ Local.to_string(Local.Bytes{chunk,Tree.reify(U32,b)}) : String} &
      {Local.canonical(Local.Bytes{U32.add(old,chunk),Tree.reify(U32,Packed.append(old,a,chunk,b))}) == True{} : Bool}) ->
    Blob.Extension<old,a,U32.add(old,chunk),Packed.append(old,a,chunk,b),Bytes.to_string(D.Buf(chunk,b)),limit>:
  (text,canon) = results
  +len = U32.add(old,chunk)
  +t = Packed.append(old,a,chunk,b)
  +x = U32.to_nat(old)
  +y = U32.to_nat(chunk)
  +z = Nat.add(x,y)
  +count = append_length(old,chunk,limit,room,fits)
  +prior = N.lt_of_le_of_lt(Nat.add(x,3n),Nat.add(z,3n),limit,N.add_le_add_right(x,z,3n,N.le_add_right(x,y)),room)
  +new : N.lt(Nat.add(U32.to_nat(len),3n),limit) = (%Equal.sym(Nat,U32.to_nat(len),z,count) : N.lt(Nat.add(_,3n),limit); room)
  +extends : N.le(x,U32.to_nat(len)) = (%Equal.sym(Nat,U32.to_nat(len),z,count) : N.le(x,_); N.le_add_right(x,y))
  +joined : {Bytes.to_string(D.Buf(len,t)) == Bytes.to_string(D.Buf(old,a)) ++ Bytes.to_string(D.Buf(chunk,b)) : String} = (
    %Equal.sym(String,Bytes.to_string(D.Buf(len,t)),Local.to_string(Local.Bytes{len,Tree.reify(U32,t)}),Hub.to_string.same(len,t)) :
      {_ == Bytes.to_string(D.Buf(old,a)) ++ Bytes.to_string(D.Buf(chunk,b)) : String}
    %Equal.sym(String,Bytes.to_string(D.Buf(old,a)),Local.to_string(Local.Bytes{old,Tree.reify(U32,a)}),Hub.to_string.same(old,a)) :
      {Local.to_string(Local.Bytes{len,Tree.reify(U32,t)}) == _ ++ Bytes.to_string(D.Buf(chunk,b)) : String}
    %Equal.sym(String,Bytes.to_string(D.Buf(chunk,b)),Local.to_string(Local.Bytes{chunk,Tree.reify(U32,b)}),Hub.to_string.same(chunk,b)) :
      {Local.to_string(Local.Bytes{len,Tree.reify(U32,t)}) == Local.to_string(Local.Bytes{old,Tree.reify(U32,a)}) ++ _ : String}
    text)
  Blob.Extension{ca,canon,prior,new,fits,extends,joined}

def append_extension(+old: U32,+a: Tree.Tree<U32>,+chunk: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    cb: {Local.canonical(Local.Bytes{chunk,Tree.reify(U32,b)}) == True{} : Bool},
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(old),U32.to_nat(chunk)),3n),limit), +fits: N.le(limit,L.pow2(32n))) ->
    Blob.Extension<old,a,U32.add(old,chunk),Packed.append(old,a,chunk,b),Bytes.to_string(D.Buf(chunk,b)),limit>:
  append_extension.of(old,a,chunk,b,limit,ca,room,fits,Buffer.append_tree(old,a,chunk,b,ca,cb,limit,room,fits))

def feed_zero(+old: U32,+a: Tree.Tree<U32>,+chunk: U32,+b: Tree.Tree<U32>,-st: R.St) ->
    {R.feed(R.Reader{D.Buf(old,a),0,st},D.Buf(chunk,b)) ==
      R.Reader{D.Buf(U32.add(old,chunk),Packed.append(old,a,chunk,b)),0,st} : R.Reader}:
  %Equal.sym(Bytes.Bytes,Bytes.append(D.Buf(old,a),D.Buf(chunk,b)),D.Buf(U32.add(old,chunk),Packed.append(old,a,chunk,b)),Hub.append_bridge(old,a,chunk,b)) :
    {R.Reader{_,0,st} == R.Reader{D.Buf(U32.add(old,chunk),Packed.append(old,a,chunk,b)),0,st} : R.Reader}
  {==}
