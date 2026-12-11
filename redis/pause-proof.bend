import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fits(+len: U32,+i: U32,+n: U32) ->
    {Bytes.fits(len,i,n) == Nat.is_le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len)) : Bool}:
  L.u32_fits_nat(len,i,n)

def head_pause(+fuel: Nat,+len: U32,+t: Tree.Tree<U32>,+i: U32,-stack: List<&1,R.Frame>,
    outside: N.le(U32.to_nat(len),U32.to_nat(i))) ->
    {R.run.state(2n+fuel,(D.Buf(len,t),R.SHead{i,stack})) == (D.Buf(len,t),R.SHead{i,stack}) : Bytes.Bytes & R.St}:
  +bound = U32.is_lt(i,len)
  +no = Equal.trans(Bool,bound,Nat.is_lt(U32.to_nat(i),U32.to_nat(len)),False{},L.u32_is_lt_nat(i,len),
    N.not_lt_of_le(U32.to_nat(len),U32.to_nat(i),outside))
  %Equal.sym(Bool,bound,False{},no) :
    {R.run.state(1n+fuel,R.head(i,stack,R.byte.of(Bytes.get.if(_,len,Tree.reify(U32,t),i)))) == (D.Buf(len,t),R.SHead{i,stack}) : Bytes.Bytes & R.St}
  {==}

def blob_pause(+fuel: Nat,+len: U32,+t: Tree.Tree<U32>,+kind: U32,+n: U32,+i: U32,-stack: List<&1,R.Frame>,
    outside: N.lt(U32.to_nat(len),Nat.add(U32.to_nat(i),U32.to_nat(U32.add(n,2))))) ->
    {R.run.state(2n+fuel,(D.Buf(len,t),R.SBlob{kind,n,i,stack})) == (D.Buf(len,t),R.SBlob{kind,n,i,stack}) : Bytes.Bytes & R.St}:
  +width = U32.add(n,2)
  +p = U32.to_nat(len)
  +q = Nat.add(U32.to_nat(i),U32.to_nat(width))
  +want = Bytes.fits(len,i,width)
  +no = Equal.trans(Bool,want,Nat.is_le(q,p),False{},fits(len,i,width),N.not_le_of_lt(p,q,outside))
  %Equal.sym(Bool,want,False{},no) :
    {R.run.state(1n+fuel,R.blob.fit(_,kind,n,i,stack,D.Buf(len,t))) == (D.Buf(len,t),R.SBlob{kind,n,i,stack}) : Bytes.Bytes & R.St}
  {==}

def drop_head_offset(+p: U32,-stack: List<&1,R.Frame>) ->
    {R.state.shift(R.SHead{p,stack},p) == R.SHead{0,stack} : R.St}:
  +x = U32.to_nat(p)
  +sub = L.u32_sub_nat(p,p,N.le_refl(x))
  +z = Equal.trans(Nat,U32.to_nat(U32.sub(p,p)),Nat.sub(x,x),0n,sub,N.sub_self(x))
  %L.u32_to_nat_inj(U32.sub(p,p),0,z) : {R.SHead{U32.sub(p,p),stack} == R.SHead{_,stack} : R.St}
  {==}

def reader_of(r: R.Reader & R.Next) -> R.Reader:
  (reader,outcome) = r
  reader

def compact_after_reply(+old_pos: U32,+end: U32,-b: Bytes.Bytes,-v: R.Val,-chunk: Bytes.Bytes,
    nonempty: {U32.is_zero(end) == False{} : Bool}) ->
    {R.feed(reader_of(R.next.of(old_pos,(b,R.SOk{v,end}))),chunk) ==
      R.Reader{Bytes.append(Bytes.snd(Bytes.slice(b,end,4294967295)),chunk),0,R.SHead{0,Nil{}}} : R.Reader}:
  %Equal.sym(Bool,U32.is_zero(end),False{},nonempty) :
    {R.feed.at(_,b,end,R.SHead{end,Nil{}},chunk) ==
      R.Reader{Bytes.append(Bytes.snd(Bytes.slice(b,end,4294967295)),chunk),0,R.SHead{0,Nil{}}} : R.Reader}
  %Equal.sym(R.St,R.state.shift(R.SHead{end,Nil{}},end),R.SHead{0,Nil{}},drop_head_offset(end,Nil{})) :
    {R.Reader{Bytes.append(Bytes.snd(Bytes.slice(b,end,4294967295)),chunk),0,_} ==
      R.Reader{Bytes.append(Bytes.snd(Bytes.slice(b,end,4294967295)),chunk),0,R.SHead{0,Nil{}}} : R.Reader}
  {==}
