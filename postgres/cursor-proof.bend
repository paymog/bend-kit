import Base
import ./codec.bend as C
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ./uint-proof.bend as U
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as Bits
import ../bytes/canonical-model.bend as M
import ../bytes/slice-proof.bend as S
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def bytes(+n: U32,+t: Tree.Tree<U32>) -> Bytes.Bytes: Bytes.Bytes{n,Tree.reify(U32,t)}
def cur(+n: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool) -> C.Cur: C.Cur{bytes(n,t),i,end,ok}

type Store<-len: U32,-tree: Tree.Tree<U32>,-lim: Nat> is Data:
  Store{canon: F.Canon(len,tree), bound: N.lt(Nat.add(U32.to_nat(len),3n),lim), cap: N.le(lim,L.pow2(32n))}

type Span<-len: U32,-tree: Tree.Tree<U32>,-i: U32,-end: U32,-text: String> is Data:
  Span{end_at: {U32.to_nat(end) == Nat.add(U32.to_nat(i),String.length(text)) : Nat},
    loaded: N.le(U32.to_nat(end),U32.to_nat(len)), content: {W.after(F.octets(len,tree),i,String.length(text)) == text : String}}

def shifted_le(a: Nat,+x: Nat,+y: Nat) -> {Nat.is_le(Nat.add(a,x),Nat.add(a,y)) == Nat.is_le(x,y) : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: shifted_le(p,x,y)

def span_fits(+i: U32,+end: U32,+n: U32,+length: Nat,e: {U32.to_nat(end) == Nat.add(U32.to_nat(i),length) : Nat}) ->
  {Bytes.fits(end,i,n) == Nat.is_le(U32.to_nat(n),length) : Bool}:
  %Equal.sym(Bool,Bytes.fits(end,i,n),Nat.is_le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(end)),L.u32_fits_nat(end,i,n)) : {_ == Nat.is_le(U32.to_nat(n),length) : Bool}
  %Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(i),length),e) : {Nat.is_le(Nat.add(U32.to_nat(i),U32.to_nat(n)),_) == Nat.is_le(U32.to_nat(n),length) : Bool}
  shifted_le(U32.to_nat(i),U32.to_nat(n),length)

def take_take(+s: String,+k: Nat,+n: Nat,h: N.le(k,n)) -> {String.take(String.take(s,n),k) == String.take(s,k) : String}:
  %Equal.sym(String,String.take(s,n),M.take_s(n,s),S.take_bridge(s,n)) : {String.take(_,k) == String.take(s,k) : String}
  %Equal.sym(String,String.take(M.take_s(n,s),k),M.take_s(k,M.take_s(n,s)),S.take_bridge(M.take_s(n,s),k)) : {_ == String.take(s,k) : String}
  %Equal.sym(String,String.take(s,k),M.take_s(k,s),S.take_bridge(s,k)) : {M.take_s(k,M.take_s(n,s)) == _ : String}
  S.take_take(k,n,s,h)

def prefix(+wire: String,+i: U32,+s: String,+k: Nat,view: {W.after(wire,i,String.length(s)) == s : String},fit: N.le(k,String.length(s))) ->
  {W.after(wire,i,k) == String.take(s,k) : String}:
  %view : {W.after(wire,i,k) == String.take(_,k) : String}
  Equal.sym(String,String.take(W.after(wire,i,String.length(s)),k),W.after(wire,i,k),take_take(String.drop(wire,U32.to_nat(i)),k,String.length(s),fit))

def size_fit(+i: U32,+end: U32,+len: U32,+k: Nat,+length: Nat,e: {U32.to_nat(end) == Nat.add(U32.to_nat(i),length) : Nat},
  in_buf: N.le(U32.to_nat(end),U32.to_nat(len)),fit: N.le(k,length)) -> N.le(Nat.add(U32.to_nat(i),k),U32.to_nat(len)):
  N.le_trans(Nat.add(U32.to_nat(i),k),U32.to_nat(end),U32.to_nat(len),
    (%Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(i),length),e) :
      N.le(Nat.add(U32.to_nat(i),k),_); N.add_le_add_left(k,length,U32.to_nat(i),fit)),in_buf)

def uint_prefix(+t: Tree.Tree<U32>,+i: U32,+n: U32,+s: String,width: {String.length(s) == U32.to_nat(n) : Nat},reads: Packed.Reads(s,t,i)) ->
  {U.read(t,i,n) == U.word(s,0) : U32}:
  %width : {Bits.ugo(_,t,i,True{},0,Packed.peek(t,i)) == U.word(s,0) : U32}
  U.read_prefix(s,t,i,0,reads)

def uint_between(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+n: U32,+s: String,
  h1: {Bytes.fits(end,i,n) == True{} : Bool},h2: {Bytes.fits(len,i,n) == True{} : Bool},eq: {U.read(t,i,n) == U.word(s,0) : U32}) ->
  {C.uint(cur(len,t,i,end,ok),n) == (cur(len,t,U32.add(i,n),end,ok),U.word(s,0)) : C.Cur & U32}:
  %eq : {C.uint(cur(len,t,i,end,ok),n) == (cur(len,t,U32.add(i,n),end,ok),_) : C.Cur & U32}
  U.decode(t,len,i,end,n,ok,h1,h2)

def uint(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  store: Store<len,t,lim>,span: Span<len,t,i,end,s>,+fit: N.le(U32.to_nat(n),String.length(s))) ->
  {C.uint(cur(len,t,i,end,ok),n) == (cur(len,t,U32.add(i,n),end,ok),U.word(String.take(s,U32.to_nat(n)),0)) : C.Cur & U32}:
  Store{canon,bound,cap} = store
  Span{+edge,loaded,contents} = span
  +size = U32.to_nat(n)
  +word = String.take(s,size)
  +room = size_fit(i,end,len,size,String.length(s),edge,loaded,fit)
  +view = prefix(F.octets(len,t),i,s,size,contents,fit)
  +fits = Equal.trans(Bool,Bytes.fits(end,i,n),Nat.is_le(size,String.length(s)),True{},span_fits(i,end,n,String.length(s),edge),fit)
  uint_between(len,t,i,end,ok,n,word,fits,U.fits(len,i,n,room),
    uint_prefix(t,i,n,word,(%Equal.sym(String,word,M.take_s(size,s),S.take_bridge(s,size)) : {String.length(_) == size : Nat}; M.length_take(size,s,fit)),
      (%view : Packed.Reads(_,t,i); W.window(len,t,i,size,lim,canon,bound,cap,room))))

def uint_fail(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+n: U32,
  fail: {Bytes.fits(end,i,n) == False{} : Bool}) -> {C.uint(cur(len,t,i,end,ok),n) == (cur(len,t,i,end,False{}),0) : C.Cur & U32}:
  %Equal.sym(Bool,Bytes.fits(end,i,n),False{},fail) : {C.uint.at(_,bytes(len,t),i,n,end,ok) == (cur(len,t,i,end,False{}),0) : C.Cur & U32}
  {==}
