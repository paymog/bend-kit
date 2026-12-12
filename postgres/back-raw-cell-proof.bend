import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./decode-item-image-proof.bend as Item
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ./cut-proof.bend as Cut
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Cell() -> Type: Maybe<&1,B.Bytes>

def bad_value(null: Bool,+n: U32,buf: B.Bytes,+i: U32,+e: U32) -> Fault.Fault<Cell(),C.col.of(null,n,Fault.stopped(buf,i,e))>:
  match null:
    case True{}: Fault.here(Cell(),buf,i,e,None{})
    case False{}:
      Fault.bind(B.Bytes,Cell(),C.take(Fault.stopped(buf,i,e),n),C.col.some,Fault.take(buf,i,e,n),b => j => k => v => Fault.here(Cell(),b,j,k,Some{v}))

def bad_word(-buf: B.Bytes,+i: U32,+e: U32,word: Fault.Fault<U32,C.uint(Fault.stopped(buf,i,e),4)>) -> Fault.Fault<Cell(),C.col(Fault.stopped(buf,i,e))>:
  Fault.Fault{b,+j,+k,+n,step} = word
  %Equal.sym(C.Cur & U32,C.uint(Fault.stopped(buf,i,e),4),(Fault.stopped(b,j,k),n),step) : Fault.Fault<Cell(),C.col.len(_)>
  bad_value(U32.is_eq(n,4294967295),n,b,j,k)

def bad(buf: B.Bytes,+i: U32,+e: U32) -> Fault.Fault<Cell(),C.col(Fault.stopped(buf,i,e))>:
  bad_word(buf,i,e,Fault.uint(buf,i,e,4))

def copied(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+r: String,+lim: Nat,+n: U32,
  head: {s == Word.text(Word.FourBytes{},n) ++ r : String},room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  got: Item.Taken<l,t,i,e,n,r,lim>) -> Item.Item<Cell(),C.value,l,t,e,s,lim,C.col.of(False{},n,K.cur(l,t,i,e,True{}))>:
  match got:
    case Item.TooShort{bad}:
      Item.Invalid{(%Equal.sym(C.Cur & B.Bytes,C.take(K.cur(l,t,i,e,True{}),n),(Fault.stopped(K.bytes(l,t),i,e),B.new(0)),bad) :
        Fault.Fault<Cell(),C.col.some(_)>; Fault.here(Cell(),K.bytes(l,t),i,e,Some{B.new(0)}))}
    case Item.Fit{+p,+tail,wire,read,image,size}:
      D.Read{+j,step,span} = read
      +a = Word.text(Word.FourBytes{},n)
      +m = Cut.count(l,i,n)
      +u = Cut.tree(l,t,i,n)
      +width = L.u32_to_nat_inj(m,n,size)
      +eq = Body.join(s,a,r,p,tail,head,wire)
      -b = K.bytes(m,u)
      Item.Parsed{Some{K.bytes(m,u)},Some{K.bytes(m,u)},{==},a ++ p,tail,eq,
        D.Read{j,(%Equal.sym(C.Cur & B.Bytes,C.take(K.cur(l,t,i,e,True{}),n),(K.cur(l,t,j,e,True{}),b),step) :
          {C.col.some(_) == (K.cur(l,t,j,e,True{}),Some{b}) : C.Cur & Cell()}; {==}),span},
        (%Equal.sym(U32,m,n,width) : I.Encoded<B.append(C.be32(_),b),a ++ p,lim>;
         I.append(C.be32(n),b,a,p,lim,Word.encoded(Word.FourBytes{},n,lim,headroom,cap),image,
           Body.prefix_room(a ++ p,tail,lim,3n,Body.split_room(s,a ++ p,tail,lim,3n,eq,room))))}

def value(null: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+r: String,+lim: Nat,+n: U32,
  eq: {U32.is_eq(n,4294967295) == null : Bool},head: {s == Word.text(Word.FourBytes{},n) ++ r : String},room: N.lt(Nat.add(String.length(s),3n),lim),
  headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,r>) ->
  Item.Item<Cell(),C.value,l,t,e,s,lim,C.col.len((K.cur(l,t,i,e,True{}),n))>:
  match null:
    case True{}:
      +v = P.u32_eq_true(n,4294967295,eq)
      %Equal.sym(U32,n,4294967295,v) : Item.Item<Cell(),C.value,l,t,e,s,lim,C.col.len((K.cur(l,t,i,e,True{}),_))>
      Item.Parsed{None{},None{},{==},Word.text(Word.FourBytes{},4294967295),r,(%v : {s == Word.text(Word.FourBytes{},_) ++ r : String}; head),
        D.returned(Cell(),l,t,i,e,True{},None{},r,span),Word.encoded(Word.FourBytes{},4294967295,lim,headroom,cap)}
    case False{}:
      %Equal.sym(Bool,U32.is_eq(n,4294967295),False{},eq) : Item.Item<Cell(),C.value,l,t,e,s,lim,C.col.of(_,n,K.cur(l,t,i,e,True{}))>
      copied(l,t,i,e,s,r,lim,n,head,room,headroom,cap,Item.take(l,t,i,e,n,r,lim,store,span))

def scanned(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,room: N.lt(Nat.add(String.length(s),3n),lim),
  headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),scan: Word.Scan<Word.FourBytes{},l,t,i,e,True{},s>) -> Item.Item<Cell(),C.value,l,t,e,s,lim,C.col(K.cur(l,t,i,e,True{}))>:
  match scan:
    case Word.NoWord{bad}:
      Item.Invalid{(%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(Fault.stopped(K.bytes(l,t),i,e),0),bad) :
        Fault.Fault<Cell(),C.col.len(_)>; bad_value(False{},0,K.bytes(l,t),i,e))}
    case Word.GotWord{+n,+tail,wire,read}:
      D.Read{+j,step,span} = read
      %Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(K.cur(l,t,j,e,True{}),n),step) : Item.Item<Cell(),C.value,l,t,e,s,lim,C.col.len(_)>
      value(U32.is_eq(n,4294967295),l,t,j,e,s,tail,lim,n,{==},wire,room,headroom,cap,store,span)

def cell(+lim: Nat,+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Item.Match(Cell(),C.value,C.col,lim):
  l => t => i => e => s => store => span => room =>
    scanned(l,t,i,e,s,lim,store,room,headroom,cap,Word.scan(Word.FourBytes{},l,t,i,e,True{},s,lim,store,span))
