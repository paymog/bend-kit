import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-counted-proof.bend as Count
import ./decode-item-image-proof.bend as Item
import ./decode-raw-word-proof.bend as Word
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def encoded(~A: Type,~enc: A -> B.Bytes,xs: List<&1,A>) -> List<&1,B.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Con{enc(x),encoded(~A,~enc,t)}

def parse(~A: Type,~item: C.Cur -> C.Cur & A,n: Nat,c: C.Cur,acc: List<&1,A>) -> C.Cur & List<&1,A>:
  match n:
    case 0n: (c,List.reverse(&1,A,acc))
    case 1n+p: C.many(~A,~item,p,item(c),acc)

def after(~A: Type,~item: C.Cur -> C.Cur & A,n: Nat,-c: C.Cur,-x: A,-acc: List<&1,A>) ->
  {C.many(~A,~item,n,(c,x),acc) == parse(~A,~item,n,c,Con{x,acc}) : C.Cur & List<&1,A>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def bad(~A: Type,~item: C.Cur -> C.Cur & A,~step: Item.BadStep(A,item),+n: Nat,-r: C.Cur & A,acc: List<&1,A>,failure: Fault.Fault<A,r>) ->
  Fault.Fault<List<&1,A>,C.many(~A,~item,n,r,acc)>:
  match n:
    case 0n:
      Fault.bind(A,List<&1,A>,r,z => C.many(~A,~item,0n,z,acc),failure,buf => j => e => x => Fault.here(List<&1,A>,buf,j,e,List.reverse(&1,A,Con{x,acc})))
    case 1n+p:
      Fault.bind(A,List<&1,A>,r,z => C.many(~A,~item,1n+p,z,acc),failure,buf => j => e => x =>
        bad(~A,~item,~step,p,item(Fault.stopped(buf,j,e)),Con{x,acc},step(buf,j,e)))

type Scan<-A: Type,-enc: A -> B.Bytes,-l: U32,-t: T.Tree<U32>,-e: U32,-n: Nat,-s: String,-lim: Nat,-acc: List<&1,A>,-out: C.Cur & List<&1,A>> is Type:
  Failed{fault: Fault.Fault<List<&1,A>,out>}
  ReadItems{xs: List<&1,A>,p: String,tail: String,wire: {s == p ++ tail : String},
    read: D.Read<List<&1,A>,l,t,e,True{},out,List.reverse.go(&1,A,acc,xs),tail>,pieces: I.Pieces<encoded(~A,~enc,xs),p,lim>,
    count: U32,counted: {C.n16.count(encoded(~A,~enc,xs)) == (encoded(~A,~enc,xs),count) : List<&1,B.Bytes> & U32},size: {U32.to_nat(count) == n : Nat}}

def inc_count(+x: U32,+n: Nat,+eq: {U32.to_nat(x) == n : Nat},room: N.lt(1n+n,L.pow2(32n))) ->
  {U32.to_nat(U32.add(x,1)) == 1n+n : Nat}:
  %Equal.sym(U32,U32.add(x,1),U32.inc(x),L.u32_add_one(x)) : {U32.to_nat(_) == 1n+n : Nat}
  %eq : {U32.to_nat(U32.inc(x)) == 1n+_ : Nat}
  L.u32_inc_nat(x,(%Equal.sym(Nat,U32.to_nat(x),n,eq) : N.lt(1n+_,L.pow2(32n)); room))

def cons(-A: Type,-enc: A -> B.Bytes,+l: U32,+t: T.Tree<U32>,+e: U32,+n: Nat,+s: String,+head: String,+rest: String,+lim: Nat,-acc: List<&1,A>,x: A,
  -out: C.Cur & List<&1,A>,eq: {s == head ++ rest : String},room: N.lt(1n+n,L.pow2(32n)),image: I.Encoded<enc(x),head,lim>,
  tail: Scan<A,enc,l,t,e,n,rest,lim,Con{x,acc},out>) -> Scan<A,enc,l,t,e,1n+n,s,lim,acc,out>:
  match tail:
    case Failed{fault}: Failed{fault}
    case ReadItems{xs,+p,+q,wire,read,parts,+k,counted,size}:
      -bs = encoded(~A,~enc,xs)
      ReadItems{Con{x,xs},head ++ p,q,Body.join(s,head,rest,p,q,eq,wire),read,I.cons(enc(x),bs,head,p,lim,image,parts),U32.add(k,1),
        (%Equal.sym(List<&1,B.Bytes> & U32,C.n16.count(bs),(bs,k),counted) :
          {C.n16.con(enc(x),_) == (Con{enc(x),bs},U32.add(k,1)) : List<&1,B.Bytes> & U32}; {==}),inc_count(k,n,size,room)}

def More(~A: Type,~item: C.Cur -> C.Cur & A,-enc: A -> B.Bytes,+n: Nat,+l: U32,+t: T.Tree<U32>,+e: U32,+lim: Nat) -> Type:
  @+j: U32 -> @+tail: String -> @acc: List<&1,A> -> K.Span<l,t,j,e,tail> -> N.lt(Nat.add(String.length(tail),3n),lim) -> N.lt(n,L.pow2(32n)) ->
  Scan<A,enc,l,t,e,n,tail,lim,acc,parse(~A,~item,n,K.cur(l,t,j,e,True{}),acc)>

def head(~A: Type,~item: C.Cur -> C.Cur & A,~bad_step: Item.BadStep(A,item),-enc: A -> B.Bytes,+n: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,A>,
  +room: N.lt(1n+n,L.pow2(32n)),space: N.lt(Nat.add(String.length(s),3n),lim),more: More(~A,~item,enc,n,l,t,e,lim),
  scan: Item.Item<A,enc,l,t,e,s,lim,item(K.cur(l,t,i,e,True{}))>) -> Scan<A,enc,l,t,e,1n+n,s,lim,acc,parse(~A,~item,1n+n,K.cur(l,t,i,e,True{}),acc)>:
  match scan:
    case Item.Invalid{fault}: Failed{bad(~A,~item,~bad_step,n,item(K.cur(l,t,i,e,True{})),acc,fault)}
    case Item.Parsed{x,again,same,+p,+tail,+wire,read,image}:
      D.Read{+j,step,span} = read
      -r = item(K.cur(l,t,i,e,True{}))
      -c = K.cur(l,t,j,e,True{})
      %Equal.sym(C.Cur & A,r,(c,x),step) : Scan<A,enc,l,t,e,1n+n,s,lim,acc,C.many(~A,~item,n,_,acc)>
      %Equal.sym(C.Cur & List<&1,A>,C.many(~A,~item,n,(c,x),acc),parse(~A,~item,n,c,Con{x,acc}),after(~A,~item,n,c,x,acc)) : Scan<A,enc,l,t,e,1n+n,s,lim,acc,_>
      cons(A,enc,l,t,e,n,s,p,tail,lim,acc,x,parse(~A,~item,n,c,Con{x,acc}),wire,room,image,
        (%same : Scan<A,enc,l,t,e,n,tail,lim,Con{_,acc},parse(~A,~item,n,c,Con{_,acc})>;
         more(j,tail,Con{again,acc},span,Body.suffix_room(p,tail,lim,3n,Body.split_room(s,p,tail,lim,3n,wire,space)),N.lt_trans(n,1n+n,L.pow2(32n),N.lt_succ_self(n),room))))

def run(~A: Type,~item: C.Cur -> C.Cur & A,~enc: A -> B.Bytes,~scanner: Item.Scanner(A,enc,item),~bad_step: Item.BadStep(A,item),
  +n: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,A>,+store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  +space: N.lt(Nat.add(String.length(s),3n),lim),room: N.lt(n,L.pow2(32n)),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  Scan<A,enc,l,t,e,n,s,lim,acc,parse(~A,~item,n,K.cur(l,t,i,e,True{}),acc)>:
  match n:
    case 0n: ReadItems{Nil{},SNil{},s,{==},D.returned(List<&1,A>,l,t,i,e,True{},List.reverse(&1,A,acc),s,span),I.nil(lim),0,{==},{==}}
    case 1n+p:
      head(~A,~item,~bad_step,enc,p,l,t,i,e,s,lim,acc,room,space,j => tail => next => rest => fit => bound =>
        run(~A,~item,~enc,~scanner,~bad_step,p,l,t,j,e,tail,lim,next,store,rest,fit,bound,headroom,cap),
        scanner(lim,headroom,cap,l,t,i,e,s,store,span,space))

def next_scan(~A: Type,~item: C.Cur -> C.Cur & A,+n: U32,+k: Nat,-c: C.Cur,+eq: {U32.to_nat(n) == k : Nat}) ->
  {C.n16.dec(~A,~item,(c,n)) == parse(~A,~item,k,c,Nil{}) : C.Cur & List<&1,A>}:
  match k:
    case 0n:
      %Equal.sym(U32,n,0,L.u32_to_nat_inj(n,0,eq)) : {C.n16.dec(~A,~item,(c,_)) == (c,Nil{}) : C.Cur & List<&1,A>}
      {==}
    case 1n+p:
      %Equal.sym(Bool,U32.is_eq(n,0),False{},Count.nonzero(n,p,eq)) :
        {C.n16.go(~A,~item,_,n,c) == C.many(~A,~item,p,item(c),Nil{}) : C.Cur & List<&1,A>}
      %Equal.sym(Nat,U32.to_nat(U32.sub(n,1)),p,Count.decrement(n,p,eq)) :
        {C.many(~A,~item,_,item(c),Nil{}) == C.many(~A,~item,p,item(c),Nil{}) : C.Cur & List<&1,A>}
      {==}

type Counted<-A: Type,-enc: A -> B.Bytes,-l: U32,-t: T.Tree<U32>,-e: U32,-s: String,-lim: Nat,-out: C.Cur & List<&1,A>> is Type:
  BadCount{fault: Fault.Fault<List<&1,A>,out>}
  Counted{xs: List<&1,A>,p: String,tail: String,wire: {s == p ++ tail : String},
    read: D.Read<List<&1,A>,l,t,e,True{},out,xs,tail>,image: I.Encoded<C.n16(encoded(~A,~enc,xs)),p,lim>}

def packed(-A: Type,-enc: A -> B.Bytes,+l: U32,+t: T.Tree<U32>,+e: U32,+s: String,+r: String,+lim: Nat,+n: U32,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),head: {s == Word.text(Word.TwoBytes{},n) ++ r : String},
  -out: C.Cur & List<&1,A>,scan: Scan<A,enc,l,t,e,U32.to_nat(n),r,lim,Nil{},out>) -> Counted<A,enc,l,t,e,s,lim,out>:
  match scan:
    case Failed{fault}: BadCount{fault}
    case ReadItems{xs,+p,+q,wire,read,pieces,+k,counted,size}:
      +a = Word.text(Word.TwoBytes{},n)
      +eq = Body.join(s,a,r,p,q,head,wire)
      -bs = encoded(~A,~enc,xs)
      Counted{xs,a ++ p,q,eq,read,
        (%Equal.sym(List<&1,B.Bytes> & U32,C.n16.count(bs),(bs,k),counted) : I.Encoded<C.n16.of(_),a ++ p,lim>;
         %Equal.sym(U32,k,n,L.u32_to_nat_inj(k,n,size)) : I.Encoded<B.concat(Con{C.be16(_),bs}),a ++ p,lim>;
         I.concat(Con{C.be16(n),bs},a ++ p,lim,I.cons(C.be16(n),bs,a,p,lim,Word.encoded(Word.TwoBytes{},n,lim,headroom,cap),pieces),
           Body.prefix_room(a ++ p,q,lim,3n,Body.split_room(s,a ++ p,q,lim,3n,eq,room)),cap))}

def pack(~A: Type,~item: C.Cur -> C.Cur & A,-enc: A -> B.Bytes,+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+s: String,+r: String,+lim: Nat,+n: U32,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),head: {s == Word.text(Word.TwoBytes{},n) ++ r : String},
  step: {C.uint(K.cur(l,t,i,e,True{}),2) == (K.cur(l,t,j,e,True{}),n) : C.Cur & U32},
  scan: Scan<A,enc,l,t,e,U32.to_nat(n),r,lim,Nil{},parse(~A,~item,U32.to_nat(n),K.cur(l,t,j,e,True{}),Nil{})>) ->
  Counted<A,enc,l,t,e,s,lim,C.list16(~A,~item,K.cur(l,t,i,e,True{}))>:
  %Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),2),(K.cur(l,t,j,e,True{}),n),step) :
    Counted<A,enc,l,t,e,s,lim,C.n16.dec(~A,~item,_)>
  %Equal.sym(C.Cur & List<&1,A>,C.n16.dec(~A,~item,(K.cur(l,t,j,e,True{}),n)),parse(~A,~item,U32.to_nat(n),K.cur(l,t,j,e,True{}),Nil{}),
    next_scan(~A,~item,n,U32.to_nat(n),K.cur(l,t,j,e,True{}),{==})) : Counted<A,enc,l,t,e,s,lim,_>
  packed(A,enc,l,t,e,s,r,lim,n,room,headroom,cap,head,parse(~A,~item,U32.to_nat(n),K.cur(l,t,j,e,True{}),Nil{}),scan)

def scanned(~A: Type,~item: C.Cur -> C.Cur & A,~enc: A -> B.Bytes,~scanner: Item.Scanner(A,enc,item),~bad_step: Item.BadStep(A,item),
  +l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,+room: N.lt(Nat.add(String.length(s),3n),lim),
  +headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),scan: Word.Scan<Word.TwoBytes{},l,t,i,e,True{},s>) ->
  Counted<A,enc,l,t,e,s,lim,C.list16(~A,~item,K.cur(l,t,i,e,True{}))>:
  match scan:
    case Word.NoWord{bad}:
      %Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),2),(Fault.stopped(K.bytes(l,t),i,e),0),bad) : Counted<A,enc,l,t,e,s,lim,C.n16.dec(~A,~item,_)>
      BadCount{Fault.here(List<&1,A>,K.bytes(l,t),i,e,Nil{})}
    case Word.GotWord{+n,+tail,+wire,read}:
      D.Read{+j,step,span} = read
      +a = Word.text(Word.TwoBytes{},n)
      pack(~A,~item,enc,l,t,i,j,e,s,tail,lim,n,room,headroom,cap,wire,step,
        run(~A,~item,~enc,~scanner,~bad_step,U32.to_nat(n),l,t,j,e,tail,lim,Nil{},store,span,
          Body.suffix_room(a,tail,lim,3n,Body.split_room(s,a,tail,lim,3n,wire,room)),L.u32_to_nat_lt(n),headroom,cap))

def list16(~A: Type,~item: C.Cur -> C.Cur & A,~enc: A -> B.Bytes,~scanner: Item.Scanner(A,enc,item),~bad_step: Item.BadStep(A,item),
  +l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,+store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Counted<A,enc,l,t,e,s,lim,C.list16(~A,~item,K.cur(l,t,i,e,True{}))>:
  scanned(~A,~item,~enc,~scanner,~bad_step,l,t,i,e,s,lim,store,room,headroom,cap,Word.scan(Word.TwoBytes{},l,t,i,e,True{},s,lim,store,span))