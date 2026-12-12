import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as Pair
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-slice-image-proof.bend as Slice
import ./cut-proof.bend as Cut
import ./encode-image-proof.bend as I
import ./frame-prefix-proof.bend as Prefix
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Item<-A: Type,-enc: A -> B.Bytes,-l: U32,-t: T.Tree<U32>,-e: U32,-s: String,-lim: Nat,-out: C.Cur & A> is Type:
  Invalid{fault: Fault.Fault<A,out>}
  Parsed{v: A,again: A,same: {again == v : A},raw: String,tail: String,wire: {s == raw ++ tail : String},
    read: D.Read<A,l,t,e,True{},out,v,tail>,image: I.Encoded<enc(v),raw,lim>}

def Match(-A: Type,-enc: A -> B.Bytes,parse: C.Cur -> C.Cur & A,+lim: Nat) -> Type:
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+s: String -> @+store: K.Store<l,t,lim> -> K.Span<l,t,i,e,s> ->
  @+room: N.lt(Nat.add(String.length(s),3n),lim) -> Item<A,enc,l,t,e,s,lim,parse(K.cur(l,t,i,e,True{}))>

def Scanner(-A: Type,-enc: A -> B.Bytes,-parse: C.Cur -> C.Cur & A) -> Type:
  @+lim: Nat -> @+headroom: N.lt(7n,lim) -> @+cap: N.le(lim,L.pow2(32n)) -> Match(A,enc,parse,lim)

def BadStep(-A: Type,parse: C.Cur -> C.Cur & A) -> Type:
  @buf: B.Bytes -> @+i: U32 -> @+e: U32 -> Fault.Fault<A,parse(Fault.stopped(buf,i,e))>

type Taken<-l: U32,-t: T.Tree<U32>,-i: U32,-e: U32,-n: U32,-s: String,-lim: Nat> is Type:
  TooShort{bad: {C.take(K.cur(l,t,i,e,True{}),n) == (Fault.stopped(K.bytes(l,t),i,e),B.new(0)) : C.Cur & B.Bytes}}
  Fit{p: String,r: String,wire: {s == p ++ r : String},
    read: D.Read<B.Bytes,l,t,e,True{},C.take(K.cur(l,t,i,e,True{}),n),K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)),r>,
    image: I.Encoded<K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)),p,lim>,size: {U32.to_nat(Cut.count(l,i,n)) == U32.to_nat(n) : Nat}}

def take_fit(fits: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+s: String,+lim: Nat,
  +store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,s>,+fit: {Nat.is_le(U32.to_nat(n),String.length(s)) == fits : Bool}) -> Taken<l,t,i,e,n,s,lim>:
  match fits:
    case False{}: TooShort{Cut.take_fail(l,t,i,e,True{},n,Pair.at_fits(l,t,i,e,s,n,span,fit))}
    case True{}:
      +k = U32.to_nat(n)
      +p = String.take(s,k)
      +r = String.drop(s,k)
      +eq = Equal.sym(String,p ++ r,s,Prefix.split(s,k))
      +raw = D.transport(l,t,i,e,s,p ++ r,eq,span)
      +size = Prefix.cut_length(s,k,fit)
      +m = Cut.count(l,i,n)
      +u = Cut.tree(l,t,i,n)
      Fit{p,r,eq,D.Read{U32.add(i,n),Cut.take(l,t,i,e,True{},n,s,span,fit),D.advance(l,t,i,e,p,r,n,size,raw)},
        Slice.slice_image(l,t,i,e,n,p,r,lim,store,size,raw),
        Equal.trans(Nat,U32.to_nat(m),String.length(p),k,Equal.sym(Nat,String.length(p),U32.to_nat(m),I.length(m,u,p,Slice.slice_text(l,t,i,e,n,p,r,lim,store,size,raw))),size)}

def take(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>) -> Taken<l,t,i,e,n,s,lim>:
  take_fit(Nat.is_le(U32.to_nat(n),String.length(s)),l,t,i,e,n,s,lim,store,span,{==})
