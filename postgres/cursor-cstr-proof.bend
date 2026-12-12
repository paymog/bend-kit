import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as Pair
import ./cursor-nul-proof.bend as NulCursor
import ./cut-proof.bend as Cut
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ./window-rest-proof.bend as Rest
import ./nul-proof.bend as Z
import ./nul-model-proof.bend as Model
import ./nul-hit-proof.bend as Hit
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def field_width(+p: String) -> {String.length(p ++ C.nul()) == 1n+String.length(p) : Nat}:
  %Equal.sym(Nat,String.length(p ++ C.nul()),Nat.add(String.length(p),1n),P.length_append(p,C.nul())) : {_ == 1n+String.length(p) : Nat}
  %Equal.sym(Nat,Nat.add(String.length(p),1n),1n+Nat.add(String.length(p),0n),N.add_succ(String.length(p),0n)) : {_ == 1n+String.length(p) : Nat}
  Equal.cong(Nat,Nat,x => 1n+x,Nat.add(String.length(p),0n),String.length(p),N.add_zero(String.length(p)))

def consumes(+p: String,+q: String) -> N.le(1n+String.length(p),String.length((p ++ C.nul()) ++ q)):
  +n = String.length(p ++ C.nul())
  %Equal.sym(Nat,1n+String.length(p),n,Equal.sym(Nat,n,1n+String.length(p),field_width(p))) : N.le(_,String.length((p ++ C.nul()) ++ q))
  %Equal.sym(Nat,String.length((p ++ C.nul()) ++ q),Nat.add(n,String.length(q)),P.length_append(p ++ C.nul(),q)) : N.le(n,_)
  N.le_add_right(n,String.length(q))

def next_nat(+i: U32,+j: U32,+end: U32,+p: String,
  at: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},room: N.lt(U32.to_nat(j),U32.to_nat(end))) ->
  {U32.to_nat(U32.add(j,1)) == Nat.add(U32.to_nat(i),String.length(p ++ C.nul())) : Nat}:
  +a = U32.to_nat(i)
  +n = String.length(p)
  %Equal.sym(Nat,String.length(p ++ C.nul()),1n+n,field_width(p)) : {U32.to_nat(U32.add(j,1)) == Nat.add(a,_) : Nat}
  %Equal.sym(Nat,Nat.add(a,1n+n),1n+Nat.add(a,n),N.add_succ(a,n)) : {U32.to_nat(U32.add(j,1)) == _ : Nat}
  %at : {U32.to_nat(U32.add(j,1)) == 1n+_ : Nat}
  %Equal.sym(U32,U32.add(j,1),U32.inc(j),L.u32_add_one(j)) : {U32.to_nat(_) == 1n+U32.to_nat(j) : Nat}
  L.u32_inc_nat(j,N.lt_of_le_of_lt(1n+U32.to_nat(j),U32.to_nat(end),L.pow2(32n),N.succ_le_of_lt(U32.to_nat(j),U32.to_nat(end),room),L.u32_to_nat_lt(end)))

type Found<-len: U32,-t: Tree.Tree<U32>,-i: U32,-end: U32,-ok: Bool,-p: String,-q: String> is Type:
  ReadNul{j: U32, width: {U32.to_nat(U32.sub(j,i)) == String.length(p) : Nat},
    read: {C.cstr(K.cur(len,t,i,end,ok)) == (K.cur(len,t,U32.add(j,1),end,ok),K.bytes(Cut.count(len,i,U32.sub(j,i)),Cut.tree(len,t,i,U32.sub(j,i)))) : C.Cur & Bytes.Bytes},
    rest: K.Span<len,t,U32.add(j,1),end,q>}

def found_at(+len: U32,+t: Tree.Tree<U32>,+i: U32,+j: U32,+end: U32,+ok: Bool,+p: String,+q: String,
  +at: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},+room: N.lt(U32.to_nat(j),U32.to_nat(end)),
  span: K.Span<len,t,i,end,(p ++ C.nul()) ++ q>,e: {Hub.find_from_tree(len,t,C.nul(),i) == Some{j} : Maybe<&2,U32>}) -> Found<len,t,i,end,ok,p,q>:
  ReadNul{j,Hit.width(i,j,String.length(p),at),Z.cstr_found(t,len,i,j,end,ok,e,Hit.word_lt(j,end,room)),
    Rest.advance(len,t,i,U32.add(j,1),end,p ++ C.nul(),q,next_nat(i,j,end,p,at,room),span)}

def search(+len: U32,+t: Tree.Tree<U32>,+i: U32,+p: String,room: Hit.SearchRoom<String.length(p),i,len>,
  clean: Z.NulFree(p),read: P.Reads(p ++ C.nul(),t,i)) ->
  {Hub.find_from_tree(len,t,C.nul(),i) == Some{P.advance(String.length(p),i)} : Maybe<&2,U32>}:
  Hit.SearchRoom{gate,fuel} = room
  Z.first_in(p,len,t,i,clean,gate,fuel,read)

def found(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+p: String,+q: String,+lim: Nat,
  store: K.Store<len,t,lim>,+span: K.Span<len,t,i,end,(p ++ C.nul()) ++ q>,clean: Z.NulFree(p)) -> Found<len,t,i,end,ok,p,q>:
  K.Store{canon,+bound,+cap} = store
  K.Span{+edge,+loaded,view} = span
  +s = (p ++ C.nul()) ++ q
  +n = String.length(p)
  +a = U32.to_nat(i)
  +e = U32.to_nat(end)
  +j = P.advance(n,i)
  +fit : N.lt(Nat.add(a,n),e) = (
    %Equal.sym(Nat,e,Nat.add(a,String.length(s)),edge) : N.lt(Nat.add(a,n),_)
    N.add_lt_add_left(n,String.length(s),a,N.lt_of_succ_le(n,String.length(s),consumes(p,q)))
  )
  +wire_fit = N.lt_of_lt_of_le(Nat.add(a,n),e,U32.to_nat(len),fit,loaded)
  +at = NulCursor.advance_fit(n,i,lim,cap,NulCursor.loaded_fit(len,lim,Nat.add(a,n),N.le_of_lt(Nat.add(a,n),U32.to_nat(len),wire_fit),bound))
  found_at(len,t,i,j,end,ok,p,q,at,(%Equal.sym(Nat,U32.to_nat(j),Nat.add(a,n),at) : N.lt(_,e); fit),span,
    search(len,t,i,p,Hit.search_room(n,i,len,wire_fit),clean,
      Model.prefix_reads(p ++ C.nul(),q,t,i,
        NulCursor.reads(len,t,i,s,lim,canon,bound,cap,view,K.size_fit(i,end,len,String.length(s),String.length(s),edge,loaded,N.le_refl(String.length(s)))))))
