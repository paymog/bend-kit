import Base
import ./codec.bend as C
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/perfect.bend as B

def visible(+end: U32,j: Maybe<&2,U32>) -> Bool:
  match j:
    case None{}: False{}
    case Some{at}: U32.is_lt(at,end)

def outside(+i: U32,+end: U32,h: N.le(U32.to_nat(end),U32.to_nat(i))) -> {U32.is_lt(i,end) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(i,end),Nat.is_lt(U32.to_nat(i),U32.to_nat(end)),L.u32_is_lt_nat(i,end)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(end),U32.to_nat(i),h)

def advance_fit(+i: U32,+p: Nat,+cap: Nat,cap_word: {cap == L.pow2(32n) : Nat},bound: N.lt(Nat.add(U32.to_nat(i),1n+p),cap)) ->
  {U32.to_nat(U32.add(i,1)) == 1n+U32.to_nat(i) : Nat}:
  %Equal.sym(U32,U32.add(i,1),U32.inc(i),L.u32_add_one(i)) : {U32.to_nat(_) == 1n+U32.to_nat(i) : Nat}
  L.u32_inc_nat(i,(%cap_word : N.lt(1n+U32.to_nat(i),_);
    N.lt_of_le_of_lt(1n+U32.to_nat(i),1n+Nat.add(U32.to_nat(i),p),cap,
      N.succ_le_succ(U32.to_nat(i),Nat.add(U32.to_nat(i),p),N.le_add_right(U32.to_nat(i),p)),
      (%N.add_succ(U32.to_nat(i),p) : N.lt(_,cap); bound))))

def remaining(+i: U32,+p: Nat,+cap: Nat,eq: {U32.to_nat(U32.add(i,1)) == 1n+U32.to_nat(i) : Nat},
  bound: N.lt(Nat.add(U32.to_nat(i),1n+p),cap)) -> N.lt(Nat.add(U32.to_nat(U32.add(i,1)),p),cap):
  %Equal.sym(Nat,U32.to_nat(U32.add(i,1)),1n+U32.to_nat(i),eq) : N.lt(Nat.add(_,p),cap)
  %N.add_succ(U32.to_nat(i),p) : N.lt(_,cap)
  bound

def next_ge(+i: U32,+end: U32,eq: {U32.to_nat(U32.add(i,1)) == 1n+U32.to_nat(i) : Nat},ge: N.le(U32.to_nat(end),U32.to_nat(i))) ->
  N.le(U32.to_nat(end),U32.to_nat(U32.add(i,1))):
  %Equal.sym(Nat,U32.to_nat(U32.add(i,1)),1n+U32.to_nat(i),eq) : N.le(U32.to_nat(end),_)
  N.le_trans(U32.to_nat(end),U32.to_nat(i),1n+U32.to_nat(i),ge,N.le_succ(U32.to_nat(i)))

def scout(f: Nat,hit: Bool,+t: Tree.Tree<U32>,+i: U32,+end: U32,+cap: Nat,+cap_word: {cap == L.pow2(32n) : Nat},
  +bound: N.lt(Nat.add(U32.to_nat(i),f),cap),ge: N.le(U32.to_nat(end),U32.to_nat(i))) ->
  {visible(end,Hub.find_index(f,hit,t,C.nul(),i,True{})) == False{} : Bool}:
  match f hit:
    case 0n True{}: outside(i,end,ge)
    case 0n False{}: {==}
    case 1n+p True{}: outside(i,end,ge)
    case 1n+ +p False{}:
      +j = U32.add(i,1)
      +step = advance_fit(i,p,cap,cap_word,bound)
      scout(p,Hub.find_match(C.nul(),t,j),t,j,end,cap,cap_word,remaining(i,p,cap,step,bound),next_ge(i,end,step,ge))

def no_nul(+t: Tree.Tree<U32>,+i: U32,+x: U32,e: {P.peek(t,i) == x : U32},nz: {U32.is_eq(x,0) == False{} : Bool}) ->
  {Hub.find_match(C.nul(),t,i) == False{} : Bool}:
  %Equal.sym(U32,P.peek(t,i),x,e) : {Bool.and(U32.is_eq(_,0),True{}) == False{} : Bool}
  %Equal.sym(Bool,U32.is_eq(x,0),False{},nz) : {Bool.and(_,True{}) == False{} : Bool}
  {==}

def absent(s: String,f: Nat,+t: Tree.Tree<U32>,+i: U32,+end: U32,+cap: Nat,+cap_word: {cap == L.pow2(32n) : Nat},
  +bound: N.lt(Nat.add(U32.to_nat(i),f),cap),finish: {P.advance(String.length(s),i) == end : U32},clean: Z.NulFree(s),reads: P.Reads(s,t,i)) ->
  {visible(end,Hub.find_index(f,Hub.find_match(C.nul(),t,i),t,C.nul(),i,True{})) == False{} : Bool}:
  match s f:
    case SNil{} f:
      scout(f,Hub.find_match(C.nul(),t,i),t,i,end,cap,cap_word,bound,(%finish : N.le(U32.to_nat(_),U32.to_nat(i)); N.le_refl(U32.to_nat(i))))
    case SCon{Chr{+x},t1} 0n:
      (nz,_) = clean
      (v,_) = reads
      %Equal.sym(Bool,Hub.find_match(C.nul(),t,i),False{},no_nul(t,i,x,v,nz)) : {visible(end,Hub.find_index(0n,_,t,C.nul(),i,True{})) == False{} : Bool}
      {==}
    case SCon{Chr{+x},+t1} 1n+ +p:
      (nz,tail) = clean
      (v,rest) = reads
      %Equal.sym(Bool,Hub.find_match(C.nul(),t,i),False{},no_nul(t,i,x,v,nz)) : {visible(end,Hub.find_index(1n+p,_,t,C.nul(),i,True{})) == False{} : Bool}
      absent(t1,p,t,U32.add(i,1),end,cap,cap_word,remaining(i,p,cap,advance_fit(i,p,cap,cap_word,bound),bound),finish,tail,rest)

def reject(-b: Bytes.Bytes,+i: U32,+end: U32,+ok: Bool,j: Maybe<&2,U32>,miss: {visible(end,j) == False{} : Bool}) ->
  {C.cstr.at(i,end,ok,(b,j)) == (C.Cur{b,i,end,False{}},Bytes.new(0)) : C.Cur & Bytes.Bytes}:
  match j:
    case None{}: {==}
    case Some{+at}:
      %Equal.sym(Bool,U32.is_lt(at,end),False{},miss) : {C.cstr.in(_,b,i,at,end,ok) == (C.Cur{b,i,end,False{}},Bytes.new(0)) : C.Cur & Bytes.Bytes}
      {==}

def replay(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,
  miss: {visible(end,Hub.find_from_tree(len,t,C.nul(),i)) == False{} : Bool}) ->
  {C.cstr(C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,ok}) ==
    (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,False{}},Bytes.new(0)) : C.Cur & Bytes.Bytes}:
  -b : Bytes.Bytes = Bytes.Bytes{len,Tree.reify(U32,t)}
  +j = Hub.find_from_tree(len,t,C.nul(),i)
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(b,C.nul(),i),(b,j),Hub.find_from_bridge(len,t,C.nul(),i)) :
    {C.cstr.at(i,end,ok,_) == (C.Cur{b,i,end,False{}},Bytes.new(0)) : C.Cur & Bytes.Bytes}
  reject(b,i,end,ok,j,miss)

def false_right(a: Bool,b: Bool,e: {Bool.or(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}: e
    case True{}: Empty.absurd({b == False{} : Bool},B.ft(Equal.sym(Bool,True{},False{},e)))

def no_wrap(+i: U32,+last: U32,h: {U32.is_lt(last,i) == False{} : Bool}) -> N.lt(Nat.add(U32.to_nat(i),U32.to_nat(U32.sub(last,i))),L.pow2(32n)):
  +a = U32.to_nat(i)
  +b = U32.to_nat(last)
  +tail = Nat.sub(b,a)
  +le : N.le(a,b) = N.le_of_not_lt(b,a,
    (%L.u32_is_lt_nat(last,i) : {_ == False{} : Bool}; h))
  %Equal.sym(Nat,U32.to_nat(U32.sub(last,i)),tail,L.u32_sub_nat(last,i,le)) : N.lt(Nat.add(a,_),L.pow2(32n))
  %Equal.sym(Nat,Nat.add(a,tail),b,B.add_sub(a,b,le)) : N.lt(_,L.pow2(32n))
  L.u32_to_nat_lt(last)

def miss_at(skip: Bool,+s: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,
  gate: {Bool.or(U32.is_lt(len,1),U32.is_lt(U32.sub(len,1),i)) == skip : Bool},
  finish: {P.advance(String.length(s),i) == end : U32},clean: Z.NulFree(s),reads: P.Reads(s,t,i)) ->
  {visible(end,Hub.find_tree_at(skip,len,t,C.nul(),i,U32.sub(U32.sub(len,1),i),True{})) == False{} : Bool}:
  match skip:
    case True{}: {==}
    case False{}:
      +last = U32.sub(len,1)
      absent(s,U32.to_nat(U32.sub(last,i)),t,i,end,L.pow2(32n),{==},no_wrap(i,last,false_right(U32.is_lt(len,1),U32.is_lt(last,i),gate)),finish,clean,reads)

def miss(+s: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,
  finish: {P.advance(String.length(s),i) == end : U32},clean: Z.NulFree(s),reads: P.Reads(s,t,i)) ->
  {visible(end,Hub.find_from_tree(len,t,C.nul(),i)) == False{} : Bool}:
  miss_at(Bool.or(U32.is_lt(len,1),U32.is_lt(U32.sub(len,1),i)),s,len,t,i,end,{==},finish,clean,reads)
