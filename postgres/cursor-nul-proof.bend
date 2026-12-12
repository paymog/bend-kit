import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as Pair
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ./nul-proof.bend as Z
import ./nul-window-proof.bend as Miss
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def advance_fit(+n: Nat,+i: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),h: N.lt(Nat.add(U32.to_nat(i),n),lim)) ->
  {U32.to_nat(P.advance(n,i)) == Nat.add(U32.to_nat(i),n) : Nat}:
  +commute = N.add_comm(U32.to_nat(i),n)
  %Equal.sym(Nat,Nat.add(U32.to_nat(i),n),Nat.add(n,U32.to_nat(i)),commute) : {U32.to_nat(P.advance(n,i)) == _ : Nat}
  P.advance_nat(n,i,lim,cap,(%commute : N.lt(_,lim); h))

def loaded_fit(+len: U32,+lim: Nat,+n: Nat,loaded: N.le(n,U32.to_nat(len)),bound: N.lt(Nat.add(U32.to_nat(len),3n),lim)) -> N.lt(n,lim):
  +p = U32.to_nat(len)
  N.lt_of_le_of_lt(n,Nat.add(p,3n),lim,N.le_trans(n,p,Nat.add(p,3n),loaded,N.le_add_right(p,3n)),bound)

def end_word(+len: U32,+i: U32,+end: U32,+s: String,+lim: Nat,
  +e: {U32.to_nat(end) == Nat.add(U32.to_nat(i),String.length(s)) : Nat},loaded: N.le(U32.to_nat(end),U32.to_nat(len)),
  bound: N.lt(Nat.add(U32.to_nat(len),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  {P.advance(String.length(s),i) == end : U32}:
  +n = String.length(s)
  +p = Nat.add(U32.to_nat(i),n)
  L.u32_to_nat_inj(P.advance(n,i),end,Equal.trans(Nat,U32.to_nat(P.advance(n,i)),p,U32.to_nat(end),
    advance_fit(n,i,lim,cap,loaded_fit(len,lim,p,(%e : N.le(_,U32.to_nat(len)); loaded),bound)),Equal.sym(Nat,U32.to_nat(end),p,e)))

def reads(+len: U32,+t: Tree.Tree<U32>,+i: U32,+s: String,+lim: Nat,
  canon: F.Canon(len,t),bound: N.lt(Nat.add(U32.to_nat(len),3n),lim),cap: N.le(lim,L.pow2(32n)),
  view: {W.after(F.octets(len,t),i,String.length(s)) == s : String},fit: N.le(Nat.add(U32.to_nat(i),String.length(s)),U32.to_nat(len))) -> P.Reads(s,t,i):
  %view : P.Reads(_,t,i)
  W.window(len,t,i,String.length(s),lim,canon,bound,cap,fit)

def miss(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+s: String,+lim: Nat,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,s>,clean: Z.NulFree(s)) ->
  {C.cstr(K.cur(len,t,i,end,ok)) == (K.cur(len,t,i,end,False{}),Bytes.new(0)) : C.Cur & Bytes.Bytes}:
  K.Store{canon,+bound,+cap} = store
  K.Span{+edge,+loaded,text} = span
  +in_buf = K.size_fit(i,end,len,String.length(s),String.length(s),edge,loaded,N.le_refl(String.length(s)))
  Miss.replay(len,t,i,end,ok,Miss.miss(s,len,t,i,end,end_word(len,i,end,s,lim,edge,loaded,bound,cap),clean,
    reads(len,t,i,s,lim,canon,bound,cap,text,in_buf)))

def dup_head(+c: U32,+t: String,+head: {U32.is_eq(c,0) == False{} : Bool},r: Z.NulFree(t) & Z.NulFree(t)) ->
  Z.NulFree(SCon{Chr{c},t}) & Z.NulFree(SCon{Chr{c},t}):
  (a,b) = r
  ((head,a),(head,b))

def duplicate(s: String,clean: Z.NulFree(s)) -> Z.NulFree(s) & Z.NulFree(s):
  match s:
    case SNil{}: (Unit{},Unit{})
    case SCon{Chr{+c},+t}:
      (+head,rest) = clean
      dup_head(c,t,head,duplicate(t,rest))

def missed_both(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: Pair.Layout<la,a,lb,b,lim>,+views: Pair.Windows<la,a,i,ae,lb,b,j,be,s>,clean: Z.NulFree(s) & Z.NulFree(s)) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  Pair.Layout{sa,sb} = stores
  Pair.Windows{+va,+vb} = views
  (ca,cb) = clean
  Pair.Related{i,j,s,False{},Bytes.new(0),miss(la,a,i,ae,ok,s,lim,sa,va,ca),miss(lb,b,j,be,ok,s,lim,sb,vb,cb),views}

def missed(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: Pair.Layout<la,a,lb,b,lim>,views: Pair.Windows<la,a,i,ae,lb,b,j,be,s>,clean: Z.NulFree(s)) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  missed_both(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,duplicate(s,clean))
