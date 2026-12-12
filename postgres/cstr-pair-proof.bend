import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as Pair
import ./cursor-nul-proof.bend as Miss
import ./cursor-cstr-proof.bend as Hit
import ./cut-proof.bend as Cut
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ./window-rest-proof.bend as Rest
import ./nul-model-proof.bend as Model
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def field_limit(+p: String,+q: String) -> N.le(String.length(p),String.length((p ++ C.nul()) ++ q)):
  +n = String.length(p)
  N.le_trans(n,1n+n,String.length((p ++ C.nul()) ++ q),N.le_succ(n),Hit.consumes(p,q))

def field_text(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+n: U32,+p: String,+q: String,
  w: {U32.to_nat(n) == String.length(p) : Nat},span: K.Span<len,t,i,end,(p ++ C.nul()) ++ q>) ->
  {W.after(F.octets(len,t),i,U32.to_nat(n)) == p : String}:
  +wire = F.octets(len,t)
  +s = (p ++ C.nul()) ++ q
  +n0 = String.length(p)
  %Equal.sym(Nat,U32.to_nat(n),n0,w) : {W.after(wire,i,_) == p : String}
  +view = Pair.read_prefix(len,t,i,end,s,n0,span,field_limit(p,q))
  %Equal.sym(String,W.after(wire,i,n0),String.take(s,n0),view) : {_ == p : String}
  %Equal.sym(String,s,p ++ (C.nul() ++ q),P.append_assoc(p,C.nul(),q)) : {String.take(_,n0) == p : String}
  Rest.take_prefix(p,C.nul() ++ q)

def assemble(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+p: String,+q: String,+lim: Nat,
  stores: Pair.Layout<la,a,lb,b,lim>,views: Pair.Windows<la,a,i,ae,lb,b,j,be,(p ++ C.nul()) ++ q>,
  left: Hit.Found<la,a,i,ae,ok,p,q>,right: Hit.Found<lb,b,j,be,ok,p,q>) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  Pair.Layout{sa,sb} = stores
  Pair.Windows{va,vb} = views
  Hit.ReadNul{+ai,wa,read_a,rest_a} = left
  Hit.ReadNul{+bi,wb,read_b,rest_b} = right
  +na = U32.sub(ai,i)
  +nb = U32.sub(bi,j)
  +x = W.after(F.octets(la,a),i,U32.to_nat(na))
  +y = W.after(F.octets(lb,b),j,U32.to_nat(nb))
  +same = Cut.same_slice(la,a,i,na,lb,b,j,nb,lim,sa,sb,
    Equal.trans(String,x,p,y,field_text(la,a,i,ae,na,p,q,wa,va),Equal.sym(String,y,p,field_text(lb,b,j,be,nb,p,q,wb,vb))))
  Pair.Related{U32.add(ai,1),U32.add(bi,1),q,ok,K.bytes(Cut.count(la,i,na),Cut.tree(la,a,i,na)),read_a,
    Pair.uniform_item(Bytes.Bytes,C.cstr(K.cur(lb,b,j,be,ok)),K.cur(lb,b,U32.add(bi,1),be,ok),
      K.bytes(Cut.count(la,i,na),Cut.tree(la,a,i,na)),K.bytes(Cut.count(lb,j,nb),Cut.tree(lb,b,j,nb)),same,read_b),Pair.Windows{rest_a,rest_b}}

def found(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+p: String,+q: String,+lim: Nat,
  +stores: Pair.Layout<la,a,lb,b,lim>,+views: Pair.Windows<la,a,i,ae,lb,b,j,be,(p ++ C.nul()) ++ q>,clean: Z.NulFree(p) & Z.NulFree(p)) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  Pair.Layout{sa,sb} = stores
  Pair.Windows{va,vb} = views
  (ca,cb) = clean
  assemble(la,a,i,ae,lb,b,j,be,ok,p,q,lim,stores,views,Hit.found(la,a,i,ae,ok,p,q,lim,sa,va,ca),Hit.found(lb,b,j,be,ok,p,q,lim,sb,vb,cb))

def split(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: Pair.Layout<la,a,lb,b,lim>,views: Pair.Windows<la,a,i,ae,lb,b,j,be,s>,first: Model.First<s>) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  match first:
    case Model.NoNul{clean}: Miss.missed(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,clean)
    case Model.FoundNul{+p,+q,eq,clean}:
      found(la,a,i,ae,lb,b,j,be,ok,p,q,lim,stores,
        (%eq : Pair.Windows<la,a,i,ae,lb,b,j,be,_>; views),Miss.duplicate(p,clean))

def cstr(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: Pair.Layout<la,a,lb,b,lim>,views: Pair.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  Pair.Related<Bytes.Bytes,la,a,ae,lb,b,be,C.cstr(K.cur(la,a,i,ae,ok)),C.cstr(K.cur(lb,b,j,be,ok))>:
  split(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,Model.split(s))
