import Base
import ./codec.bend as C
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as M
import ../bytes/decimal-proof.bend as D
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as S
import ../lemmas/perfect.bend as Z
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def string_read_length(k: Nat,r: Array<U32> & U32,+i: U32,+acc: String) ->
  {String.length(Bytes.to.go(k,r,i,acc)) == Nat.add(k,String.length(acc)) : Nat}:
  match k:
    case 0n:
      (a,v) = r
      {==}
    case 1n+ +p:
      (a,+c) = r
      +j = U32.sub(i,1)
      %N.add_succ(p,String.length(acc)) : {String.length(Bytes.to.go(p,Bytes.peek(a,j),j,SCon{Chr{c},acc})) == _ : Nat}
      string_read_length(p,Bytes.peek(a,j),j,SCon{Chr{c},acc})

def size(+n: U32,+t: Tree.Tree<U32>) -> {String.length(F.octets(n,t)) == U32.to_nat(n) : Nat}:
  +i = U32.sub(n,1)
  %N.add_zero(U32.to_nat(n)) : {String.length(F.octets(n,t)) == _ : Nat}
  string_read_length(U32.to_nat(n),Bytes.peek(Tree.reify(U32,t),i),i,SNil{})

def take_all(s: String,n: Nat,h: N.le(String.length(s),n)) -> {String.take(s,n) == s : String}:
  match s n:
    case SNil{} 0n: {==}
    case SNil{} 1n+p: {==}
    case SCon{c,t} 0n: Empty.absurd({String.take(s,0n) == s : String},Z.ft(h))
    case SCon{+c,+t} 1n+ +p:
      Equal.cong(String,String,v => SCon{c,v},String.take(t,p),t,take_all(t,p,N.le_of_succ_le_succ(String.length(t),p,h)))

def drop_zero(s: String) -> {String.drop(s,0n) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: {==}

def drop_length(+s: String,+n: Nat) -> {String.length(String.drop(s,n)) == Nat.sub(String.length(s),n) : Nat}:
  %Equal.sym(String,String.drop(s,n),Lane.drop_s(n,s),S.drop_bridge(s,n)) : {String.length(_) == Nat.sub(String.length(s),n) : Nat}
  M.length_drop(n,s)

def drop_room(+s: String,+n: Nat,+cap: Nat,h: N.le(String.length(s),cap)) -> N.le(String.length(String.drop(s,n)),cap):
  %Equal.sym(Nat,String.length(String.drop(s,n)),Nat.sub(String.length(s),n),drop_length(s,n)) : N.le(_,cap)
  N.le_trans(Nat.sub(String.length(s),n),String.length(s),cap,N.sub_le(String.length(s),n),h)

def length_fits(+len: U32,+cap: U32,h: {U32.is_le(len,cap) == True{} : Bool}) -> N.le(U32.to_nat(len),U32.to_nat(cap)):
  %L.u32_is_le_nat(len,cap) : {_ == True{} : Bool}
  h

def full_slice(+s: String,+pos: U32,+limit: U32,+len: U32,e: {String.length(s) == U32.to_nat(len) : Nat},h: N.le(U32.to_nat(len),U32.to_nat(limit))) ->
  {String.take(String.drop(s,U32.to_nat(pos)),U32.to_nat(limit)) == String.drop(s,U32.to_nat(pos)) : String}:
  take_all(String.drop(s,U32.to_nat(pos)),U32.to_nat(limit),
    drop_room(s,U32.to_nat(pos),U32.to_nat(limit),(%Equal.sym(Nat,String.length(s),U32.to_nat(len),e) : N.le(_,U32.to_nat(limit)); h)))

def feed_trimmed(+la: U32,+a: Tree.Tree<U32>,+pos: U32,+lb: U32,+b: Tree.Tree<U32>,+cut: U32,+lim: Nat,
  ha: F.Canon(la,a),hb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n)),
  full: N.le(U32.to_nat(la),U32.to_nat(cut))) ->
  {F.pending_text(C.Reader{Bytes.append(Bytes.snd(Bytes.slice(Bytes.Bytes{la,Tree.reify(U32,a)},pos,cut)),Bytes.Bytes{lb,Tree.reify(U32,b)}),0}) ==
    String.drop(F.octets(la,a),U32.to_nat(pos)) ++ F.octets(lb,b) : String}:
  +old = F.octets(la,a)
  +fresh = F.octets(lb,b)
  +out = Bytes.to_string(Bytes.append(Bytes.snd(Bytes.slice(Bytes.Bytes{la,Tree.reify(U32,a)},pos,cut)),Bytes.Bytes{lb,Tree.reify(U32,b)}))
  %Equal.sym(String,String.drop(out,0n),out,drop_zero(out)) : {_ == String.drop(old,U32.to_nat(pos)) ++ fresh : String}
  %full_slice(old,pos,cut,la,size(la,a),full) : {out == _ ++ fresh : String}
  F.trim_join(la,a,lb,b,pos,cut,ha,hb,lim,bound,cap)

def feed_at(zero: Bool,+la: U32,+a: Tree.Tree<U32>,+pos: U32,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ha: F.Canon(la,a),hb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n)),
  e: {U32.is_zero(pos) == zero : Bool}) ->
  {F.pending_text(C.feed.at(zero,Bytes.Bytes{la,Tree.reify(U32,a)},pos,Bytes.Bytes{lb,Tree.reify(U32,b)})) ==
    String.drop(F.octets(la,a),U32.to_nat(pos)) ++ F.octets(lb,b) : String}:
  match zero:
    case True{}:
      +old = F.octets(la,a)
      +fresh = F.octets(lb,b)
      +out = Bytes.to_string(Bytes.append(Bytes.Bytes{la,Tree.reify(U32,a)},Bytes.Bytes{lb,Tree.reify(U32,b)}))
      %Equal.sym(String,String.drop(out,0n),out,drop_zero(out)) : {_ == String.drop(old,U32.to_nat(pos)) ++ fresh : String}
      %Equal.sym(U32,pos,0,P.u32_eq_true(pos,0,e)) : {out == String.drop(old,U32.to_nat(_)) ++ fresh : String}
      %Equal.sym(String,String.drop(old,0n),old,drop_zero(old)) : {out == _ ++ fresh : String}
      F.joined(la,a,lb,b,ha,hb,lim,bound,cap)
    case False{}:
      feed_trimmed(la,a,pos,lb,b,4294967295,lim,ha,hb,bound,cap,length_fits(la,4294967295,D.u32_le_max(la)))

def feed(+la: U32,+a: Tree.Tree<U32>,+pos: U32,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ha: F.Canon(la,a),hb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  {F.pending_text(C.feed(C.Reader{Bytes.Bytes{la,Tree.reify(U32,a)},pos},Bytes.Bytes{lb,Tree.reify(U32,b)})) ==
    String.drop(F.octets(la,a),U32.to_nat(pos)) ++ F.octets(lb,b) : String}:
  feed_at(U32.is_zero(pos),la,a,pos,lb,b,lim,ha,hb,bound,cap,{==})
