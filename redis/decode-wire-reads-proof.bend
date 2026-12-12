import Base
import ./trace-buffer-proof.bend as B
import ./blob-prefix-proof.bend as Blob
import ./delimiter-proof.bend as D
import ./decode-wire-line-proof.bend as Line
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ahead(+prefix: String,+c: U32,+tail: String,+i: Nat,+n: Nat,pos: {String.length(prefix) == i : Nat},
    size: {String.length(prefix ++ SCon{Chr{c},tail}) == n : Nat}) -> N.lt(i,n):
  %pos : N.lt(_,n)
  %size : N.lt(String.length(prefix),_)
  %Equal.sym(Nat,String.length(prefix ++ SCon{Chr{c},tail}),Nat.add(String.length(prefix),1n+String.length(tail)),
    P.length_append(prefix,SCon{Chr{c},tail})) : N.lt(String.length(prefix),_)
  %N.add_zero(String.length(prefix)) : N.lt(_,Nat.add(String.length(prefix),1n+String.length(tail)))
  N.add_lt_add_left(0n,1n+String.length(tail),String.length(prefix),{==})

def after(+prefix: String,+c: U32,+i: U32,+len: U32,at: {String.length(prefix) == U32.to_nat(i) : Nat},
    inside: N.lt(U32.to_nat(i),U32.to_nat(len))) -> {String.length(prefix ++ SCon{Chr{c},SNil{}}) == U32.to_nat(U32.add(i,1)) : Nat}:
  +p = String.length(prefix)
  +j = U32.to_nat(i)
  %Equal.sym(Nat,String.length(prefix ++ SCon{Chr{c},SNil{}}),Nat.add(p,1n),P.length_append(prefix,SCon{Chr{c},SNil{}})) : {_ == U32.to_nat(U32.add(i,1)) : Nat}
  %Equal.sym(Nat,p,j,at) : {Nat.add(_,1n) == U32.to_nat(U32.add(i,1)) : Nat}
  +room : N.le(Nat.add(j,1n),U32.to_nat(len)) = (%Equal.sym(Nat,Nat.add(j,1n),1n+j,N.add_comm(j,1n)) : N.le(_,U32.to_nat(len)); N.succ_le_of_lt(j,U32.to_nat(len),inside))
  Equal.sym(Nat,U32.to_nat(U32.add(i,1)),Nat.add(j,1n),Blob.add_bounded(i,1,len,room))

def cut(+field: String,+rest: String,+prefix: String,+wire: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+limit: Nat,
    +bounds: Line.Capacity<limit>,+valid: B.Valid<len,t,limit>,+text: {B.Text(len,t) == wire : String},
    +size: {String.length(wire) == U32.to_nat(len) : Nat},+split: {prefix ++ (field ++ rest) == wire : String},
    +at: {String.length(prefix) == U32.to_nat(i) : Nat}) -> P.Reads(field,t,i):
  match field:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+tail}:
      +end = tail ++ rest
      +p = prefix ++ SCon{Chr{c},SNil{}}
      +sz : {String.length(prefix ++ SCon{Chr{c},end}) == U32.to_nat(len) : Nat} =
        Equal.trans(Nat,String.length(prefix ++ SCon{Chr{c},end}),String.length(wire),U32.to_nat(len),
          Equal.cong(String,Nat,String.length,prefix ++ SCon{Chr{c},end},wire,split),size)
      +inside = ahead(prefix,c,end,U32.to_nat(i),U32.to_nat(len),at,sz)
      +joined = P.append_assoc(prefix,SCon{Chr{c},SNil{}},end)
      same : {Model.byte_at(B.Text(len,t),U32.to_nat(i)) == c : U32} = (
        %Equal.sym(String,B.Text(len,t),wire,text) : {Model.byte_at(_,U32.to_nat(i)) == c : U32}
        %split : {Model.byte_at(_,U32.to_nat(i)) == c : U32}
        %at : {Model.byte_at(prefix ++ SCon{Chr{c},end},_) == c : U32}
        Line.tag_at(prefix,c,end))
      (Line.peek_tag(len,t,i,c,limit,valid,bounds,inside,same),
        cut(tail,rest,p,wire,len,t,U32.add(i,1),limit,bounds,valid,text,size,
          Equal.trans(String,p ++ end,prefix ++ SCon{Chr{c},end},wire,joined,split),after(prefix,c,i,len,at,inside)))

def reads(+field: String,+rest: String,+prefix: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+limit: Nat,
    +bounds: Line.Capacity<limit>,+valid: B.Valid<len,t,limit>,split: {prefix ++ (field ++ rest) == B.Text(len,t) : String},
    at: {String.length(prefix) == U32.to_nat(i) : Nat}) -> P.Reads(field,t,i):
  B.Valid{+canon,+room} = valid
  cut(field,rest,prefix,B.Text(len,t),len,t,i,limit,bounds,B.Valid{canon,room},{==},
    D.linked_length(len,t,limit,Blob.shape(len,t,canon),room,Line.capacity(limit,bounds)),split,at)
