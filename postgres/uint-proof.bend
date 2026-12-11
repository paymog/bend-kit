import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def read(+t: Tree.Tree<U32>, +i: U32, +n: U32) -> U32:
  Model.ugo(U32.to_nat(n),t,i,True{},0,Packed.peek(t,i))

def bytes_read(+t: Tree.Tree<U32>, +len: U32, +i: U32, +n: U32) ->
    {Bytes.uint.if(True{},len,Tree.reify(U32,t),i,n,True{}) ==
      (Bytes.Bytes{len,Tree.reify(U32,t)},Some{read(t,i,n)}) : Bytes.Bytes & Maybe<&2,U32>}:
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),i),(Tree.reify(U32,t),Packed.peek(t,i)),Hub.peek(t,i)) :
    {Bytes.get.some(len,Bytes.uint.go(U32.to_nat(n),_,i,True{},0)) ==
      (Bytes.Bytes{len,Tree.reify(U32,t)},Some{read(t,i,n)}) : Bytes.Bytes & Maybe<&2,U32>}
  %Equal.sym(Array<U32> & U32,Bytes.uint.go(U32.to_nat(n),(Tree.reify(U32,t),Packed.peek(t,i)),i,True{},0),
      (Tree.reify(U32,t),read(t,i,n)),Hub.ugo(U32.to_nat(n),t,i,True{},0,Packed.peek(t,i))) :
    {Bytes.get.some(len,_) == (Bytes.Bytes{len,Tree.reify(U32,t)},Some{read(t,i,n)}) : Bytes.Bytes & Maybe<&2,U32>}
  {==}

def decode(+t: Tree.Tree<U32>, +len: U32, +i: U32, +end: U32, +n: U32, +ok: Bool,
    inside: {Bytes.fits(end,i,n) == True{} : Bool}, available: {Bytes.fits(len,i,n) == True{} : Bool}) ->
    {C.uint(C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,ok},n) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(i,n),end,ok},read(t,i,n)) : C.Cur & U32}:
  %Equal.sym(Bool,Bytes.fits(end,i,n),True{},inside) :
    {C.uint.at(_,Bytes.Bytes{len,Tree.reify(U32,t)},i,n,end,ok) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(i,n),end,ok},read(t,i,n)) : C.Cur & U32}
  %Equal.sym(Bool,Bytes.fits(len,i,n),True{},available) :
    {C.uint.got(i,n,end,ok,Bytes.uint.if(_,len,Tree.reify(U32,t),i,n,True{})) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(i,n),end,ok},read(t,i,n)) : C.Cur & U32}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.uint.if(True{},len,Tree.reify(U32,t),i,n,True{}),
      (Bytes.Bytes{len,Tree.reify(U32,t)},Some{read(t,i,n)}),bytes_read(t,len,i,n)) :
    {C.uint.got(i,n,end,ok,_) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(i,n),end,ok},read(t,i,n)) : C.Cur & U32}
  {==}

def header(+t: Tree.Tree<U32>, +len: U32, +i: U32,
    all: {Bytes.fits(len,i,5) == True{} : Bool},
    +tag_fits: {Bytes.fits(len,i,1) == True{} : Bool},
    +size_fits: {Bytes.fits(len,U32.add(i,1),4) == True{} : Bool}) ->
    {C.next(C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},i}) ==
      C.next.size(Bool.and(U32.is_le(4,read(t,U32.add(i,1),4)),U32.is_le(read(t,U32.add(i,1),4),1073741824)),
        read(t,i,1),i,len,read(t,U32.add(i,1),4),Bytes.Bytes{len,Tree.reify(U32,t)}) : C.Reader & C.Next}:
  -a = Tree.reify(U32,t)
  +j = U32.add(i,1)
  +tag = read(t,i,1)
  +size = read(t,j,4)
  %Equal.sym(Bool,Bytes.fits(len,i,5),True{},all) :
    {C.next.room(_,i,len,Bytes.Bytes{len,a}) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),tag,i,len,size,Bytes.Bytes{len,a}) : C.Reader & C.Next}
  %Equal.sym(C.Cur & U32,C.uint(C.Cur{Bytes.Bytes{len,a},i,len,True{}},1),
      (C.Cur{Bytes.Bytes{len,a},j,len,True{}},tag),decode(t,len,i,len,1,True{},tag_fits,tag_fits)) :
    {C.next.tag(i,len,_) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),tag,i,len,size,Bytes.Bytes{len,a}) : C.Reader & C.Next}
  %Equal.sym(C.Cur & U32,C.uint(C.Cur{Bytes.Bytes{len,a},j,len,True{}},4),
      (C.Cur{Bytes.Bytes{len,a},U32.add(j,4),len,True{}},size),decode(t,len,j,len,4,True{},size_fits,size_fits)) :
    {C.next.n(tag,i,len,_) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),tag,i,len,size,Bytes.Bytes{len,a}) : C.Reader & C.Next}
  {==}

def word(xs: String, +acc: U32) -> U32:
  match xs:
    case SNil{}: acc
    case SCon{Chr{c},t}: word(t,U32.or(U32.shln(acc,8n),c))

def read_prefix(xs: String, +t: Tree.Tree<U32>, +i: U32, +acc: U32, reads: Packed.Reads(xs,t,i)) ->
    {Model.ugo(String.length(xs),t,i,True{},acc,Packed.peek(t,i)) == word(xs,acc) : U32}:
  match xs:
    case SNil{}: {==}
    case SCon{Chr{+c},+tail}:
      (first,rest) = reads
      %Equal.sym(U32,Packed.peek(t,i),c,first) :
        {Model.ugo(String.length(tail),t,U32.add(i,1),True{},U32.or(U32.shln(acc,8n),_),Packed.peek(t,U32.add(i,1))) ==
          word(tail,U32.or(U32.shln(acc,8n),c)) : U32}
      read_prefix(tail,t,U32.add(i,1),U32.or(U32.shln(acc,8n),c),rest)

def fits(+len: U32, +i: U32, +n: U32, h: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len))) ->
    {Bytes.fits(len,i,n) == True{} : Bool}:
  %Equal.sym(Bool,Bytes.fits(len,i,n),Nat.is_le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len)),L.u32_fits_nat(len,i,n)) :
    {_ == True{} : Bool}
  h

def sized(+t: Tree.Tree<U32>, +len: U32, +i: U32, +tag: U32, +size: U32,
    all: {Bytes.fits(len,i,5) == True{} : Bool},
    tag_fit: {Bytes.fits(len,i,1) == True{} : Bool},
    size_fit: {Bytes.fits(len,U32.add(i,1),4) == True{} : Bool},
    tr: {read(t,i,1) == tag : U32}, sr: {read(t,U32.add(i,1),4) == size : U32}) ->
    {C.next(C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},i}) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),
        tag,i,len,size,Bytes.Bytes{len,Tree.reify(U32,t)}) : C.Reader & C.Next}:
  -a = Tree.reify(U32,t)
  %tr :
    {C.next(C.Reader{Bytes.Bytes{len,a},i}) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),_,i,len,size,Bytes.Bytes{len,a}) : C.Reader & C.Next}
  %sr :
    {C.next(C.Reader{Bytes.Bytes{len,a},i}) ==
      C.next.size(Bool.and(U32.is_le(4,_),U32.is_le(_,1073741824)),read(t,i,1),i,len,_,Bytes.Bytes{len,a}) : C.Reader & C.Next}
  header(t,len,i,all,tag_fit,size_fit)

def after_one(+a: Nat, +b: Nat, +lim: Nat, e: {b == Nat.add(a,1n) : Nat},
    h: N.le(Nat.add(a,5n),lim)) -> N.le(Nat.add(b,4n),lim):
  %Equal.sym(Nat,b,Nat.add(a,1n),e) : N.le(Nat.add(_,4n),lim)
  %Equal.sym(Nat,Nat.add(Nat.add(a,1n),4n),Nat.add(a,5n),N.add_assoc(a,1n,4n)) : N.le(_,lim)
  h

def tag_room(+a: Nat, +lim: Nat, h: N.le(Nat.add(a,5n),lim)) -> N.le(Nat.add(a,1n),lim):
  N.le_trans(Nat.add(a,1n),Nat.add(a,5n),lim,N.add_le_add(a,1n,a,5n,N.le_refl(a),{==}),h)

def inc_bound(+i: U32, +len: U32, h: N.le(Nat.add(U32.to_nat(i),1n),U32.to_nat(len))) ->
    N.lt(Nat.add(U32.to_nat(i),U32.to_nat(1)),L.pow2(32n)):
  N.lt_of_le_of_lt(Nat.add(U32.to_nat(i),U32.to_nat(1)),U32.to_nat(len),L.pow2(32n),h,L.u32_to_nat_lt(len))

def size_room(+len: U32, +i: U32, +h: N.le(Nat.add(U32.to_nat(i),5n),U32.to_nat(len))) ->
    {Bytes.fits(len,U32.add(i,1),4) == True{} : Bool}:
  +at = U32.to_nat(i)
  +top = U32.to_nat(len)
  +j = U32.add(i,1)
  fits(len,j,4,after_one(at,U32.to_nat(j),top,L.u32_add_nat(i,1,inc_bound(i,len,tag_room(at,top,h))),h))

def length_word(+t: Tree.Tree<U32>, +i: U32, tag: U32, +s: String, +size: U32,
    width: {String.length(s) == 4n : Nat}, wire: Packed.Reads(SCon{Chr{tag},s},t,i),
    model: {word(s,0) == size : U32}) ->
    {read(t,U32.add(i,1),4) == size : U32}:
  (tag_lane,size_lanes) = wire
  +j = U32.add(i,1)
  %model : {read(t,j,4) == _ : U32}
  %width : {Model.ugo(_,t,j,True{},0,Packed.peek(t,j)) == word(s,0) : U32}
  read_prefix(s,t,j,0,size_lanes)

def dispatch(+t: Tree.Tree<U32>, +len: U32, +i: U32, +size: U32,
    +span: N.le(Nat.add(U32.to_nat(i),5n),U32.to_nat(len)), sr: {read(t,U32.add(i,1),4) == size : U32}) ->
    {C.next(C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},i}) ==
      C.next.size(Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)),
        read(t,i,1),i,len,size,Bytes.Bytes{len,Tree.reify(U32,t)}) : C.Reader & C.Next}:
  sized(t,len,i,read(t,i,1),size,fits(len,i,5,span),
    fits(len,i,1,tag_room(U32.to_nat(i),U32.to_nat(len),span)),size_room(len,i,span),{==},sr)

def await_body(valid: Bool, +tag: U32, +i: U32, +len: U32, +size: U32, -buf: Array<U32>,
    vg: {valid == True{} : Bool}, av: {Bytes.fits(len,U32.add(i,1),size) == False{} : Bool}) ->
    {C.next.size(valid,tag,i,len,size,Bytes.Bytes{len,buf}) ==
      (C.Reader{Bytes.Bytes{len,buf},i},C.Want{}) : C.Reader & C.Next}:
  %Equal.sym(Bool,valid,True{},vg) :
    {C.next.size(_,tag,i,len,size,Bytes.Bytes{len,buf}) ==
      (C.Reader{Bytes.Bytes{len,buf},i},C.Want{}) : C.Reader & C.Next}
  %Equal.sym(Bool,Bytes.fits(len,U32.add(i,1),size),False{},av) :
    {C.next.whole(_,tag,i,size,Bytes.Bytes{len,buf}) ==
      (C.Reader{Bytes.Bytes{len,buf},i},C.Want{}) : C.Reader & C.Next}
  {==}

def waits(+t: Tree.Tree<U32>, +len: U32, +i: U32, +size: U32,
    span: N.le(Nat.add(U32.to_nat(i),5n),U32.to_nat(len)), sr: {read(t,U32.add(i,1),4) == size : U32},
    legal: {Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)) == True{} : Bool},
    short: N.lt(U32.to_nat(len),Nat.add(U32.to_nat(U32.add(i,1)),U32.to_nat(size)))) ->
    {C.next(C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},i}) ==
      (C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},i},C.Want{}) : C.Reader & C.Next}:
  +j = U32.add(i,1)
  +k = U32.to_nat(j)
  +sum = Nat.add(k,U32.to_nat(size))
  +end = U32.to_nat(len)
  -buf = Tree.reify(U32,t)
  +tag = read(t,i,1)
  +valid = Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824))
  %Equal.sym(C.Reader & C.Next,C.next(C.Reader{Bytes.Bytes{len,buf},i}),
      C.next.size(valid,tag,i,len,size,Bytes.Bytes{len,buf}),dispatch(t,len,i,size,span,sr)) :
    {_ == (C.Reader{Bytes.Bytes{len,buf},i},C.Want{}) : C.Reader & C.Next}
  await_body(valid,tag,i,len,size,buf,legal,Equal.trans(Bool,Bytes.fits(len,j,size),Nat.is_le(sum,end),False{},
    L.u32_fits_nat(len,j,size),N.not_le_of_lt(end,sum,short)))
