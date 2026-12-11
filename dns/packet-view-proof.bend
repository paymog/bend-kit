import Base
import ./packet-cursor-proof.bend as C
import ../bytes/append-proof.bend as P
import ../bytes/b64rt-proof.bend as R
import ../http2/frame-header-proof.bend as H
import ../bits/field-proof.bend as F
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def View(+n: U32,+t: Tree.Tree<U32>,+i: U32,+s: String) -> Type:
  {Nat.add(U32.to_nat(i),String.length(s)) == U32.to_nat(n) : Nat} & P.Reads(s,t,i)

def End(+n: U32,+i: U32,+s: String) -> Data:
  {Nat.add(U32.to_nat(i),String.length(s)) == U32.to_nat(n) : Nat}

def add.bounds(+n: U32, +i: U32, +pre: String, +rest: String, e: End(n,i,pre ++ rest)) ->
  {Nat.add(Nat.add(U32.to_nat(i),String.length(pre)),String.length(rest)) == U32.to_nat(n) : Nat}:
  +k = U32.to_nat(i)
  +p = String.length(pre)
  +r = String.length(rest)
  %Equal.sym(Nat,Nat.add(Nat.add(k,p),r),Nat.add(k,Nat.add(p,r)),N.add_assoc(k,p,r)) : {_ == U32.to_nat(n) : Nat}
  %P.length_append(pre,rest) : {Nat.add(k,_) == U32.to_nat(n) : Nat}
  e

def int.fit(+n: U32,+i: U32,+w: U32,+s: String,hw: N.le(U32.to_nat(w),String.length(s)), end: End(n,i,s)) ->
  N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(n)):
  %end : N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),_)
  N.add_le_add_left(U32.to_nat(w),String.length(s),U32.to_nat(i),hw)

def advance.combine(+i: U32,+w: U32,
  step: {U32.to_nat(P.advance(U32.to_nat(w),i)) == Nat.add(U32.to_nat(w),U32.to_nat(i)) : Nat},
  sum: {U32.to_nat(U32.add(i,w)) == Nat.add(U32.to_nat(i),U32.to_nat(w)) : Nat}) -> {P.advance(U32.to_nat(w),i) == U32.add(i,w) : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(w)
  L.u32_to_nat_inj(P.advance(b,i),U32.add(i,w),
    Equal.trans(Nat,U32.to_nat(P.advance(b,i)),Nat.add(b,a),U32.to_nat(U32.add(i,w)),step,
      Equal.trans(Nat,Nat.add(b,a),Nat.add(a,b),U32.to_nat(U32.add(i,w)),N.add_comm(b,a),
        Equal.sym(Nat,U32.to_nat(U32.add(i,w)),Nat.add(a,b),sum))))

def advance.eq.at(+i: U32,+w: U32,+top: Nat,+cap: {top == L.pow2(32n) : Nat},+room: N.lt(Nat.add(U32.to_nat(i),U32.to_nat(w)),top)) ->
  {P.advance(U32.to_nat(w),i) == U32.add(i,w) : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(w)
  +other : N.lt(Nat.add(b,a),top) = (%N.add_comm(a,b) : N.lt(_,top); room)
  advance.combine(i,w,
    P.advance_nat(b,i,top,(%cap : N.le(top,_); N.le_refl(top)),other),
    L.u32_add_nat(i,w,(%cap : N.lt(Nat.add(a,b),_); room)))

def advance.eq(+len: U32,+i: U32,+w: U32,h: N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(len))) ->
  {P.advance(U32.to_nat(w),i) == U32.add(i,w) : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(w)
  advance.eq.at(i,w,L.pow2(32n),{==},N.lt_of_le_of_lt(Nat.add(a,b),U32.to_nat(len),L.pow2(32n),h,L.u32_to_nat_lt(len)))

def prefix.fit(+n: U32,+i: U32,+w: U32,+pre: String,+rest: String, width: {U32.to_nat(w) == String.length(pre) : Nat}, end: End(n,i,pre ++ rest)) ->
  N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(n)):
  +p = String.length(pre)
  +r = String.length(rest)
  int.fit(n,i,w,pre ++ rest,
    (%Equal.sym(Nat,U32.to_nat(w),p,width) : N.le(_,String.length(pre ++ rest));
     %Equal.sym(Nat,String.length(pre ++ rest),Nat.add(p,r),P.length_append(pre,rest)) : N.le(p,_)
     N.le_add_right(p,r)),end)

def next.end(+n: U32,+i: U32,+w: U32,+pre: String,+rest: String,+width: {U32.to_nat(w) == String.length(pre) : Nat}, +end: End(n,i,pre ++ rest)) -> End(n,U32.add(i,w),rest):
  +a = U32.to_nat(i)
  +b = U32.to_nat(w)
  +h = prefix.fit(n,i,w,pre,rest,width,end)
  +eq = L.u32_add_nat(i,w,N.lt_of_le_of_lt(Nat.add(a,b),U32.to_nat(n),L.pow2(32n),h,L.u32_to_nat_lt(n)))
  %Equal.sym(Nat,U32.to_nat(U32.add(i,w)),Nat.add(a,b),eq) : {Nat.add(_,String.length(rest)) == U32.to_nat(n) : Nat}
  %Equal.sym(Nat,b,String.length(pre),width) : {Nat.add(Nat.add(a,_),String.length(rest)) == U32.to_nat(n) : Nat}
  add.bounds(n,i,pre,rest,end)

def next.reads(+n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,width: {U32.to_nat(w) == String.length(pre) : Nat},
  h: N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(n)), read: P.Reads(pre ++ rest,t,i)) -> P.Reads(rest,t,U32.add(i,w)):
  %advance.eq(n,i,w,h) : P.Reads(rest,t,_)
  %Equal.sym(Nat,U32.to_nat(w),String.length(pre),width) : P.Reads(rest,t,P.advance(_,i))
  C.after(pre,rest,t,i,read)

def next(+n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,+width: {U32.to_nat(w) == String.length(pre) : Nat}, v: View(n,t,i,pre ++ rest)) -> View(n,t,U32.add(i,w),rest):
  (+end,read) = v
  (next.end(n,i,w,pre,rest,width,end),next.reads(n,t,i,w,pre,rest,width,prefix.fit(n,i,w,pre,rest,width,end),read))

def skip(+n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,width: {U32.to_nat(w) == String.length(pre) : Nat}, end: End(n,i,pre ++ rest)) ->
  {Bytes.Cursor.skip(C.at(n,t,i),w) == (C.at(n,t,U32.add(i,w)),True{}) : Bytes.Cursor & Bool}:
  C.skip(n,t,i,w,C.fit(n,i,w,prefix.fit(n,i,w,pre,rest,width,end)))

def word.value(+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,width: {U32.to_nat(w) == String.length(pre) : Nat},read: P.Reads(pre ++ rest,t,i)) ->
  {H.read(t,i,w) == C.fold(pre,0) : U32}:
  %Equal.sym(Nat,U32.to_nat(w),String.length(pre),width) : {R.ugo(_,t,i,True{},0,P.peek(t,i)) == C.fold(pre,0) : U32}
  C.word(pre,rest,t,i,0,read)

def num(~getter: Bytes.Bytes -> @+j:U32 -> Bytes.Bytes & Maybe<&2,U32>, +n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,
  +width: {U32.to_nat(w) == String.length(pre) : Nat}, v: View(n,t,i,pre ++ rest),
  alias: {getter(H.buf(n,t),i) == Bytes.uint(H.buf(n,t),i,w,True{}) : Bytes.Bytes & Maybe<&2,U32>}) ->
  {Bytes.Cursor.read(~U32,~getter,C.at(n,t,i),w) == (C.at(n,t,U32.add(i,w)),Some{C.fold(pre,0)}) : Bytes.Cursor & Maybe<&2,U32>}:
  (end,read) = v
  +room = prefix.fit(n,i,w,pre,rest,width,end)
  +x = H.read(t,i,w)
  +val = C.fold(pre,0)
  C.number(~getter,n,t,i,w,C.fit(n,i,w,room),val,
    Equal.trans(Bytes.Bytes & Maybe<&2,U32>,getter(H.buf(n,t),i),Bytes.uint(H.buf(n,t),i,w,True{}),(H.buf(n,t),Some{val}),alias,
      Equal.trans(Bytes.Bytes & Maybe<&2,U32>,Bytes.uint(H.buf(n,t),i,w,True{}),(H.buf(n,t),Some{x}),(H.buf(n,t),Some{val}),
        H.uint(n,t,i,w,H.fits(n,i,w,room)),Equal.cong(U32,Bytes.Bytes & Maybe<&2,U32>,a => (H.buf(n,t),Some{a}),x,val,word.value(t,i,w,pre,rest,width,read)))))

def copy.join(+h: U32,+tail: String,+t: Tree.Tree<U32>,+i: U32,+head: {P.peek(t,i) == h : U32},
  p: P.Reads(tail,t,U32.add(i,1)) & P.Reads(tail,t,U32.add(i,1))) ->
  P.Reads(SCon{Chr{h},tail},t,i) & P.Reads(SCon{Chr{h},tail},t,i):
  (a,b) = p
  ((head,a),(head,b))

def copy.reads(+s: String,+t: Tree.Tree<U32>,+i: U32,h: P.Reads(s,t,i)) -> P.Reads(s,t,i) & P.Reads(s,t,i):
  match s:
    case SNil{}: (Unit{},Unit{})
    case SCon{Chr{+c},+tail}:
      (+head,rs) = h
      copy.join(c,tail,t,i,head,copy.reads(tail,t,U32.add(i,1),rs))

def skip.step(+n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,
  +width: {U32.to_nat(w) == String.length(pre) : Nat}, v: View(n,t,i,pre ++ rest)) ->
  {Bytes.Cursor.skip(C.at(n,t,i),w) == (C.at(n,t,U32.add(i,w)),True{}) : Bytes.Cursor & Bool} & View(n,t,U32.add(i,w),rest):
  (+end,read) = v
  (skip(n,t,i,w,pre,rest,width,end),next(n,t,i,w,pre,rest,width,(end,read)))

def num.step.of(~get: Bytes.Bytes -> @+j:U32 -> Bytes.Bytes & Maybe<&2,U32>,
  +n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,+width: {U32.to_nat(w) == String.length(pre) : Nat}, +end: End(n,i,pre ++ rest),
  p: P.Reads(pre ++ rest,t,i) & P.Reads(pre ++ rest,t,i),
  alias: {get(H.buf(n,t),i) == Bytes.uint(H.buf(n,t),i,w,True{}) : Bytes.Bytes & Maybe<&2,U32>}) ->
  {Bytes.Cursor.read(~U32,~get,C.at(n,t,i),w) == (C.at(n,t,U32.add(i,w)),Some{C.fold(pre,0)}) : Bytes.Cursor & Maybe<&2,U32>} & View(n,t,U32.add(i,w),rest):
  (a,b) = p
  (num(~get,n,t,i,w,pre,rest,width,(end,a),alias),next(n,t,i,w,pre,rest,width,(end,b)))

def num.step(~get: Bytes.Bytes -> @+j:U32 -> Bytes.Bytes & Maybe<&2,U32>,
  +n: U32,+t: Tree.Tree<U32>,+i: U32,+w: U32,+pre: String,+rest:String,
  width: {U32.to_nat(w) == String.length(pre) : Nat}, v: View(n,t,i,pre ++ rest),
  alias: {get(H.buf(n,t),i) == Bytes.uint(H.buf(n,t),i,w,True{}) : Bytes.Bytes & Maybe<&2,U32>}) ->
  {Bytes.Cursor.read(~U32,~get,C.at(n,t,i),w) == (C.at(n,t,U32.add(i,w)),Some{C.fold(pre,0)}) : Bytes.Cursor & Maybe<&2,U32>} & View(n,t,U32.add(i,w),rest):
  (end,read) = v
  num.step.of(~get,n,t,i,w,pre,rest,width,end,copy.reads(pre ++ rest,t,i,read),alias)

def u16.step(+n: U32,+t: Tree.Tree<U32>,+i: U32,+hi: U32,+lo: U32,+rest: String,
  v: View(n,t,i,SCon{Chr{hi},SCon{Chr{lo},rest}})) ->
  {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{U32.or(U32.shln(hi,8n),lo)}) : Bytes.Cursor & Maybe<&2,U32>} & View(n,t,U32.add(i,2),rest):
  %F.u32_zero_or(hi) : {Bytes.Cursor.u16be(C.at(n,t,i)) == (C.at(n,t,U32.add(i,2)),Some{U32.or(U32.shln(_,8n),lo)}) : Bytes.Cursor & Maybe<&2,U32>} & View(n,t,U32.add(i,2),rest)
  num.step(~Bytes.get.u16be,n,t,i,2,SCon{Chr{hi},SCon{Chr{lo},SNil{}}},rest,{==},v,{==})

def add.one.gt(+p: Nat) -> N.lt(p,Nat.add(p,1n)):
  %Equal.sym(Nat,Nat.add(p,1n),1n+Nat.add(p,0n),N.add_succ(p,0n)) : N.lt(p,_)
  %Equal.sym(Nat,Nat.add(p,0n),p,N.add_zero(p)) : N.lt(p,1n+_)
  N.lt_succ_self(p)

def u8.step(+n: U32,+t: Tree.Tree<U32>,+i: U32,+c: U32,+rest: String, v: View(n,t,i,SCon{Chr{c},rest})) ->
  {Bytes.Cursor.u8(C.at(n,t,i)) == (C.at(n,t,U32.add(i,1)),Some{c}) : Bytes.Cursor & Maybe<&2,U32>} & View(n,t,U32.add(i,1),rest):
  (+end,read) = v
  (head,rs) = read
  +pre : String = SCon{Chr{c},SNil{}}
  +fit = prefix.fit(n,i,1,pre,rest,{==},end)
  (C.u8(n,t,i,c,C.fit(n,i,1,fit),H.byte_fits(n,i,N.lt_of_lt_of_le(U32.to_nat(i),Nat.add(U32.to_nat(i),1n),U32.to_nat(n),
      add.one.gt(U32.to_nat(i)),fit)),head),
    (next.end(n,i,1,pre,rest,{==},end),rs))

