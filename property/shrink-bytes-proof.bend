import Base
import ./shrink.bend as S
import ./shrink-order-proof.bend as O
import ./shrink-list-proof.bend as Lists
import ../bits/field-proof.bend as Bits
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def units(xs: List<&2,U32>) -> Nat: Lists.rank(~U32,~U32.to_nat,xs)
def rank(b: Bytes.Bytes) -> Nat: units(S.bytes.codes(Bytes.to_string(b)))

def bytes.roundtrip(+s: String,+limit: Nat,small: N.lt(Nat.add(String.length(s),3n),limit),fits: N.le(limit,L.pow2(32n))) ->
  {Bytes.to_string(Bytes.from_string(s)) == Packed.mask(s) : String}:
  +n = Local.count(s,0)
  +t = Packed.from_string(s)
  %Equal.sym(Bytes.Bytes,Bytes.from_string(s),Bytes.Bytes{n,Tree.reify(U32,t)},Hub.from_string.tree(s)) : {Bytes.to_string(_) == Packed.mask(s) : String}
  %Equal.sym(String,Bytes.to_string(Bytes.Bytes{n,Tree.reify(U32,t)}),Local.to_string(Local.Bytes{n,Tree.reify(U32,t)}),Hub.to_string.same(n,t)) : {_ == Packed.mask(s) : String}
  %Packed.from_bridge(s) : {Local.to_string(_) == Packed.mask(s) : String}
  Packed.canonical_roundtrip(s,limit,small,fits)

def b8.le(+x: U32) -> N.le(U32.to_nat(Bytes.b8(x)),U32.to_nat(x)):
  %Equal.sym(Nat,U32.to_nat(Bytes.b8(x)),Nat.mod(U32.to_nat(x),256n),Bits.mask_mod(x,8,{==})) : N.le(_,U32.to_nat(x))
  N.mod_le(U32.to_nat(x),256n)

def mask.le(+xs: List<&2,U32>) -> N.le(units(S.bytes.codes(Packed.mask(S.bytes.chars(xs)))),units(xs)):
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      +a = U32.to_nat(Bytes.b8(h))
      +b = U32.to_nat(h)
      +before = units(S.bytes.codes(Packed.mask(S.bytes.chars(t))))
      +after = units(t)
      N.le_trans(Nat.add(a,before),Nat.add(a,after),Nat.add(b,after),N.add_le_add_left(before,after,a,mask.le(t)),N.add_le_add_right(a,b,after,b8.le(h)))

def chars.length(+xs: List<&2,U32>) -> {String.length(S.bytes.chars(xs)) == Lists.length(~U32,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> +t:
      Equal.cong(Nat,Nat,n => 1n+n,String.length(S.bytes.chars(t)),Lists.length(~U32,t),chars.length(t))

def codes.length(+s: String) -> {Lists.length(~U32,S.bytes.codes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},+t}:
      Equal.cong(Nat,Nat,n => 1n+n,Lists.length(~U32,S.bytes.codes(t)),String.length(t),codes.length(t))

def chars.fit(+xs: List<&2,U32>,+n: Nat,+limit: Nat,src: N.lt(Nat.add(n,3n),limit),candidate: N.lt(Lists.length(~U32,xs),1n+n)) ->
  N.lt(Nat.add(String.length(S.bytes.chars(xs)),3n),limit):
  +m = Lists.length(~U32,xs)
  %Equal.sym(Nat,String.length(S.bytes.chars(xs)),m,chars.length(xs)) : N.lt(Nat.add(_,3n),limit)
  N.lt_of_le_of_lt(Nat.add(m,3n),Nat.add(n,3n),limit,N.add_le_add_right(m,n,3n,N.le_of_lt_succ(m,n,candidate)),src)

def candidate(+xs: List<&2,U32>,+bound: Nat,+limit: Nat,small: N.lt(units(xs),bound),
  size: N.lt(Nat.add(String.length(S.bytes.chars(xs)),3n),limit),fits: N.le(limit,L.pow2(32n))) ->
  N.lt(rank(Bytes.from_string(S.bytes.chars(xs))),bound):
  +s = S.bytes.chars(xs)
  %Equal.sym(String,Bytes.to_string(Bytes.from_string(s)),Packed.mask(s),bytes.roundtrip(s,limit,size,fits)) : N.lt(units(S.bytes.codes(_)),bound)
  N.lt_of_le_of_lt(units(S.bytes.codes(Packed.mask(s))),units(xs),bound,mask.le(xs),small)

def packed(+n: Nat,+bound: Nat,+limit: Nat,+src: N.lt(Nat.add(n,3n),limit),+fits: N.le(limit,L.pow2(32n)),xs: List<&1,List<&2,U32>>,
  order: O.Below(~List<&2,U32>,~Lists.rank(~U32,~U32.to_nat),bound,xs),sizes: O.Below(~List<&2,U32>,~Lists.length(~U32),1n+n,xs)) ->
  O.Below(~Bytes.Bytes,~rank,bound,S.bytes.of(xs)):
  match xs:
    case Nil{}: Unit{}
    case +h <> t:
      (small,rest) = order
      (size,more) = sizes
      (candidate(h,bound,limit,small,chars.fit(h,n,limit,src,size),fits),packed(n,bound,limit,src,fits,t,rest,more))

def codes.fit(+s: String,+limit: Nat,room: N.lt(Nat.add(String.length(s),3n),limit)) ->
  N.lt(Nat.add(Lists.length(~U32,S.bytes.codes(s)),3n),limit):
  %Equal.sym(Nat,Lists.length(~U32,S.bytes.codes(s)),String.length(s),codes.length(s)) : N.lt(Nat.add(_,3n),limit)
  room

def coded(+xs: List<&2,U32>,+limit: Nat,room: N.lt(Nat.add(Lists.length(~U32,xs),3n),limit),fits: N.le(limit,L.pow2(32n)),
  order: O.Below(~List<&2,U32>,~Lists.rank(~U32,~U32.to_nat),units(xs),S.list(~U32,~S.u32,xs)),
  sizes: O.Below(~List<&2,U32>,~Lists.length(~U32),1n+Lists.length(~U32,xs),S.list(~U32,~S.u32,xs))) ->
  O.Below(~Bytes.Bytes,~rank,units(xs),S.bytes.of(S.list(~U32,~S.u32,xs))):
  packed(Lists.length(~U32,xs),units(xs),limit,room,fits,S.list(~U32,~S.u32,xs),order,sizes)

def elements(+xs: List<&2,U32>) -> Lists.ElementOrder(~U32,~U32.to_nat,~S.u32,xs):
  match xs:
    case Nil{}: Unit{}
    case +h <> t: (O.word(h),elements(t))

def word.order(+xs: List<&2,U32>) -> O.Below(~List<&2,U32>,~Lists.rank(~U32,~U32.to_nat),units(xs),S.list(~U32,~S.u32,xs)):
  Lists.run(~U32,~U32.to_nat,~S.u32,xs,elements(xs))

def text(+s: String,+limit: Nat,room: N.lt(Nat.add(String.length(s),3n),limit),fits: N.le(limit,L.pow2(32n))) ->
  O.Below(~Bytes.Bytes,~rank,units(S.bytes.codes(s)),S.bytes.of(S.list(~U32,~S.u32,S.bytes.codes(s)))):
  +xs = S.bytes.codes(s)
  coded(xs,limit,codes.fit(s,limit,room),fits,word.order(xs),Lists.not_longer(~U32,~S.u32,xs))

def run(b: Bytes.Bytes,+limit: Nat,room: N.lt(Nat.add(String.length(Bytes.to_string(b)),3n),limit),fits: N.le(limit,L.pow2(32n))) ->
  O.Below(~Bytes.Bytes,~rank,rank(b),S.bytes(b)):
  text(Bytes.to_string(b),limit,room,fits)
