import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./blob-prefix-proof.bend as Blob
import ./decimal-limb-proof.bend as Half
import ./decimal-negate-proof.bend as Rank
import ./decimal-parse-proof.bend as Parse
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-split-proof.bend as Split
import ../bytes/append-proof.bend as Text
import ../bignum/text-ascii-proof.bend as Digits
import ./decode-wire-header-proof.bend as Header
import ../bignum/add-limbs-proof.bend as A
import ../bignum/mul-word-proof.bend as Product
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def items(xs: List<&2,V.V>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{v,t}: 1n+items(t)

def has_tag(v: V.V) -> Digits.Nonempty(Split.node(v)):
  match v:
    case V.Simple{b}: Unit{}
    case V.Error{b}: Unit{}
    case V.Int{h,l}: Unit{}
    case V.Bulk{b}: Unit{}
    case V.Arr{xs}: Unit{}
    case V.Null{}: Unit{}
    case V.Boolean{b}: Unit{}
    case V.Double{b}: Unit{}
    case V.BigNum{b}: Unit{}
    case V.BulkError{b}: Unit{}
    case V.Verbatim{f,b}: Unit{}
    case V.Dict{xs}: Unit{}
    case V.Set{xs}: Unit{}
    case V.Attr{xs}: Unit{}
    case V.Push{xs}: Unit{}

def wire_bound(xs: List<&2,V.V>) -> N.le(items(xs),String.length(W.wire(xs))):
  match xs:
    case Nil{}: {==}
    case Con{+v,+t}:
      +a = Split.node(v)
      +b = W.wire(t)
      %Split.cons(v,t) : N.le(1n+items(t),String.length(_))
      %Equal.sym(Nat,String.length(a ++ b),Nat.add(String.length(a),String.length(b)),Text.length_append(a,b)) : N.le(1n+items(t),_)
      N.le_trans(1n+items(t),1n+String.length(b),Nat.add(String.length(a),String.length(b)),
        N.succ_le_succ(items(t),String.length(b),wire_bound(t)),
        N.add_le_add_right(1n,String.length(a),String.length(b),N.succ_le_of_lt(0n,String.length(a),Header.nonempty(a,has_tag(v)))))

def count_from(xs: List<&2,V.V>,+n: U32,+len: U32,
    room: N.le(Nat.add(U32.to_nat(n),items(xs)),U32.to_nat(len))) -> {U32.to_nat(W.count_from(xs,n)) == Nat.add(U32.to_nat(n),items(xs)) : Nat}:
  match xs:
    case Nil{}: Equal.sym(Nat,Nat.add(U32.to_nat(n),0n),U32.to_nat(n),N.add_zero(U32.to_nat(n)))
    case Con{v,+t}:
      +m = U32.to_nat(n)
      +d = items(t)
      +shift : {Nat.add(Nat.add(m,1n),d) == Nat.add(m,1n+d) : Nat} = N.add_assoc(m,1n,d)
      +r : N.le(Nat.add(Nat.add(m,1n),d),U32.to_nat(len)) = (%Equal.sym(Nat,Nat.add(Nat.add(m,1n),d),Nat.add(m,1n+d),shift) : N.le(_,U32.to_nat(len)); room)
      +next = U32.add(n,1)
      +bounded = N.le_trans(Nat.add(m,1n),Nat.add(Nat.add(m,1n),d),U32.to_nat(len),N.le_add_right(Nat.add(m,1n),d),r)
      +step = Blob.add_bounded(n,1,len,bounded)
      +q : N.le(Nat.add(U32.to_nat(next),d),U32.to_nat(len)) = (
        %Equal.sym(Nat,U32.to_nat(next),Nat.add(m,1n),step) : N.le(Nat.add(_,d),U32.to_nat(len)); r)
      Equal.trans(Nat,U32.to_nat(W.count_from(t,next)),Nat.add(U32.to_nat(next),d),Nat.add(m,1n+d),count_from(t,next,len,q),
        Equal.trans(Nat,Nat.add(U32.to_nat(next),d),Nat.add(Nat.add(m,1n),d),Nat.add(m,1n+d),
          Equal.cong(Nat,Nat,x => Nat.add(x,d),U32.to_nat(next),Nat.add(m,1n),step),shift))

def count(+xs: List<&2,V.V>,+len: U32,room: N.le(items(xs),U32.to_nat(len))) -> {U32.to_nat(W.count(xs)) == items(xs) : Nat}:
  count_from(xs,0,len,room)

def sub_one(+a: U32,+b: U32,+h: {U32.to_nat(a) == 1n+U32.to_nat(b) : Nat}) -> {U32.sub(a,1) == b : U32}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +room : N.le(1n,x) = (%Equal.sym(Nat,x,1n+y,h) : N.le(1n,_); N.zero_le(y))
  L.u32_to_nat_inj(U32.sub(a,1),b,Equal.trans(Nat,U32.to_nat(U32.sub(a,1)),Nat.sub(x,1n),y,L.u32_sub_nat(a,1,room),
    Equal.trans(Nat,Nat.sub(x,1n),Nat.sub(y,0n),y,Equal.cong(Nat,Nat,z => Nat.sub(z,1n),x,1n+y,h),N.sub_zero(y))))

def children(t: List<&2,V.V>,+total: U32,+len: U32,+fits: N.le(items(t),U32.to_nat(len)),+n: {U32.to_nat(total) == 1n+items(t) : Nat}) -> Walk.Last(t,total):
  match t:
    case Nil{}:
      %Equal.sym(Bool,U32.is_eq(total,1),Nat.is_eq(U32.to_nat(total),1n),L.u32_is_eq_nat(total,1)) : {_ == True{} : Bool}
      %Equal.sym(Nat,U32.to_nat(total),1n,n) : {Nat.is_eq(_,1n) == True{} : Bool}
      {==}
    case Con{+v,+xs}:
      +d = items(xs)
      +rest = W.count(t)
      test : {U32.is_eq(total,1) == False{} : Bool} = (
        %Equal.sym(Bool,U32.is_eq(total,1),Nat.is_eq(U32.to_nat(total),1n),L.u32_is_eq_nat(total,1)) : {_ == False{} : Bool}
        %Equal.sym(Nat,U32.to_nat(total),2n+d,n) : {Nat.is_eq(_,1n) == False{} : Bool}
        {==})
      (test,sub_one(total,rest,Equal.trans(Nat,U32.to_nat(total),1n+items(t),1n+U32.to_nat(rest),n,
        Equal.cong(Nat,Nat,x => 1n+x,items(t),U32.to_nat(rest),Equal.sym(Nat,U32.to_nat(rest),items(t),count(t,len,fits))))))

def counts(xs: List<&2,V.V>,+len: U32,+room: N.le(items(xs),U32.to_nat(len))) -> Walk.Counts(xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+v,+t}:
      +tail = N.le_trans(items(t),1n+items(t),U32.to_nat(len),N.le_add_left(items(t),1n),room)
      (children(t,W.count(xs),len,tail,count(xs,len,room)),counts(t,len,tail))

def mul2(+q: U32,+cap: Nat,width: Rank.WordWidth<cap>,room: N.lt(Nat.mul(U32.to_nat(q),2n),cap)) ->
    {U32.to_nat(U32.mul(q,2)) == Nat.mul(U32.to_nat(q),2n) : Nat}:
  Product.product.exact(q,2,cap,Equal.sym(Nat,L.pow2(32n),cap,Rank.width_of(cap,width)),room)

def left_word(+n: U32,+bit: U32,+cap: Nat,+width: Rank.WordWidth<cap>,parity: {U32.and(n,1) == bit : U32}) ->
    {U32.add(U32.mul(U32.shr(n),2),bit) == n : U32}:
  +q = U32.shr(n)
  +p = Nat.mul(U32.to_nat(q),2n)
  +r = U32.to_nat(bit)
  +x = U32.to_nat(n)
  +full : {Nat.add(p,r) == x : Nat} = (
    %parity : {Nat.add(p,U32.to_nat(_)) == x : Nat}
    Half.split(n,1,2n,{==},{==}))
  +bound : N.lt(Nat.add(p,r),cap) = (
    %Equal.sym(Nat,Nat.add(p,r),x,full) : N.lt(_,cap)
    Parse.word_lt(n,cap,Rank.width_of(cap,width)))
  +a = U32.mul(q,2)
  +ae = mul2(q,cap,width,N.lt_of_le_of_lt(p,Nat.add(p,r),cap,N.le_add_right(p,r),bound))
  +space : N.lt(Nat.add(U32.to_nat(a),r),cap) = (%Equal.sym(Nat,U32.to_nat(a),p,ae) : N.lt(Nat.add(_,r),cap); bound)
  L.u32_to_nat_inj(U32.add(a,bit),n,
    Equal.trans(Nat,U32.to_nat(U32.add(a,bit)),Nat.add(U32.to_nat(a),r),x,
      A.plus.exact(a,bit,cap,Equal.sym(Nat,L.pow2(32n),cap,Rank.width_of(cap,width)),space),
      Equal.trans(Nat,Nat.add(U32.to_nat(a),r),Nat.add(p,r),x,Equal.cong(Nat,Nat,w => Nat.add(w,r),U32.to_nat(a),p,ae),full)))
