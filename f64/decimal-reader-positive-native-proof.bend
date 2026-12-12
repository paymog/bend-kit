import Base
import ./f64.bend as F
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-reader-positive-entry-proof.bend as Entry
import ./decimal-reader-positive-width-proof.bend as Width
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Radix<-base: Nat,-radix: Nat> is Data:
  Words{word: {L.pow2(32n) == base : Nat},radix_bits: {L.pow2(U32.to_nat(16)) == radix : Nat},
    radix_rank: {L.pow2(16n) == radix : Nat},
    square: {Nat.mul(radix,radix) == base : Nat},pos: N.lt(0n,radix),wide: {Nat.pow(radix,7n) == L.pow2(112n) : Nat}}

def Drop(+xs: List<&2,U32>) -> U32: Cut.cut_count(U32.from_nat(Cut.count(xs)))

def Ready(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+e: U32,+drop: U32) -> Type:
  Raw.Ready<Entry.exponent(e,drop),W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base),Big.value(radix,Cut.front(xs,U32.to_nat(drop)))>

def kept(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+e: U32,+len: U32,cfg: Radix<base,radix>,
    len_eq: {U32.to_nat(len) == Cut.count(xs) : Nat},fit: N.le(8n,U32.to_nat(len)),can: Canon.canonical(xs,radix),limbs: Big.limbs(xs,radix)) ->
    Ready(base,radix,xs,e,U32.sub(len,8)):
  Words{word,radix_word,radix_rank,square,pos,wide} = cfg
  +dr = U32.sub(len,8)
  +k = U32.to_nat(dr)
  +b = U32.to_nat(len)
  +a = Cut.count(xs)
  +sum = Equal.trans(Nat,Nat.add(k,8n),b,a,Offset.difference(len,8,fit),len_eq)
  +available : N.le(k,a) = (%sum : N.le(k,_); N.le_add_right(k,8n))
  Width.packed(base,radix,xs,Entry.exponent(e,dr),dr,112n,wide,{==},word,radix_word,square,pos,can,Cut.sum_flip(k,8n,a,sum),Cut.split(k,xs,radix,limbs,available))

def ready_at(small: Bool,+base: Nat,+radix: Nat,+xs: List<&2,U32>,+e: U32,+len: U32,
    cfg: Radix<base,radix>,len_eq: {U32.to_nat(len) == Cut.count(xs) : Nat},test: {U32.is_lt(len,8) == small : Bool},
    can: Canon.canonical(xs,radix),limbs: Big.limbs(xs,radix)) -> Ready(base,radix,xs,e,U32.sub(len,Bool.pick(U32,small,len,8))):
  match small:
    case True{}: Width.zero(base,radix,xs,Entry.exponent(e,U32.sub(len,len)),U32.sub(len,len),Offset.zero_rank(len))
    case False{}: kept(base,radix,xs,e,len,cfg,len_eq,Offset.reverse_le(len,8,test),can,limbs)

def ready(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+e: U32,+len: U32,
    cfg: Radix<base,radix>,len_eq: {U32.to_nat(len) == Cut.count(xs) : Nat},can: Canon.canonical(xs,radix),limbs: Big.limbs(xs,radix)) ->
    Ready(base,radix,xs,e,Cut.cut_count(len)):
  %Equal.sym(U32,U32.min(len,8),Bool.pick(U32,U32.is_lt(len,8),len,8),Cut.min_pick(len,8)) : Ready(base,radix,xs,e,U32.sub(len,_))
  ready_at(U32.is_lt(len,8),base,radix,xs,e,len,cfg,len_eq,{==},can,limbs)

def drop_bound(+len: U32,+count: Nat,len_eq: {U32.to_nat(len) == count : Nat},drop: Cut.DropSize<len,Cut.cut_count(len)>) ->
    N.le(U32.to_nat(Cut.cut_count(len)),count):
  Cut.DropSize{+k,small,sum} = drop
  +d = U32.to_nat(Cut.cut_count(len))
  %Equal.trans(Nat,Nat.add(d,k),U32.to_nat(len),count,sum,len_eq) : N.le(d,_)
  N.le_add_right(d,k)

def native(+base: Nat,+radix: Nat,+sign: U32,+xs: List<&2,U32>,+e: U32,+digits: Nat,+goal: F.F64,
    +cfg: Radix<base,radix>,+count_room: N.lt(Cut.count(xs),base),
    room: N.lt(Nat.add(Nat.add(U32.to_nat(e),Nat.mul(Cut.count(xs),16n)),5235n),base),
    value: {Big.value(radix,xs) == Nat.mul(digits,Nat.pow(5n,U32.to_nat(e))) : Nat},
    can: Canon.canonical(xs,radix),limbs: Big.limbs(xs,radix),copy: Big.limbs(xs,radix),
    round: Raw.Replay(base,sign,Nat.mul(digits,Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) -> {F.Rd.pos(sign,xs,e) == goal : F.F64}:
  Words{+word,+radix_word,radix_rank,square,pos,wide} = cfg
  +n = Cut.count(xs)
  +len = U32.from_nat(n)
  +d = Drop(xs)
  +rank = U32.to_nat(d)
  +fits = L.u32_to_from_nat(n,Big.below_word(n,base,word,count_room))
  +bound = drop_bound(len,n,fits,Cut.count_cut(len))
  +u = U32.to_nat(e)
  +y = Nat.add(Nat.add(u,Nat.mul(rank,16n)),5235n)
  +z = Nat.add(Nat.add(u,Nat.mul(n,16n)),5235n)
  +le = N.add_le_add_right(Nat.add(u,Nat.mul(rank,16n)),Nat.add(u,Nat.mul(n,16n)),5235n,N.add_le_add_left(Nat.mul(rank,16n),Nat.mul(n,16n),u,N.mul_le_mul_right(rank,n,16n,bound)))
  Entry.cut(base,radix,sign,e,d,xs,digits,F.Rd.pos(sign,xs,e),goal,radix_rank,value,
    Entry.rank_exp(e,d,16,5235,base,word,N.lt_of_le_of_lt(y,z,base,le,room)),ready(base,radix,xs,e,len,cfg,fits,can,copy),
    Cut.reader(base,radix,sign,e,xs,word,radix_word,square,pos,limbs,count_room),round)
