import Base
import ./f64.bend as F
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-fix-proof.bend as Fix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def one_product(+base: Nat,+p: Nat) -> {Nat.mul(Big.value(base,Seed.one()),p) == p : Nat}:
  %Equal.sym(Nat,Big.value(base,Seed.one()),1n,Seed.one_rank(base)) : {Nat.mul(_,p) == p : Nat}
  N.one_mul(p)

def compare(+base: Nat,+k: U32,+n: Nat,+p: Nat,+q: Nat,pos: N.lt(0n,base),
    lhs: {Seed.power(k) == p : Nat},rhs: {Nat.pow(U32.to_nat(10),n) == q : Nat},
    hit: {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),k)),F.Big.norm(F.Big.times(n,10,Seed.one()))) == LT{} : Cmp},
    a: {Big.value(base,F.Big.shl(Seed.one(),k)) == Nat.mul(Big.value(base,Seed.one()),Seed.power(k)) : Nat} & Big.limbs(F.Big.shl(Seed.one(),k),base),
    b: Big.Times(n,10,Seed.one(),base)) -> N.lt(p,q):
  (rank_a,limbs_a) = a
  (rank_b,limbs) = b
  +x = F.Big.shl(Seed.one(),k)
  +y = F.Big.times(n,10,Seed.one())
  +av = Big.value(base,x)
  +bv = Big.value(base,y)
  +power = Seed.power(k)
  +digits = Nat.pow(U32.to_nat(10),n)
  +ca = Equal.trans(Nat,av,Nat.mul(Big.value(base,Seed.one()),power),p,rank_a,
    Equal.trans(Nat,Nat.mul(Big.value(base,Seed.one()),power),power,p,one_product(base,power),lhs))
  +cb = Equal.trans(Nat,bv,Nat.mul(Big.value(base,Seed.one()),digits),q,rank_b,
    Equal.trans(Nat,Nat.mul(Big.value(base,Seed.one()),digits),digits,q,one_product(base,digits),rhs))
  +c = F.Big.cmp(F.Big.norm(x),F.Big.norm(y))
  +d = Nat.cmp(av,bv)
  +rank = Equal.trans(Cmp,d,c,LT{},Equal.sym(Cmp,c,d,Canon.cmp_norm(x,y,base,pos,limbs_a,limbs)),hit)
  %ca : N.lt(_,q)
  %cb : N.lt(av,_)
  Equal.cong(Cmp,Bool,Cmp.is_lt,d,LT{},rank)

def bound_at(+base: Nat,+cap: Nat,+k: U32,+n: Nat,+p: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,
    lhs: {Seed.power(k) == p : Nat},rhs: {Nat.pow(U32.to_nat(10),n) == q : Nat},
    hit: {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),k)),F.Big.norm(F.Big.times(n,10,Seed.one()))) == LT{} : Cmp}) -> N.lt(p,q):
  Fix.Radix{+half,+word,+square,+ten,+pos} = radix
  compare(base,k,n,p,q,pos,lhs,rhs,hit,Big.shl(Seed.one(),k,base,cap,half,word,square,pos,(N.lt_of_lt_of_le(1n,10n,base,{==},ten),Unit{})),
    Big.times(n,10,Seed.one(),base,cap,half,word,square,ten,pos,(N.lt_of_lt_of_le(1n,10n,base,{==},ten),Unit{})))

def binary_index(+k: U32,+n: Nat,eq: {U32.to_nat(k) == n : Nat}) -> {Seed.power(k) == L.pow2(n) : Nat}:
  Equal.cong(Nat,Nat,L.pow2,U32.to_nat(k),n,eq)

def decimal_base(+n: Nat,+b: Nat,eq: {U32.to_nat(10) == b : Nat}) -> {Nat.pow(U32.to_nat(10),n) == Nat.pow(b,n) : Nat}:
  Equal.cong(Nat,Nat,x => Nat.pow(x,n),U32.to_nat(10),b,eq)

def four_more(+n: Nat,+a: List<&2,U32>,+b: List<&2,U32>,+c: List<&2,U32>,
    four: {F.Big.times(4n,10,a) == b : List<&2,U32>},rest: {F.Big.times(n,10,b) == c : List<&2,U32>}) ->
    {F.Big.times(4n+n,10,a) == c : List<&2,U32>}:
  +mid = F.Big.times(n,10,F.Big.times(4n,10,a))
  Equal.trans(List<&2,U32>,mid,F.Big.times(n,10,b),c,
    Equal.cong(List<&2,U32>,List<&2,U32>,x => F.Big.times(n,10,x),F.Big.times(4n,10,a),b,four),rest)

def decimal_limbs() -> {F.Big.times(16n,10,Seed.one()) == [0,28609,34546,35] : List<&2,U32>}:
  four_more(12n,Seed.one(),[10000],[0,28609,34546,35],{==},
    four_more(8n,[10000],[57600,1525],[0,28609,34546,35],{==},
      four_more(4n,[57600,1525],[4096,54437,232],[0,28609,34546,35],{==},{==})))

def by_limbs(+a: List<&2,U32>,+b: List<&2,U32>,+x: List<&2,U32>,+y: List<&2,U32>,
    ea: {a == x : List<&2,U32>},eb: {b == y : List<&2,U32>},order: {F.Big.cmp(F.Big.norm(x),F.Big.norm(y)) == LT{} : Cmp}) ->
    {F.Big.cmp(F.Big.norm(a),F.Big.norm(b)) == LT{} : Cmp}:
  %Equal.sym(List<&2,U32>,a,x,ea) : {F.Big.cmp(F.Big.norm(_),F.Big.norm(b)) == LT{} : Cmp}
  %Equal.sym(List<&2,U32>,b,y,eb) : {F.Big.cmp(F.Big.norm(x),F.Big.norm(_)) == LT{} : Cmp}
  order

def threshold() -> {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),53)),F.Big.norm(F.Big.times(16n,10,Seed.one()))) == LT{} : Cmp}:
  by_limbs(F.Big.shl(Seed.one(),53),F.Big.times(16n,10,Seed.one()),[0,0,0,32],[0,28609,34546,35],{==},decimal_limbs(),{==})

def limit(+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>) -> N.lt(L.pow2(53n),Nat.pow(10n,16n)):
  bound_at(base,cap,53,16n,L.pow2(53n),Nat.pow(10n,16n),radix,binary_index(53,53n,{==}),decimal_base(16n,10n,{==}),threshold())
