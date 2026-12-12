import Base
import ./decimal-fast-cache-product-proof.bend as Product
import ./f64.bend as F
import ./decimal-width-limit-proof.bend as Limit
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-fix-proof.bend as Fix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mul_power(+a: Nat,+b: Nat,+s: Nat,+x: Nat,+y: Nat,aa: {L.pow2(a) == x : Nat},bb: {L.pow2(b) == y : Nat},
    sum: {Nat.add(a,b) == s : Nat}) -> {L.pow2(s) == Nat.mul(x,y) : Nat}:
  %aa : {L.pow2(s) == Nat.mul(_,y) : Nat}
  %bb : {L.pow2(s) == Nat.mul(L.pow2(a),_) : Nat}
  %sum : {L.pow2(_) == Nat.mul(L.pow2(a),L.pow2(b)) : Nat}
  Field.pow2_add(a,b)

def full(+cap: Nat,+word: {L.pow2(32n) == cap : Nat}) -> {L.pow2(64n) == Nat.mul(cap,cap) : Nat}:
  mul_power(32n,32n,64n,cap,cap,word,word,{==})

def block_at(+cap: Nat,+v: Nat,proof: {v == Nat.mul(cap,cap) : Nat}) -> {v == Product.block(cap) : Nat}:
  proof

def half_full(+cap: Nat,+hal: Nat,word: {L.pow2(32n) == cap : Nat},half: {L.pow2(31n) == hal : Nat}) ->
    {L.pow2(63n) == Nat.mul(hal,cap) : Nat}:
  mul_power(31n,32n,63n,hal,cap,half,word,{==})

def lower(+cap: Nat,+hal: Nat,word: {L.pow2(32n) == cap : Nat},half: {L.pow2(31n) == hal : Nat},block: {L.pow2(64n) == Product.block(cap) : Nat}) ->
    {L.pow2(127n) == Nat.mul(Nat.mul(hal,cap),Product.block(cap)) : Nat}:
  mul_power(63n,64n,127n,Nat.mul(hal,cap),Product.block(cap),half_full(cap,hal,word,half),block,{==})

def upper(+cap: Nat,+block: {L.pow2(64n) == Product.block(cap) : Nat}) -> {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat}:
  mul_power(64n,64n,128n,Product.block(cap),Product.block(cap),block,block,{==})

def twice(+hal: Nat,+cap: Nat,low: {L.pow2(31n) == hal : Nat},high: {L.pow2(32n) == cap : Nat}) -> {Nat.add(hal,hal) == cap : Nat}:
  +p = Nat.mul(2n,hal)
  +q = Nat.add(hal,hal)
  +rank = mul_power(1n,31n,32n,2n,hal,{==},low,{==})
  Equal.trans(Nat,q,p,cap,Equal.sym(Nat,p,q,Equal.cong(Nat,Nat,j => Nat.add(hal,j),Nat.mul(1n,hal),hal,N.one_mul(hal))),
    Equal.trans(Nat,p,L.pow2(32n),cap,Equal.sym(Nat,L.pow2(32n),p,rank),high))

def wide(+cap: Nat,+hal: Nat,half: {L.pow2(63n) == Nat.mul(hal,cap) : Nat},full: {L.pow2(64n) == Product.block(cap) : Nat}) ->
    {Nat.mul(Nat.mul(hal,cap),2n) == Product.block(cap) : Nat}:
  +v = Nat.mul(Nat.mul(hal,cap),2n)
  Equal.trans(Nat,v,L.pow2(64n),Product.block(cap),Equal.sym(Nat,L.pow2(64n),v,mul_power(63n,1n,64n,Nat.mul(hal,cap),2n,half,{==},{==})),full)

def decimal_limbs() -> {F.Big.times(20n,10,Seed.one()) == [0,25360,24109,27591,5] : List<&2,U32>}:
  +out : List<&2,U32> = [0,25360,24109,27591,5]
  Limit.four_more(16n,Seed.one(),[10000],out,{==},
    Limit.four_more(12n,[10000],[57600,1525],out,{==},
      Limit.four_more(8n,[57600,1525],[4096,54437,232],out,{==},
        Limit.four_more(4n,[4096,54437,232],[0,28609,34546,35],out,{==},{==}))))

def decimal_cmp() -> {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),63)),F.Big.norm(F.Big.times(20n,10,Seed.one()))) == LT{} : Cmp}:
  Limit.by_limbs(F.Big.shl(Seed.one(),63),F.Big.times(20n,10,Seed.one()),[0,0,0,32768],[0,25360,24109,27591,5],{==},decimal_limbs(),{==})

def decimal(+base: Nat,+cap: Nat,+lim: Nat,radix: Fix.Radix<base,cap>,range: {L.pow2(63n) == lim : Nat}) -> N.le(lim,Nat.pow(10n,20n)):
  +p = Nat.pow(10n,20n)
  +lt = Limit.bound_at(base,cap,63,20n,lim,p,radix,
    Equal.trans(Nat,Seed.power(63),L.pow2(63n),lim,Limit.binary_index(63,63n,{==}),range),Limit.decimal_base(20n,10n,{==}),decimal_cmp())
  N.le_of_lt(lim,p,lt)
