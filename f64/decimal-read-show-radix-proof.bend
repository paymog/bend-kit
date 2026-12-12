import Base
import ./decimal-fast-capacity-proof.bend as Capacity
import ./decimal-fast-certified-power-proof.bend as Fast
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-cache-seed-proof.bend as Seed
import ./decimal-cache-edge-proof.bend as Cache
import ./decimal-fix-proof.bend as Fix
import ./decimal-add-proof.bend as Add
import ./decimal-sub-proof.bend as Sub
import ./decimal-generator-proof.bend as Gen
import ./decimal-limb-proof.bend as Big
import ./decimal-printer-band-proof.bend as Word
import ./round-clz-proof.bend as Clz
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Radix<-base: Nat,-cap: Nat,-hal: Nat,-bias: Nat> is Data:
  Radix{printer: Fast.Setup<base,cap,hal,bias>,generator: Gen.Radix<base,cap>,table: Cache.Radix<base,cap>,
    half: {L.pow2(127n) == Nat.mul(Nat.mul(hal,cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat}}

def fits(+lim: Nat,+wide: Nat,e: {Nat.mul(lim,2n) == wide : Nat}) -> N.le(lim,wide):
  Cell.le_right_at(lim,Nat.mul(lim,2n),wide,e,
    Cell.le_left_at(lim,Nat.mul(lim,1n),Nat.mul(lim,2n),Equal.sym(Nat,Nat.mul(lim,1n),lim,N.mul_one(lim)),Cell.times_right_le(1n,2n,lim,{==})))

def ready(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+digit: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},
    +square: {cap == Nat.mul(base,base) : Nat},+half: {L.pow2(31n) == hal : Nat},bias_eq: {L.pow2(30n) == bias : Nat},
    +base_pos: N.lt(0n,base),cap_pos: N.lt(0n,cap),hal_pos: N.lt(0n,hal),+ten: N.le(10n,base),sub: Sub.Radix<base,cap>) -> Radix<base,cap,hal,bias>:
  +fix : Fix.Radix<base,cap> = Fix.Radix{digit,word,square,ten,base_pos}
  +ascii = Word.word_fit(58n,cap,word,{==})
  +three = N.le_trans(3n,10n,base,{==},ten)
  +add : Add.Radix<base,cap> = Add.Radix{digit,word,square,three}
  +block = Capacity.block_at(cap,L.pow2(64n),Capacity.full(cap,word))
  +lim = Capacity.half_full(cap,hal,word,half)
  +top = Nat.mul(hal,cap)
  +wide = Capacity.wide(cap,hal,lim,block)
  +printer : Fast.Setup<base,cap,hal,bias> =
    Fast.Setup{word,Capacity.twice(hal,cap,half,word),bias_eq,ascii,fix,add,ten,cap_pos,hal_pos,lim,wide,block,fits(top,Product.block(cap),wide),Capacity.decimal(base,cap,top,fix,lim)}
  Radix{printer,Gen.Radix{word,Word.word_fit(10n,cap,word,{==}),add,sub,base_pos,ten},Cache.Radix{digit,word,square,base_pos},
    Capacity.lower(cap,hal,word,half,block),Capacity.upper(cap,block)}

def native() -> Radix<L.pow2(16n),L.pow2(32n),U32.to_nat(2147483648),L.pow2(30n)>:
  ready(L.pow2(16n),L.pow2(32n),U32.to_nat(2147483648),L.pow2(30n),{==},{==},Big.radix_square(16n,32n,{==}),
    Equal.sym(Nat,U32.to_nat(2147483648),L.pow2(31n),Seed.zero_hi()),{==},
    Field.pow2_pos(16n),Field.pow2_pos(32n),Floor.lt_right_at(0n,L.pow2(31n),U32.to_nat(2147483648),Equal.sym(Nat,U32.to_nat(2147483648),L.pow2(31n),Seed.zero_hi()),Field.pow2_pos(31n)),
    N.le_trans(10n,L.pow2(4n),L.pow2(16n),{==},Clz.pow_le(4n,16n,{==})),Sub.radix())

type Native is Data:
  Native{base: Nat,cap: Nat,bias: Nat,proof: Radix<base,cap,U32.to_nat(2147483648),bias>}

def native_basis() -> Native:
  Native{L.pow2(16n),L.pow2(32n),L.pow2(30n),native()}
