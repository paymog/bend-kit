import Base
import ./decimal-add-proof.bend as Add
import ./decimal-limb-proof.bend as Big
import ./decimal-fast-capacity-proof.bend as Capacity
import ./decimal-retained-proof.bend as Retained
import ./decimal-reader-left-wide-proof.bend as Wide
import ./round-forward-left-proof.bend as Left
import ./round-adjust-compose-proof.bend as Constants
import ./decimal-cache-seed-proof.bend as Seed
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Layout<-base: Nat,-radix: Nat,-half: Nat,-limb: Nat,-cap: Nat> is Data:
  Layout{word: {L.pow2(32n) == base : Nat},digit: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat},bp: N.lt(0n,base),rp: N.lt(0n,radix),
    hp: N.lt(0n,half),twice: {Nat.double(half) == base : Nat},add: Add.Radix<radix,base>,left: Left.Range<base,limb>,
    limb_cut: {U32.to_nat(2097152) == limb : Nat},limb_power: {L.pow2(21n) == limb : Nat},limb_room: N.lt(limb,base),
    cap_power: {L.pow2(117n) == cap : Nat},cap_rank: {cap == Nat.mul(limb,Wide.cube(base)) : Nat}}

def product_power(+a: Nat,+b: Nat,+c: Nat,+x: Nat,+y: Nat,sum: {Nat.add(a,b) == c : Nat},left: {L.pow2(a) == x : Nat},right: {L.pow2(b) == y : Nat}) ->
    {L.pow2(c) == Nat.mul(x,y) : Nat}:
  +u = L.pow2(a)
  +v = L.pow2(b)
  +p = Nat.mul(u,v)
  Equal.trans(Nat,L.pow2(c),p,Nat.mul(x,y),Equal.sym(Nat,p,L.pow2(c),Pow.split_power(a,b,c,sum)),
    Equal.trans(Nat,p,Nat.mul(x,v),Nat.mul(x,y),Equal.cong(Nat,Nat,t => Nat.mul(t,v),u,x,left),Equal.cong(Nat,Nat,t => Nat.mul(x,t),v,y,right)))

def limit_room(+limb: Nat,+size: Nat,+base: Nat,eq: {size == limb : Nat},room: N.lt(size,base)) -> N.lt(limb,base):
  %eq : N.lt(_,base)
  room

def capacity_at(+base: Nat,word: {L.pow2(32n) == base : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat}) ->
    {L.pow2(128n) == Wide.capacity(base) : Nat}:
  +raw = Nat.mul(base,Wide.cube(base))
  Equal.trans(Nat,L.pow2(128n),raw,Wide.capacity(base),product_power(32n,96n,128n,base,Wide.cube(base),{==},word,cube),{==})

def rounded_at(+base: Nat,+limb: Nat,cube: {L.pow2(96n) == Wide.cube(base) : Nat},limb_power: {L.pow2(21n) == limb : Nat}) ->
    {L.pow2(117n) == Nat.mul(limb,Wide.cube(base)) : Nat}:
  product_power(21n,96n,117n,limb,Wide.cube(base),{==},limb_power,cube)

def range_at(+base: Nat,+limb: Nat,+word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},+cube: {L.pow2(96n) == Wide.cube(base) : Nat},
    limb_power: {L.pow2(21n) == limb : Nat}) -> Left.Range<base,limb>:
  +square = Equal.trans(Nat,L.pow2(64n),Nat.mul(base,base),Wide.square(base),block,{==})
  Left.Range{word,bp,square,cube,capacity_at(base,word,cube),rounded_at(base,limb,cube,limb_power)}

def cap_at(+base: Nat,+limb: Nat,+cap: Nat,cube: {L.pow2(96n) == Wide.cube(base) : Nat},
    power: {L.pow2(21n) == limb : Nat},limit: {L.pow2(117n) == cap : Nat}) -> {cap == Nat.mul(limb,Wide.cube(base)) : Nat}:
  Equal.trans(Nat,cap,L.pow2(117n),Nat.mul(limb,Wide.cube(base)),Equal.sym(Nat,L.pow2(117n),cap,limit),rounded_at(base,limb,cube,power))

def at(+base: Nat,+radix: Nat,+half: Nat,+limb: Nat,+cap: Nat,
    +word: {L.pow2(32n) == base : Nat},+digit: {L.pow2(16n) == radix : Nat},+square: {Nat.mul(radix,radix) == base : Nat},
    +bp: N.lt(0n,base),rp: N.lt(0n,radix),hp: N.lt(0n,half),twice: {Nat.double(half) == base : Nat},small: N.le(3n,radix),
    limb_cut: {U32.to_nat(2097152) == limb : Nat},+limb_power: {L.pow2(21n) == limb : Nat},+cap_power: {L.pow2(117n) == cap : Nat}) ->
    Layout<base,radix,half,limb,cap>:
  +block = product_power(32n,32n,64n,base,base,{==},word,word)
  +raw_cube = Nat.mul(Wide.square(base),base)
  +cube = Equal.trans(Nat,L.pow2(96n),raw_cube,Wide.cube(base),product_power(64n,32n,96n,Wide.square(base),base,{==},
    Equal.trans(Nat,L.pow2(64n),Nat.mul(base,base),Wide.square(base),block,{==}),word),{==})
  +cap_rank = cap_at(base,limb,cap,cube,limb_power,cap_power)
  +room = limit_room(limb,L.pow2(21n),base,limb_power,Retained.radix_room(21n,32n,base,word,{==}))
  Layout{word,digit,square,block,cube,bp,rp,hp,twice,Add.Radix{digit,word,Equal.sym(Nat,Nat.mul(radix,radix),base,square),small},
    range_at(base,limb,word,bp,block,cube,limb_power),limb_cut,limb_power,room,cap_power,cap_rank}

def half_native(+half: Nat,+base: Nat,half_eq: {L.pow2(31n) == half : Nat},base_eq: {L.pow2(32n) == base : Nat}) -> {Nat.double(half) == base : Nat}:
  Equal.trans(Nat,Nat.double(half),Nat.add(half,half),base,N.double_eq_add(half),Capacity.twice(half,base,half_eq,base_eq))

def native() -> Layout<L.pow2(32n),L.pow2(16n),U32.to_nat(2147483648),L.pow2(21n),L.pow2(117n)>:
  +half = U32.to_nat(2147483648)
  +power = Seed.zero_hi()
  +hp : N.lt(0n,half) = (%Equal.sym(Nat,half,L.pow2(31n),power) : N.lt(0n,_); Field.pow2_pos(31n))
  +small = N.le_of_lt(3n,L.pow2(16n),N.lt_of_lt_of_le(3n,L.pow2(2n),L.pow2(16n),{==},N.le_of_lt(L.pow2(2n),L.pow2(16n),Field.pow2_lt(2n,16n,{==}))))
  at(L.pow2(32n),L.pow2(16n),half,L.pow2(21n),L.pow2(117n),{==},{==},Equal.sym(Nat,L.pow2(32n),Nat.mul(L.pow2(16n),L.pow2(16n)),Big.radix_square(16n,32n,{==})),
    Field.pow2_pos(32n),Field.pow2_pos(16n),hp,half_native(half,L.pow2(32n),Equal.sym(Nat,half,L.pow2(31n),power),{==}),small,
    Constants.upper_word_pow(),{==},{==})
