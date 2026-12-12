import Base
import ./decimal-fast-capacity-proof.bend as Capacity
import ./decimal-cache-edge-proof.bend as Cache
import ./decimal-cache-seed-proof.bend as CacheSeed
import ./decimal-fix-proof.bend as Fix
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-normalize-proof.bend as Norm
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-round-cell-proof.bend as Round
import ./decimal-reader-target-radix-proof.bend as Grid
import ./decimal-reader-window-proof.bend as Window
import ./decimal-reader-positive-native-proof.bend as Positive
import ./decimal-sub-proof.bend as Sub
import ./decimal-add-proof.bend as Add
import ./decimal-limb-proof.bend as Big
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-estimate-slope-proof.bend as Word
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power_product(+x: Nat,+y: Nat,+z: Nat,+a: Nat,+b: Nat,
    ex: {L.pow2(x) == a : Nat},ey: {L.pow2(y) == b : Nat},ez: {Nat.add(x,y) == z : Nat}) -> {L.pow2(z) == Nat.mul(a,b) : Nat}:
  %ex : {L.pow2(z) == Nat.mul(_,b) : Nat}
  %ey : {L.pow2(z) == Nat.mul(L.pow2(x),_) : Nat}
  %ez : {L.pow2(_) == Nat.mul(L.pow2(x),L.pow2(y)) : Nat}
  Field.pow2_add(x,y)

def blocks(+base: Nat,+n: Nat,+k: Nat,rank: {L.pow2(16n) == base : Nat},count: {Nat.mul(n,16n) == k : Nat}) ->
    {Nat.pow(base,n) == L.pow2(k) : Nat}:
  %rank : {Nat.pow(_,n) == L.pow2(k) : Nat}
  %count : {Nat.pow(L.pow2(16n),n) == L.pow2(_) : Nat}
  Big.block_power(n,16n)

def natural_room(+cap: Nat,+w: U32,+n: Nat,word: {L.pow2(32n) == cap : Nat},rank: {U32.to_nat(w) == n : Nat}) -> N.lt(n,cap):
  %word : N.lt(n,_)
  %rank : N.lt(_,L.pow2(32n))
  L.u32_to_nat_lt(w)

def word_le(+a: U32,+b: U32,p: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  Equal.trans(Bool,Cmp.is_le(Nat.cmp(U32.to_nat(a),U32.to_nat(b))),U32.is_le(a,b),True{},
    Equal.cong(Cmp,Bool,Cmp.is_le,Nat.cmp(U32.to_nat(a),U32.to_nat(b)),U32.cmp(a,b),
      Equal.sym(Cmp,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b))),p)
def nat_le_at(+a: U32,+b: U32,+x: Nat,+y: Nat,ax: {U32.to_nat(a) == x : Nat},by: {U32.to_nat(b) == y : Nat},
    proof: {U32.is_le(a,b) == True{} : Bool}) -> N.le(x,y):
  %ax : N.le(_,y)
  %by : N.le(U32.to_nat(a),_)
  word_le(a,b,proof)
def nat_lt_at(+a: U32,+b: U32,+x: Nat,+y: Nat,ax: {U32.to_nat(a) == x : Nat},by: {U32.to_nat(b) == y : Nat},
    proof: {U32.is_lt(a,b) == True{} : Bool}) -> N.lt(x,y):
  %ax : N.lt(_,y)
  %by : N.lt(U32.to_nat(a),_)
  Equal.trans(Bool,Cmp.is_lt(Nat.cmp(U32.to_nat(a),U32.to_nat(b))),U32.is_lt(a,b),True{},
    Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(U32.to_nat(a),U32.to_nat(b)),U32.cmp(a,b),
      Equal.sym(Cmp,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b))),proof)

def word_power(+n: U32,+k: Nat,+base: Nat,rank: {U32.to_nat(n) == k : Nat},power: {L.pow2(k) == base : Nat}) -> {L.pow2(U32.to_nat(n)) == base : Nat}:
  Equal.trans(Nat,L.pow2(U32.to_nat(n)),L.pow2(k),base,Equal.cong(Nat,Nat,L.pow2,U32.to_nat(n),k,rank),power)

type ReaderConfig<-base: Nat,-cap: Nat,-half: Nat,-lim: Nat,-bias: Nat> is Data:
  ReaderConfig{normal: Norm.Constants<cap,half,lim>,grid: Grid.Radix<base,cap,half,lim>,negative: Window.Radix<base,cap,half>,
    positive: Positive.Radix<cap,base>,fix: Fix.Radix<base,cap>,table: Cache.Radix<base,cap>,fast: Add.Radix<base,cap>,
    full: {L.pow2(64n) == Wide.square(cap) : Nat},cube: {L.pow2(96n) == Wide.cube(cap) : Nat},
    room: N.lt(6569n,cap),word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},five: N.le(5n,base),
    bp: N.lt(0n,base),cp: N.lt(0n,cap)}

def derived(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,
    +radix: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +half_power: {L.pow2(31n) == half : Nat},half_lit: {U32.to_nat(2147483648) == half : Nat},
    +limit: {L.pow2(21n) == lim : Nat},+limit_word: {L.pow2(U32.to_nat(21)) == lim : Nat},+lim_rank: {U32.to_nat(2097152) == lim : Nat},
    +bp: N.lt(0n,base),+cp: N.lt(0n,cap),hp: N.lt(0n,half),+ten: N.le(10n,base),
    sub: Sub.Radix<base,cap>,+room: N.lt(6569n,cap)) -> ReaderConfig<base,cap,half,lim,bias>:
  +full = Norm.power_at(64n,Nat.mul(cap,cap),Wide.square(cap),Capacity.full(cap,word),{==})
  +cube = Norm.power_at(96n,Nat.mul(Wide.square(cap),cap),Wide.cube(cap),power_product(64n,32n,96n,Wide.square(cap),cap,full,word,{==}),{==})
  +max = Norm.power_at(128n,Nat.mul(cap,Wide.cube(cap)),Wide.capacity(cap),power_product(32n,96n,128n,cap,Wide.cube(cap),word,cube,{==}),{==})
  +limit_max = power_product(21n,96n,117n,lim,Wide.cube(cap),limit,cube,{==})
  +lim_fit : N.lt(lim,cap) = (%limit : N.lt(_,cap); %word : N.lt(L.pow2(21n),_); Field.pow2_lt(21n,32n,{==}))
  +space = N.lt_of_le_of_lt(6142n,6569n,cap,nat_le_at(6142,6569,6142n,6569n,{==},{==},{==}),room)
  +carry = power_product(21n,32n,53n,lim,cap,limit,word,{==})
  +five = N.le_trans(5n,10n,base,{==},ten)
  +twice = Capacity.twice(half,cap,half_power,word)
  +double = Equal.trans(Nat,Nat.double(half),Nat.add(half,half),cap,N.double_eq_add(half),twice)
  +span = Capacity.half_full(cap,half,word,half_power)
  +fix : Fix.Radix<base,cap> = Fix.Radix{radix,word,square,ten,bp}
  +table : Cache.Radix<base,cap> = Cache.Radix{radix,word,square,bp}
  +add : Add.Radix<base,cap> = Add.Radix{radix,word,square,N.le_trans(3n,10n,base,{==},ten)}
  ReaderConfig{Norm.Config{Normal.Constants{word,double,Round.Half{half_lit},span,lim_rank,limit_word,lim_fit},cp,hp,space,full,cube,max,limit_max},
    Grid.Radix{word,radix,Equal.sym(Nat,cap,Nat.mul(base,base),square),bp,cp,double,limit,lim_rank,space,
      Equal.trans(Nat,Nat.mul(lim,cap),L.pow2(53n),Nat.double(L.pow2(52n)),Equal.sym(Nat,L.pow2(53n),Nat.mul(lim,cap),carry),
        Equal.sym(Nat,Nat.double(L.pow2(52n)),L.pow2(53n),Packed.power_double(52n)))},
    Window.Radix{sub,square,half_power},
    Positive.Words{word,word_power(16,16n,base,{==},radix),radix,Equal.sym(Nat,cap,Nat.mul(base,base),square),bp,blocks(base,7n,112n,radix,{==})},
    fix,table,add,full,cube,room,word,radix,five,bp,cp}

def native(+base: Nat,+cap: Nat,+bias: Nat,+digit: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},
    square: {cap == Nat.mul(base,base) : Nat},bp: N.lt(0n,base),cp: N.lt(0n,cap),hp: N.lt(0n,U32.to_nat(2147483648)),
    ten: N.le(10n,base),sub: Sub.Radix<base,cap>) -> ReaderConfig<base,cap,U32.to_nat(2147483648),L.pow2(21n),bias>:
  derived(base,cap,U32.to_nat(2147483648),L.pow2(21n),bias,digit,word,square,Equal.sym(Nat,U32.to_nat(2147483648),L.pow2(31n),CacheSeed.zero_hi()),{==},
    {==},word_power(21,21n,L.pow2(21n),{==},{==}),Word.shifted(21n,2097152,{==},{==}),bp,cp,hp,ten,sub,natural_room(cap,6569,6569n,word,{==}))
