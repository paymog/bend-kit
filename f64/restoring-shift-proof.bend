import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-left-proof.bend as Left
import ./decimal-small-shift-proof.bend as Small
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-printer-fields-proof.bend as Fields
import ./div-input-proof.bend as Index
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def embed(w: F.W2) -> F.W4:
  match w:
    case F.W2{h,l}: F.W4{0,0,h,l}

def low(w: F.W4) -> F.W2:
  match w:
    case F.W4{a,b,h,l}: F.W2{h,l}

def rank_embed(+base: Nat,w: F.W2) -> {Q.rank(embed(w),base) == W.rank(base,w) : Nat}:
  match w:
    case F.W2{h,l}: Whole.rank2(base,h,l)

def shln_zero(n: Nat) -> {U32.shln(0,n) == 0 : U32}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(U32,U32,U32.shl,U32.shln(0,p),0,shln_zero(p))

def shrn_zero(n: Nat) -> {U32.shrn(0,n) == 0 : U32}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(U32,U32,U32.shr,U32.shrn(0,p),0,shrn_zero(p))

def small_at(z: Bool,+k: U32,+a: U32,+b: U32) ->
    {low(F.W4.shl.bits.z(z,k,F.W4{0,0,a,b})) == F.W2.shl.small(z,k,a,b) : F.W2}:
  match z:
    case True{}: {==}
    case False{}: {==}

def big_at(z: Bool,+j: U32,+a: U32,+b: U32,flag: {U32.is_zero(j) == z : Bool}) ->
    {low(F.W4.shl.bits.z(z,j,F.W4{0,a,b,0})) == F.W2{U32.shln(b,U32.to_nat(j)),0} : F.W2}:
  match z:
    case True{}:
      %Equal.sym(U32,j,0,Left.zero_word(j,flag)) : {F.W2{b,0} == F.W2{U32.shln(b,U32.to_nat(_)),0} : F.W2}
      {==}
    case False{}:
      +k = U32.to_nat(j)
      +c = U32.to_nat(U32.sub(32,j))
      %Equal.sym(U32,U32.shln(0,k),0,shln_zero(k)) : {F.W2{U32.or(U32.shln(b,k),U32.shrn(0,c)),_} == F.W2{U32.shln(b,k),0} : F.W2}
      %Equal.sym(U32,U32.shrn(0,c),0,shrn_zero(c)) : {F.W2{U32.or(U32.shln(b,k),_),0} == F.W2{U32.shln(b,k),0} : F.W2}
      Equal.cong(U32,F.W2,v => F.W2{v,0},U32.or(U32.shln(b,k),0),U32.shln(b,k),Fields.zero_or(U32.shln(b,k)))

def relation_at(big: Bool,+k: U32,+a: U32,+b: U32,flag: {U32.is_ge(k,32) == big : Bool},
    +small: N.lt(U32.to_nat(k),64n),+cmp: {Nat.is_le(32n,U32.to_nat(k)) == big : Bool}) ->
    {low(F.W4.shl(F.W4{0,0,a,b},k)) == F.W2.shl.big(big,k,F.W2{a,b}) : F.W2}:
  match big:
    case False{}:
      %Equal.sym(F.W4,F.W4.shl(F.W4{0,0,a,b},k),F.W4.shl.bits(k,F.W4{0,0,a,b}),
        Small.small_left(k,F.W4{0,0,a,b},N.lt_of_not_le(32n,U32.to_nat(k),cmp))) :
        {low(_) == F.W2.shl.big(False{},k,F.W2{a,b}) : F.W2}
      small_at(U32.is_zero(k),k,a,b)
    case True{}:
      +v = U32.to_nat(k)
      +j = Nat.sub(v,32n)
      +s = U32.sub(k,32)
      +u = U32.and(k,31)
      +less : N.lt(j,32n) = N.lt_of_add_lt_add_right(j,32n,32n,
        (%Equal.sym(Nat,Nat.add(j,32n),v,N.sub_add_cancel(v,32n,cmp)) : N.lt(_,64n); small))
      +ledger : {Nat.add(Nat.mul(1n,32n),j) == v : Nat} =
        Equal.trans(Nat,Nat.add(Nat.mul(1n,32n),j),Nat.add(j,32n),v,N.add_comm(32n,j),N.sub_add_cancel(v,32n,cmp))
      +same = L.u32_to_nat_inj(u,s,Equal.trans(Nat,U32.to_nat(u),j,U32.to_nat(s),Left.masked(k,1n,j,less,ledger),
        Equal.sym(Nat,U32.to_nat(s),j,Index.subtract_rank(k,32,v,32n,{==},{==},cmp))))
      +w : F.W4 = F.W4{0,0,a,b}
      +move = Left.one_limb(k,w,j,less,ledger,N.lt_trans(v,64n,128n,small,{==}))
      %Equal.sym(F.W4,F.W4.shl(w,k),F.W4.shl.bits(u,F.W4.slide1(w)),move) : {low(_) == F.W2{U32.shln(b,U32.to_nat(s)),0} : F.W2}
      %same : {low(F.W4.shl.bits(u,F.W4{0,a,b,0})) == F.W2{U32.shln(b,U32.to_nat(_)),0} : F.W2}
      big_at(U32.is_zero(u),u,a,b,{==})

def relation(+k: U32,w: F.W2,within: N.lt(U32.to_nat(k),64n)) -> {low(F.W4.shl(embed(w),k)) == F.W2.shl(w,k) : F.W2}:
  match w:
    case F.W2{+a,+b}:
      relation_at(U32.is_ge(k,32),k,a,b,{==},within,Equal.sym(Bool,U32.is_ge(k,32),Nat.is_le(32n,U32.to_nat(k)),L.u32_ge_le(k,32)))

def under_capacity(+base: Nat,+pos: N.lt(0n,base)) -> N.le(Nat.mul(base,base),Wide.capacity(base)):
  +s = Nat.mul(base,base)
  %Equal.sym(Nat,Wide.capacity(base),Nat.mul(s,s),Wide.capacity_at(base)) : N.le(s,_)
  %N.one_mul(s) : N.le(_,Nat.mul(s,s))
  N.mul_le_mul_right(1n,s,s,N.succ_le_of_lt(0n,s,Grid.mul_pos(base,base,pos,pos)))

def fit_low(+base: Nat,w: F.W4,+x: Nat,+word: {L.pow2(32n) == base : Nat},
    fit: N.lt(x,Nat.mul(base,base)),eq: {Q.rank(w,base) == x : Nat}) -> {W.rank(base,low(w)) == x : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +hi = W.rank(base,F.W2{a,b})
      +lo = W.rank(base,F.W2{c,d})
      +span = Nat.mul(base,base)
      +wp = Q.rank(F.W4{a,b,c,d},base)
      +sum = Equal.trans(Nat,Nat.add(Nat.mul(hi,span),lo),wp,x,Equal.sym(Nat,wp,Nat.add(Nat.mul(hi,span),lo),Whole.group_two(base,hi,U32.to_nat(c),U32.to_nat(d))),eq)
      Equal.trans(Nat,lo,Nat.mod(x,span),x,L.mod_unique(hi,lo,x,span,Large.push_room(base,c,d,word),sum),
        Equal.sym(Nat,x,Nat.mod(x,span),L.mod_unique(0n,x,x,span,fit,{==})))

def exact(+base: Nat,+k: U32,+w: F.W2,+word: {L.pow2(32n) == base : Nat},+pos: N.lt(0n,base),
    +two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    +within: N.lt(U32.to_nat(k),64n),+fit: N.lt(Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(k))),Wide.square(base))) ->
    {W.rank(base,F.W2.shl(w,k)) == Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(k))) : Nat}:
  +s = Wide.square(base)
  +v = W.rank(base,w)
  +wide = embed(w)
  +factor = L.pow2(U32.to_nat(k))
  +a = Nat.mul(Q.rank(wide,base),factor)
  +x = Nat.mul(v,factor)
  +out = F.W4.shl(wide,k)
  +value = rank_embed(base,w)
  +wide_fit : N.lt(a,Wide.capacity(base)) =
    (%Equal.sym(Nat,Q.rank(wide,base),v,value) : N.lt(Nat.mul(_,factor),Wide.capacity(base));
     N.lt_of_lt_of_le(x,s,Wide.capacity(base),fit,under_capacity(base,pos)))
  +eq = Equal.trans(Nat,Q.rank(out,base),a,x,Wide.exact(base,k,wide,word,N.lt_trans(U32.to_nat(k),64n,128n,within,{==}),pos,two,three,wide_fit),
    Equal.cong(Nat,Nat,z => Nat.mul(z,factor),Q.rank(wide,base),v,value))
  %relation(k,w,within) : {W.rank(base,_) == x : Nat}
  fit_low(base,out,x,word,fit,eq)
