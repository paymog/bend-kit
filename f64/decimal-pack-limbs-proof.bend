import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-align-proof.bend as Word
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-large-shift-proof.bend as Large
import ./decimal-right-bits-proof.bend as Right
import ./decimal-left-bits-proof.bend as Left
import ./decimal-small-shift-proof.bend as Shift
import ./decimal-quotient-top-proof.bend as Q
import ./round-remainder-proof.bend as Rem
import ./decimal-retained-proof.bend as Retained
import ./decimal-reader-ratio-proof.bend as Ratio
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lt_self(+x: U32) -> {U32.is_lt(x,x) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(x,x),Nat.is_lt(U32.to_nat(x),U32.to_nat(x)),L.u32_is_lt_nat(x,x)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(x),U32.to_nat(x),N.le_refl(U32.to_nat(x)))

def no_carry(+a: U32,+b: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},fit: N.lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),base)) ->
    {F.Limb.add(a,b,0) == F.Limb{U32.add(a,b),0} : F.Limb}:
  +s = U32.add(a,b)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +rank = Word.add_width(a,b,x,y,base,word,{==},{==},fit)
  +no : {U32.is_lt(s,a) == False{} : Bool} =
    (%Equal.sym(Bool,U32.is_lt(s,a),Nat.is_lt(U32.to_nat(s),x),L.u32_is_lt_nat(s,a)) : {_ == False{} : Bool}
     %Equal.sym(Nat,U32.to_nat(s),Nat.add(x,y),rank) : {Nat.is_lt(_,x) == False{} : Bool}
     N.not_lt_of_le(x,Nat.add(x,y),N.le_add_right(x,y)))
  %Equal.sym(U32,U32.add(s,0),s,Pick.zero_add(s,base,word,Large.limb_room(base,s,word))) :
    {F.Limb{_,F.u01(Bool.or(U32.is_lt(s,a),U32.is_lt(_,s)))} == F.Limb{s,0} : F.Limb}
  %Equal.sym(Bool,U32.is_lt(s,a),False{},no) : {F.Limb{s,F.u01(Bool.or(_,U32.is_lt(s,s)))} == F.Limb{s,0} : F.Limb}
  %Equal.sym(Bool,U32.is_lt(s,s),False{},lt_self(s)) : {F.Limb{s,F.u01(Bool.or(False{},_))} == F.Limb{s,0} : F.Limb}
  {==}

def unchanged(+a: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> {F.Limb.add(a,0,0) == F.Limb{a,0} : F.Limb}:
  +bound = Large.limb_room(base,a,word)
  +fits : N.lt(Nat.add(U32.to_nat(a),0n),base) = (%N.add_zero_sym(U32.to_nat(a)) : N.lt(_,base); bound)
  Equal.trans(F.Limb,F.Limb.add(a,0,0),F.Limb{U32.add(a,0),0},F.Limb{a,0},no_carry(a,0,base,word,fits),
    Equal.cong(U32,F.Limb,x => F.Limb{x,0},U32.add(a,0),a,Pick.zero_add(a,base,word,Large.limb_room(base,a,word))))

def insert(+a: U32,+b: U32,+c: U32,+d: U32,+x: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},
    fit: N.lt(Nat.add(U32.to_nat(d),U32.to_nat(x)),base)) ->
    {F.W4.add(F.W4{a,b,c,d},F.W4{0,0,0,x}) == F.W4{a,b,c,U32.add(d,x)} : F.W4}:
  +lo = U32.add(d,x)
  %Equal.sym(F.Limb,F.Limb.add(d,x,0),F.Limb{lo,0},no_carry(d,x,base,word,fit)) :
    {F.W4.add.d(a,b,c,0,0,0,_) == F.W4{a,b,c,lo} : F.W4}
  %Equal.sym(F.Limb,F.Limb.add(c,0,0),F.Limb{c,0},unchanged(c,base,word)) :
    {F.W4.add.c(a,b,0,0,lo,_) == F.W4{a,b,c,lo} : F.W4}
  %Equal.sym(F.Limb,F.Limb.add(b,0,0),F.Limb{b,0},unchanged(b,base,word)) :
    {F.W4.add.b(a,0,lo,c,_) == F.W4{a,b,c,lo} : F.W4}
  %Equal.sym(F.Limb,F.Limb.add(a,0,0),F.Limb{a,0},unchanged(a,base,word)) :
    {F.W4.add.a(lo,c,b,_) == F.W4{a,b,c,lo} : F.W4}
  {==}

def rank_low(+base: Nat,+w: F.W4,+x: U32) -> Nat:
  Nat.add(W.rank(w,base),U32.to_nat(x))

def rank_added(+a: U32,+b: U32,+c: U32,+d: U32,+x: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},
    +fit: N.lt(Nat.add(U32.to_nat(d),U32.to_nat(x)),base)) ->
    {W.rank(F.W4.add(F.W4{a,b,c,d},F.W4{0,0,0,x}),base) == rank_low(base,F.W4{a,b,c,d},x) : Nat}:
  +w : F.W4 = F.W4{a,b,c,d}
  +n = U32.to_nat(d)
  +p = U32.to_nat(x)
  +h = Nat.mul(W.push(base,W.push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),base)
  +lo = U32.add(d,x)
  +out = F.W4.add(w,F.W4{0,0,0,x})
  +rank = Word.add_width(d,x,n,p,base,word,{==},{==},fit)
  %Equal.sym(F.W4,out,F.W4{a,b,c,lo},insert(a,b,c,d,x,base,word,fit)) : {W.rank(_,base) == rank_low(base,w,x) : Nat}
  %Equal.sym(Nat,U32.to_nat(lo),Nat.add(n,p),rank) : {Nat.add(h,_) == rank_low(base,w,x) : Nat}
  Equal.sym(Nat,rank_low(base,w,x),Nat.add(h,Nat.add(n,p)),N.add_assoc(h,n,p))

def zero_high(+a: U32,+k: Nat,+half: Nat,word: {L.pow2(k) == half : Nat},fit: N.lt(U32.to_nat(a),half)) ->
    {Right.high(k,a) == 0n : Nat}:
  +h = Right.high(k,a)
  +l = Right.low(k,a)
  +n = U32.to_nat(a)
  +eq : {W.push(half,h,l) == n : Nat} = (%word : {W.push(_,h,l) == n : Nat}; Right.split_word(k,a))
  Q.prove_zero(Nat.is_eq(h,0n),half,h,l,half,{==},N.le_refl(half),(%Equal.sym(Nat,W.push(half,h,l),n,eq) : N.lt(_,half); fit))

def bottom_shift(+k: Nat,+j: Nat,+d: U32,span: {Nat.add(j,k) == 32n : Nat}) ->
    {U32.to_nat(U32.shln(d,j)) == Nat.mul(Right.low(k,d),L.pow2(j)) : Nat}:
  +a = U32.shrn(0,k)
  +h = Right.high(k,0)
  +p = Nat.mul(Right.low(k,d),L.pow2(j))
  +hr : {h == 0n : Nat} = Equal.trans(Nat,h,U32.to_nat(a),0n,
    Equal.sym(Nat,U32.to_nat(a),h,Field.shrn_high(k,0)),Equal.cong(U32,Nat,U32.to_nat,a,0,Left.shr_zero(k)))
  %Equal.sym(U32,U32.shln(d,j),Right.join(k,j,d,0),Equal.sym(U32,Right.join(k,j,d,0),U32.shln(d,j),Left.join_zero(j,k,d))) :
    {U32.to_nat(_) == p : Nat}
  %N.add_zero(p) : {U32.to_nat(Right.join(k,j,d,0)) == _ : Nat}
  %hr : {U32.to_nat(Right.join(k,j,d,0)) == Nat.add(p,_) : Nat}
  Right.join_rank(k,j,d,0,span)

def add_after_shift_room(+d: U32,+x: U32,+base: Nat,+half: Nat,+k: Nat,+j: Nat,
    span: {Nat.add(j,k) == 32n : Nat},hk: {L.pow2(k) == half : Nat},hj: {L.pow2(j) == half : Nat},
    square: {Nat.mul(half,half) == base : Nat},fit: N.lt(U32.to_nat(x),half)) ->
    N.lt(Nat.add(U32.to_nat(U32.shln(d,j)),U32.to_nat(x)),base):
  +low = Right.low(k,d)
  +more = U32.to_nat(x)
  +small : N.lt(low,half) = (%hk : N.lt(low,_); Field.low_lt(32n,k,Field.word(d)))
  +p = Nat.mul(low,L.pow2(j))
  %Equal.sym(Nat,U32.to_nat(U32.shln(d,j)),p,bottom_shift(k,j,d,span)) : N.lt(Nat.add(_,more),base)
  %square : N.lt(Nat.add(p,more),_)
  %Equal.sym(Nat,L.pow2(j),half,hj) : N.lt(Nat.add(Nat.mul(low,_),more),Nat.mul(half,half))
  Rem.rem_lt(half,low,more,half,small,fit)

def rank_step_at(+base: Nat,+half: Nat,+q: F.W4,+x: U32,shifted: F.W4,
    rank: {W.rank(shifted,base) == Nat.mul(W.rank(q,base),half) : Nat},
    fit: {W.rank(F.W4.add(shifted,F.W4{0,0,0,x}),base) == rank_low(base,shifted,x) : Nat}) ->
    {W.rank(F.W4.add(shifted,F.W4{0,0,0,x}),base) == W.push(half,W.rank(q,base),U32.to_nat(x)) : Nat}:
  %Equal.sym(Nat,W.rank(F.W4.add(shifted,F.W4{0,0,0,x}),base),rank_low(base,shifted,x),fit) :
    {_ == W.push(half,W.rank(q,base),U32.to_nat(x)) : Nat}
  Equal.cong(Nat,Nat,z => Nat.add(z,U32.to_nat(x)),W.rank(shifted,base),Nat.mul(W.rank(q,base),half),rank)

def shifted_bits(+k: U32,+q: F.W4,small: N.lt(U32.to_nat(k),32n),nz: {U32.is_zero(k) == False{} : Bool}) ->
    {F.W4.shl(q,k) == F.W4.shl.bits.go(U32.to_nat(k),U32.to_nat(U32.sub(32,k)),q) : F.W4}:
  +v = F.W4.shl.bits(k,q)
  +w = F.W4.shl.bits.go(U32.to_nat(k),U32.to_nat(U32.sub(32,k)),q)
  Equal.trans(F.W4,F.W4.shl(q,k),v,w,Shift.small_left(k,q,small),
    (%Equal.sym(Bool,U32.is_zero(k),False{},nz) : {F.W4.shl.bits.z(_,k,q) == w : F.W4}; {==}))

def after_shift_at(+a: U32,+b: U32,+c: U32,+d: U32,+x: U32,+k: U32,+base: Nat,+half: Nat,
    +word: {L.pow2(32n) == base : Nat},+power: {L.pow2(U32.to_nat(k)) == half : Nat},
    +inverse: {L.pow2(U32.to_nat(U32.sub(32,k))) == half : Nat},span: {Nat.add(U32.to_nat(k),U32.to_nat(U32.sub(32,k))) == 32n : Nat},
    square: {Nat.mul(half,half) == base : Nat},+small: N.lt(U32.to_nat(k),32n),+nz: {U32.is_zero(k) == False{} : Bool},
    high: N.lt(U32.to_nat(a),half),fit: N.lt(U32.to_nat(x),half)) ->
    {W.rank(F.W4.add(F.W4.shl(F.W4{a,b,c,d},k),F.W4{0,0,0,x}),base) ==
      W.push(half,W.rank(F.W4{a,b,c,d},base),U32.to_nat(x)) : Nat}:
  +q : F.W4 = F.W4{a,b,c,d}
  +u = F.W4.shl(q,k)
  +n = U32.to_nat(k)
  +j = U32.to_nat(U32.sub(32,k))
  +p = Nat.mul(W.rank(q,base),half)
  +new_rank : {W.rank(u,base) == p : Nat} =
    (%power : {W.rank(u,base) == Nat.mul(W.rank(q,base),_) : Nat};
     Shift.nonzero_left(k,base,a,b,c,d,small,nz,word,zero_high(a,j,half,inverse,high)))
  +v = F.W4.shl.bits.go(n,j,q)
  +addition : {W.rank(F.W4.add(v,F.W4{0,0,0,x}),base) == rank_low(base,v,x) : Nat} =
    rank_added(U32.or(U32.shln(a,n),U32.shrn(b,j)),U32.or(U32.shln(b,n),U32.shrn(c,j)),U32.or(U32.shln(c,n),U32.shrn(d,j)),
      U32.shln(d,n),x,base,word,add_after_shift_room(d,x,base,half,j,n,span,inverse,power,square,fit))
  rank_step_at(base,half,q,x,u,new_rank,
    (%Equal.sym(F.W4,u,v,shifted_bits(k,q,small,nz)) : {W.rank(F.W4.add(_,F.W4{0,0,0,x}),base) == rank_low(base,_,x) : Nat}; addition))

def half_width_at(+n: Nat,+k: Nat,+half: Nat,eq: {n == k : Nat},power: {L.pow2(n) == half : Nat}) ->
    {L.pow2(k) == half : Nat}:
  %eq : {L.pow2(_) == half : Nat}
  power

def after_shift(+a: U32,+b: U32,+c: U32,+d: U32,+x: U32,+base: Nat,+half: Nat,
    word: {L.pow2(32n) == base : Nat},+power: {L.pow2(U32.to_nat(16)) == half : Nat},
    square: {Nat.mul(half,half) == base : Nat},high: N.lt(U32.to_nat(a),half),fit: N.lt(U32.to_nat(x),half)) ->
    {W.rank(F.W4.add(F.W4.shl(F.W4{a,b,c,d},16),F.W4{0,0,0,x}),base) ==
      W.push(half,W.rank(F.W4{a,b,c,d},base),U32.to_nat(x)) : Nat}:
  after_shift_at(a,b,c,d,x,16,base,half,word,power,
    half_width_at(U32.to_nat(16),U32.to_nat(U32.sub(32,16)),half,{==},power),{==},square,{==},{==},high,fit)

def cube(+base: Nat) -> Nat:
  Nat.mul(Nat.mul(base,base),base)

def capacity(+base: Nat) -> Nat:
  Nat.mul(base,cube(base))

def next_highroom(+base: Nat,+half: Nat,+tail: Nat,+x: Nat,
    square: {Nat.mul(half,half) == base : Nat},fit: N.lt(W.push(half,tail,x),capacity(base))) ->
    N.lt(tail,Nat.mul(half,cube(base))):
  +next = W.push(half,tail,x)
  +c = capacity(base)
  +room = Nat.mul(half,cube(base))
  +scale = Nat.mul(tail,half)
  +product = Equal.trans(Nat,Nat.mul(room,half),Nat.mul(Nat.mul(half,half),cube(base)),c,
    Retained.scaled_product(half,cube(base),half),Equal.cong(Nat,Nat,n => Nat.mul(n,cube(base)),Nat.mul(half,half),base,square))
  N.lt_of_mul_lt_mul_right(tail,room,half,
    (%Equal.sym(Nat,Nat.mul(room,half),c,product) : N.lt(scale,_); N.lt_of_le_of_lt(scale,next,c,N.le_add_right(scale,x),fit)))

def push_fit(+base: Nat,+half: Nat,+tail: Nat,+x: Nat,pos: N.lt(0n,half),fit: N.lt(W.push(half,tail,x),capacity(base))) ->
    N.lt(tail,capacity(base)):
  +p = Nat.mul(tail,half)
  +n = W.push(half,tail,x)
  +bound : N.le(tail,p) = (%N.mul_one(tail) : N.le(_,p); N.mul_le_mul_left(1n,half,tail,N.succ_le_of_lt(0n,half,pos)))
  N.lt_of_le_of_lt(tail,n,capacity(base),N.le_trans(tail,p,n,bound,N.le_add_right(p,x)),fit)

def append_limb(+base: Nat,+half: Nat,+x: U32,q: F.W4,
    word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},square: {Nat.mul(half,half) == base : Nat},
    lead: Retained.High(half,q),fit: N.lt(U32.to_nat(x),half)) ->
    {W.rank(F.W4.add(F.W4.shl(q,16),F.W4{0,0,0,x}),base) == W.push(half,W.rank(q,base),U32.to_nat(x)) : Nat}:
  match q:
    case F.W4{a,b,c,d}: after_shift(a,b,c,d,x,base,half,word,power,square,lead,fit)

def next_limb(+base: Nat,+half: Nat,+x: U32,+tail: List<&2,U32>,
    word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},+square: {Nat.mul(half,half) == base : Nat},
    limb: N.lt(U32.to_nat(x),half),fit: N.lt(Big.value(half,Con{x,tail}),capacity(base)),
    +prior: {W.rank(F.Big.w4(tail),base) == Big.value(half,tail) : Nat}) ->
    {W.rank(F.Big.w4(Con{x,tail}),base) == Big.value(half,Con{x,tail}) : Nat}:
  +q = F.Big.w4(tail)
  +rank = W.rank(q,base)
  +n = Big.value(half,tail)
  +needed : N.lt(rank,Nat.mul(half,cube(base))) =
    (%Equal.sym(Nat,rank,n,prior) : N.lt(_,Nat.mul(half,cube(base))); next_highroom(base,half,n,U32.to_nat(x),square,fit))
  Equal.trans(Nat,W.rank(F.Big.w4(Con{x,tail}),base),W.push(half,rank,U32.to_nat(x)),Big.value(half,Con{x,tail}),
    append_limb(base,half,x,q,word,power,square,Retained.from_rank(base,half,q,needed),limb),
    Equal.cong(Nat,Nat,y => W.push(half,y,U32.to_nat(x)),rank,n,prior))

def exact(xs: List<&2,U32>,+base: Nat,+half: Nat,+word: {L.pow2(32n) == base : Nat},+power: {L.pow2(U32.to_nat(16)) == half : Nat},
    +square: {Nat.mul(half,half) == base : Nat},+pos: N.lt(0n,half),limbs: Big.limbs(xs,half),+fit: N.lt(Big.value(half,xs),capacity(base))) ->
    {W.rank(F.Big.w4(xs),base) == Big.value(half,xs) : Nat}:
  match xs:
    case Nil{}: Ratio.zero_rank(base)
    case Con{+x,+tail}:
      (limb,rest) = limbs
      next_limb(base,half,x,tail,word,power,square,limb,fit,
        exact(tail,base,half,word,power,square,pos,rest,push_fit(base,half,Big.value(half,tail),U32.to_nat(x),pos,fit)))
