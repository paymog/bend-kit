import Base
import ./f64.bend as F
import ./decimal-bits-proof.bend as Bits
import ./decimal-reader-leading-proof.bend as Head
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-reader-finish-proof.bend as Bound
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type At<-x: Nat,-observed: Maybe<&2,U32>> is Type:
  Unset{rank: {x == 0n : Nat},seen: {observed == None{} : Maybe<&2,U32>}}
  Seen{top: U32,floor: Nat,index: {U32.to_nat(top) == floor : Nat},seen: {observed == Some{top} : Maybe<&2,U32>},
    lower: N.le(L.pow2(floor),x),upper: N.lt(x,L.pow2(1n+floor)),cap: N.lt(floor,128n)}

def zero(+w: U32,test: {U32.is_zero(w) == True{} : Bool}) -> {U32.to_nat(w) == 0n : Nat}:
  N.eq_of_is_eq(U32.to_nat(w),0n,(%L.u32_is_eq_nat(w,0) : {_ == True{} : Bool}; test))

def from_interval(+x: Nat,+observed: Maybe<&2,U32>,+top: U32,+n: Nat,index: {U32.to_nat(top) == n : Nat},
    seen: {observed == Some{top} : Maybe<&2,U32>},cap: N.lt(n,128n),range: N.le(L.pow2(n),x) & N.lt(x,L.pow2(1n+n))) -> At<x,observed>:
  (lo,hi) = range
  Seen{top,n,index,seen,lo,hi,cap}

def with_word(+x: Nat,+observed: Maybe<&2,U32>,+w: U32,+off: Nat,+top_limit: U32,+r: Nat,
    found: {observed == Some{U32.sub(top_limit,F.clz(w))} : Maybe<&2,U32>},+balance: {x == Nat.add(Nat.mul(U32.to_nat(w),L.pow2(off)),r) : Nat},
    r_fit: N.lt(r,L.pow2(off)),ceil: N.le(Nat.add(32n,off),128n),top: Head.At<w,off,top_limit>) -> At<x,observed>:
  Head.At{+g,lo,hi,fit,index} = top
  +n = Nat.add(g,off)
  +idx = Equal.trans(Nat,U32.to_nat(U32.sub(top_limit,F.clz(w))),Nat.add(off,g),n,index,N.add_comm(off,g))
  from_interval(x,observed,U32.sub(top_limit,F.clz(w)),n,idx,found,
    N.lt_of_lt_of_le(n,Nat.add(32n,off),128n,N.add_lt_add_right(g,32n,off,fit),ceil),
    Bits.group_interval(off,g,U32.to_nat(w),r,x,balance,r_fit,lo,hi))

def positive(+base: Nat,+x: Nat,+observed: Maybe<&2,U32>,+w: U32,+off: Nat,+top_limit: U32,+r: Nat,
    word: {L.pow2(32n) == base : Nat},ready: {U32.is_zero(w) == False{} : Bool},end: {Nat.add(off,31n) == U32.to_nat(top_limit) : Nat},
    found: {observed == Some{U32.sub(top_limit,F.clz(w))} : Maybe<&2,U32>},balance: {x == Nat.add(Nat.mul(U32.to_nat(w),L.pow2(off)),r) : Nat},
    r_fit: N.lt(r,L.pow2(off)),ceil: N.le(Nat.add(32n,off),128n)) -> At<x,observed>:
  with_word(x,observed,w,off,top_limit,r,found,balance,r_fit,ceil,Head.word(w,off,top_limit,base,word,end,Head.nz_rank(w,ready)))

def positive_rank(+base: Nat,+x: Nat,+observed: Maybe<&2,U32>,+w: U32,+off: Nat,+top_limit: U32,+r: Nat,+stride: Nat,
    word: {L.pow2(32n) == base : Nat},+power: {L.pow2(off) == stride : Nat},ready: {U32.is_zero(w) == False{} : Bool},
    end: {Nat.add(off,31n) == U32.to_nat(top_limit) : Nat},found: {observed == Some{U32.sub(top_limit,F.clz(w))} : Maybe<&2,U32>},
    balance: {x == Nat.add(Nat.mul(U32.to_nat(w),stride),r) : Nat},r_fit: N.lt(r,stride),ceil: N.le(Nat.add(32n,off),128n)) -> At<x,observed>:
  +eq = Equal.sym(Nat,L.pow2(off),stride,power)
  positive(base,x,observed,w,off,top_limit,r,word,ready,end,found,
    (%eq : {x == Nat.add(Nat.mul(U32.to_nat(w),_),r) : Nat}; balance),
    (%eq : N.lt(r,_); r_fit),ceil)

def shift_rank(+x: Nat,+y: Nat,+from: Maybe<&2,U32>,+to: Maybe<&2,U32>,rank: {x == y : Nat},obs: {from == to : Maybe<&2,U32>},
    proof: At<y,to>) -> At<x,from>:
  %Equal.sym(Nat,x,y,rank) : At<_,from>
  %Equal.sym(Maybe<&2,U32>,from,to,obs) : At<y,_>
  proof

def high_0(guard: Bool,+base: Nat,+w: U32,+test: {U32.is_zero(w) == guard : Bool},word: {L.pow2(32n) == base : Nat}) ->
    At<U32.to_nat(w),F.W4.msb.d(guard,w)>:
  match guard:
    case True{}: Unset{zero(w,test),{==}}
    case False{}:
      +v = U32.to_nat(w)
      positive(base,v,F.W4.msb.d(False{},w),w,0n,31,0n,word,test,{==},{==},
        Equal.sym(Nat,Nat.add(Nat.mul(v,1n),0n),v,
          Equal.trans(Nat,Nat.add(Nat.mul(v,1n),0n),Nat.mul(v,1n),v,N.add_zero(Nat.mul(v,1n)),N.mul_one(v))),{==},{==})

def high_1(guard: Bool,+base: Nat,+w: U32,+d: U32,+test: {U32.is_zero(w) == guard : Bool},+word: {L.pow2(32n) == base : Nat}) ->
    At<W.push(base,U32.to_nat(w),U32.to_nat(d)),F.W4.msb.c(guard,w,d)>:
  match guard:
    case True{}:
      +v = U32.to_nat(d)
      shift_rank(W.push(base,U32.to_nat(w),v),v,F.W4.msb.c(True{},w,d),F.W4.msb.d(U32.is_zero(d),d),
        (%Equal.sym(Nat,U32.to_nat(w),0n,zero(w,test)) : {W.push(base,_,v) == v : Nat}; Whole.leading_zero(base,v)),{==},
        high_0(U32.is_zero(d),base,d,{==},word))
    case False{}:
      +v = U32.to_nat(d)
      positive_rank(base,W.push(base,U32.to_nat(w),v),F.W4.msb.c(False{},w,d),w,32n,63,v,base,word,word,test,{==},{==},
        {==},Bound.limb_bound(base,d,word),{==})

def high_2(guard: Bool,+base: Nat,+w: U32,+c: U32,+d: U32,+test: {U32.is_zero(w) == guard : Bool},+word: {L.pow2(32n) == base : Nat},
    +square: {L.pow2(64n) == Nat.mul(base,base) : Nat}) ->
    At<W.push(base,W.push(base,U32.to_nat(w),U32.to_nat(c)),U32.to_nat(d)),F.W4.msb.b(guard,w,c,d)>:
  match guard:
    case True{}:
      +v = W.push(base,U32.to_nat(c),U32.to_nat(d))
      +a = W.push(base,U32.to_nat(w),U32.to_nat(c))
      +b : {a == U32.to_nat(c) : Nat} = (%Equal.sym(Nat,U32.to_nat(w),0n,zero(w,test)) : {W.push(base,_,U32.to_nat(c)) == U32.to_nat(c) : Nat}; Whole.leading_zero(base,U32.to_nat(c)))
      shift_rank(W.push(base,a,U32.to_nat(d)),v,F.W4.msb.b(True{},w,c,d),F.W4.msb.c(U32.is_zero(c),c,d),
        Equal.cong(Nat,Nat,x => W.push(base,x,U32.to_nat(d)),a,U32.to_nat(c),b),{==},high_1(U32.is_zero(c),base,c,d,{==},word))
    case False{}:
      +n = U32.to_nat(w)
      +v = W.push(base,U32.to_nat(c),U32.to_nat(d))
      +full = W.push(base,W.push(base,n,U32.to_nat(c)),U32.to_nat(d))
      positive_rank(base,full,F.W4.msb.b(False{},w,c,d),w,64n,95,v,Nat.mul(base,base),word,square,test,{==},{==},
        Whole.group_two(base,n,U32.to_nat(c),U32.to_nat(d)),Large.push_room(base,c,d,word),{==})

def high_3(guard: Bool,+base: Nat,+w: U32,+b: U32,+c: U32,+d: U32,+test: {U32.is_zero(w) == guard : Bool},+word: {L.pow2(32n) == base : Nat},
    +square: {L.pow2(64n) == Nat.mul(base,base) : Nat},+cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat}) ->
    At<W.rank(F.W4{w,b,c,d},base),F.W4.msb.a(guard,w,b,c,d)>:
  match guard:
    case True{}:
      +v = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
      +p = W.push(base,U32.to_nat(w),U32.to_nat(b))
      +q : {p == U32.to_nat(b) : Nat} = (%Equal.sym(Nat,U32.to_nat(w),0n,zero(w,test)) : {W.push(base,_,U32.to_nat(b)) == U32.to_nat(b) : Nat}; Whole.leading_zero(base,U32.to_nat(b)))
      shift_rank(W.rank(F.W4{w,b,c,d},base),v,F.W4.msb.a(True{},w,b,c,d),F.W4.msb.b(U32.is_zero(b),b,c,d),
        Equal.cong(Nat,Nat,x => W.push(base,W.push(base,x,U32.to_nat(c)),U32.to_nat(d)),p,U32.to_nat(b),q),{==},high_2(U32.is_zero(b),base,b,c,d,{==},word,square))
    case False{}:
      +v = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
      +n = U32.to_nat(w)
      +full = W.rank(F.W4{w,b,c,d},base)
      +radix2 = Nat.mul(base,base)
      +radix3 = Nat.mul(radix2,base)
      +d_fit = Bound.limb_bound(base,d,word)
      +bound = Rem.rem_lt(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d),radix2,Large.push_room(base,b,c,word),d_fit)
      positive_rank(base,full,F.W4.msb.a(False{},w,b,c,d),w,96n,127,v,radix3,word,cube,test,{==},{==},
        Large.group_three(base,n,U32.to_nat(b),U32.to_nat(c),U32.to_nat(d)),bound,{==})

def exact(+base: Nat,w: F.W4,+word: {L.pow2(32n) == base : Nat},+square: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat}) -> At<W.rank(w,base),F.W4.msb(w)>:
  match w:
    case F.W4{+a,+b,+c,+d}: high_3(U32.is_zero(a),base,a,b,c,d,{==},word,square,cube)
