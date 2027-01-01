import Base
import ./f64.bend as F
import ./decimal-bits-proof.bend as Bits
import ./decimal-order-proof.bend as Canon
import ./decimal-reader-left-proof.bend as Left
import ./decimal-small-shift-proof.bend as Small
import ./decimal-norm-route-proof.bend as Route
import ./round-normal-proof.bend as Normal
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset_fit(+base: Nat,+offset: U32,+w: U32,+g: Nat,offset_lo: N.le(31n,U32.to_nat(offset)),offset_hi: N.lt(U32.to_nat(offset),116n),
    word: {L.pow2(32n) == base : Nat},room: N.lt(31n,base),+fit: N.lt(g,32n),lo: N.le(L.pow2(g),U32.to_nat(w)),hi: N.lt(U32.to_nat(w),L.pow2(1n+g))) ->
    {U32.is_lt(U32.sub(offset,F.clz(w)),116) == True{} : Bool}:
  +o = U32.to_nat(offset)
  +gap = Nat.sub(31n,g)
  +g_ok = N.le_of_lt_succ(g,31n,fit)
  +split = N.sub_add_cancel(31n,g,g_ok)
  +g_small : N.le(gap,31n) = (%split : N.le(gap,_); N.le_add_right(gap,g))
  +e = Bits.clz_at(w,g,gap,base,word,split,N.lt_of_le_of_lt(gap,31n,base,g_small,room),lo,hi)
  +can : N.le(U32.to_nat(F.clz(w)),o) = (%Equal.sym(Nat,U32.to_nat(F.clz(w)),gap,e) : N.le(_,o); N.le_trans(gap,31n,o,g_small,offset_lo))
  +diff = U32.to_nat(U32.sub(offset,F.clz(w)))
  +sum = N.sub_add_cancel(o,U32.to_nat(F.clz(w)),can)
  +delta : N.le(diff,o) =
    (%Equal.sym(Nat,diff,Nat.sub(o,U32.to_nat(F.clz(w))),L.u32_sub_nat(offset,F.clz(w),can)) : N.le(_,o)
     %sum : N.le(Nat.sub(o,U32.to_nat(F.clz(w))),_)
     N.le_add_right(Nat.sub(o,U32.to_nat(F.clz(w))),U32.to_nat(F.clz(w))))
  Small.word_lt(U32.sub(offset,F.clz(w)),116,116n,{==},N.lt_of_le_of_lt(diff,o,116n,delta,offset_hi))

def offset_band(+base: Nat,+offset: U32,+w: U32,offset_lo: N.le(31n,U32.to_nat(offset)),offset_hi: N.lt(U32.to_nat(offset),116n),
    word: {L.pow2(32n) == base : Nat},room: N.lt(31n,base),band: Bits.Band<U32.to_nat(w),32n>) ->
    {U32.is_lt(U32.sub(offset,F.clz(w)),116) == True{} : Bool}:
  Bits.Band{g,lo,hi,fit} = band
  offset_fit(base,offset,w,g,offset_lo,offset_hi,word,room,fit,lo,hi)

def offset(+base: Nat,+o: U32,+w: U32,lo: N.le(31n,U32.to_nat(o)),hi: N.lt(U32.to_nat(o),116n),+word: {L.pow2(32n) == base : Nat},
    nz: {U32.is_zero(w) == False{} : Bool}) -> {U32.is_lt(U32.sub(o,F.clz(w)),116) == True{} : Bool}:
  +x = U32.to_nat(w)
  +pos = Canon.nonzero(x,(%L.u32_is_eq_nat(w,0) : {_ == False{} : Bool}; nz))
  +room : N.lt(31n,base) = (%word : N.lt(31n,_); L.u32_to_nat_lt(31))
  offset_band(base,o,w,lo,hi,word,room,Bits.band(32n,x,pos,L.u32_to_nat_lt(w)))

def no_gt(c: Cmp,less: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Equal.sym(Bool,False{},True{},less)

def positive_floor(+s: U32,+sticky: Bool,+w: F.W4,+top: U32,+lt: {U32.is_lt(top,116) == True{} : Bool}) ->
    {F.norm.top(Some{top},s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}:
  +need = U32.sub(116,top)
  +t = U32.to_nat(top)
  +small : N.lt(t,116n) = (%L.u32_is_lt_nat(top,116) : {_ == True{} : Bool}; lt)
  +pos : N.lt(0n,U32.to_nat(need)) =
    (%Equal.sym(Nat,U32.to_nat(need),Nat.sub(116n,t),L.u32_sub_nat(116,top,N.le_of_lt(t,116n,small))) : N.lt(0n,_);
     N.sub_pos_of_lt(t,116n,small))
  +not_fit : {U32.is_le(need,0) == False{} : Bool} =
    (%Equal.sym(Bool,U32.is_le(need,0),Nat.is_le(U32.to_nat(need),0n),L.u32_is_le_nat(need,0)) : {_ == False{} : Bool};
     N.not_le_of_lt(0n,U32.to_nat(need),pos))
  %Equal.sym(Bool,U32.is_gt(top,116),False{},no_gt(U32.cmp(top,116),lt)) :
    {F.norm.hi(_,top,s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}
  %Equal.sym(Bool,U32.is_lt(top,116),True{},lt) : {F.norm.lo(_,top,s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}
  %Equal.sym(Bool,U32.is_le(need,0),False{},not_fit) :
    {F.norm.left.fit(_,need,0,s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}
  {==}

type Head<-w: F.W4> is Data:
  NoBits{form: {w == F.W4{0,0,0,0} : F.W4}}
  Low{top: U32,bit: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},nz: {F.W4.nz(w) == True{} : Bool},
    fits: {U32.is_lt(top,116) == True{} : Bool}}

def last(z: Bool,+base: Nat,+d: U32,word: {L.pow2(32n) == base : Nat},+test: {U32.is_zero(d) == z : Bool}) ->
    Head<F.W4{0,0,0,d}>:
  match z:
    case True{}: NoBits{Equal.cong(U32,F.W4,v => F.W4{0,0,0,v},d,0,Left.zero_word(d,test))}
    case False{}:
      Low{U32.sub(31,F.clz(d)),
        (%Equal.sym(Bool,U32.is_zero(d),False{},test) : {F.W4.msb.d(_,d) == Some{U32.sub(31,F.clz(d))} : Maybe<&2,U32>}; {==}),
        (%Equal.sym(Bool,U32.is_zero(d),False{},test) : {Bool.not(Bool.and(True{},Bool.and(True{},_))) == True{} : Bool}; {==}),
        offset(base,31,d,{==},{==},word,test)}

def third(z: Bool,+base: Nat,+c: U32,+d: U32,word: {L.pow2(32n) == base : Nat},+test: {U32.is_zero(c) == z : Bool}) ->
    Head<F.W4{0,0,c,d}>:
  match z:
    case True{}:
      %Equal.sym(U32,c,0,Left.zero_word(c,test)) : Head<F.W4{0,0,_,d}>
      last(U32.is_zero(d),base,d,word,{==})
    case False{}:
      Low{U32.sub(63,F.clz(c)),
        (%Equal.sym(Bool,U32.is_zero(c),False{},test) : {F.W4.msb.c(_,c,d) == Some{U32.sub(63,F.clz(c))} : Maybe<&2,U32>}; {==}),
        (%Equal.sym(Bool,U32.is_zero(c),False{},test) : {Bool.not(Bool.and(True{},Bool.and(_,U32.is_zero(d)))) == True{} : Bool}; {==}),
        offset(base,63,c,{==},{==},word,test)}

def second(z: Bool,+base: Nat,+b: U32,+c: U32,+d: U32,word: {L.pow2(32n) == base : Nat},+test: {U32.is_zero(b) == z : Bool}) ->
    Head<F.W4{0,b,c,d}>:
  match z:
    case True{}:
      %Equal.sym(U32,b,0,Left.zero_word(b,test)) : Head<F.W4{0,_,c,d}>
      third(U32.is_zero(c),base,c,d,word,{==})
    case False{}:
      Low{U32.sub(95,F.clz(b)),
        (%Equal.sym(Bool,U32.is_zero(b),False{},test) : {F.W4.msb.b(_,b,c,d) == Some{U32.sub(95,F.clz(b))} : Maybe<&2,U32>}; {==}),
        Route.nz_b(b,c,d,test),offset(base,95,b,{==},{==},word,test)}

def zero_round(+s: U32,sticky: Bool) ->
    {F.F64.zero.sign(s) == F.round.go(s,4097,F.W4{0,0,0,0},sticky) : F.F64}:
  match sticky:
    case True{}: {==}
    case False{}: {==}

def normalize(+s: U32,+w: F.W4,+sticky: Bool,head: Head<w>) ->
    {F.norm.go(F.Norm{s,4097,w,sticky}) == F.round.go(s,4097,w,sticky) : F.F64}:
  match head:
    case NoBits{form}:
      %Equal.sym(F.W4,w,F.W4{0,0,0,0},form) : {F.norm.go(F.Norm{s,4097,_,sticky}) == F.round.go(s,4097,_,sticky) : F.F64}
      zero_round(s,sticky)
    case Low{+top,bit,nz,fits}:
      %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}
      %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},bit) : {F.norm.top(_,s,4097,w,sticky) == F.round.go(s,4097,w,sticky) : F.F64}
      positive_floor(s,sticky,w,top,fits)

def low_word(+base: Nat,+s: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,word: {L.pow2(32n) == base : Nat}) ->
    {F.norm.go(F.Norm{s,4097,F.W4{0,b,c,d},sticky}) == F.round.go(s,4097,F.W4{0,b,c,d},sticky) : F.F64}:
  normalize(s,F.W4{0,b,c,d},sticky,second(U32.is_zero(b),base,b,c,d,word,{==}))
