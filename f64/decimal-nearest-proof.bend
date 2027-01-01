import Base
import ./f64.bend as F
import ./round-remainder-proof.bend as Rem
import ./round-even-proof.bend as Even
import ./round-increment-proof.bend as Inc
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank(+base: Nat,w: F.W2) -> Nat:
  match w:
    case F.W2{a,b}: Rem.value(base,U32.to_nat(a),U32.to_nat(b))

def inc_at(+a: U32,+b: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},room: N.lt(1n+U32.to_nat(a),base)) ->
    {Inc.decode(base,F.W2.inc(F.W2{a,b})) == 1n+Inc.decode(base,F.W2{a,b}) : Nat}:
  %word : {Inc.decode(_,F.W2.inc(F.W2{a,b})) == 1n+Inc.decode(_,F.W2{a,b}) : Nat}
  Inc.exact(a,b,(%Equal.sym(Nat,L.pow2(32n),base,word) : N.lt(1n+U32.to_nat(a),_); room))

def below_cut(lt: Bool,+a: Nat,+b: Nat,+cut: Nat,+base: Nat,
    b_room: N.lt(b,base),e: {Nat.is_lt(a,cut) == lt : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(a,base),b),Nat.mul(cut,base)) == lt : Bool}:
  match lt:
    case True{}: Rem.rem_lt(base,a,b,cut,e,b_room)
    case False{}:
      +x = Nat.mul(cut,base)
      +y = Nat.mul(a,base)
      +z = Nat.add(y,b)
      N.not_lt_of_le(x,z,N.le_trans(x,y,z,N.mul_le_mul_right(cut,a,base,N.le_of_not_lt(a,cut,e)),N.le_add_right(y,b)))

def rank_cut(+a: U32,+b: U32,+cut: U32,+limit: Nat,+base: Nat,word: {L.pow2(32n) == base : Nat},
    cut_val: {U32.to_nat(cut) == limit : Nat}) ->
    {U32.is_lt(a,cut) == Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base)) : Bool}:
  +p = U32.to_nat(a)
  +q = U32.to_nat(b)
  +r = Nat.is_lt(p,limit)
  +word_cmp = U32.is_lt(a,cut)
  +rank_cmp = Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base))
  +head : {word_cmp == r : Bool} =
    (%cut_val : {word_cmp == Nat.is_lt(p,_) : Bool}; L.u32_is_lt_nat(a,cut))
  +room : N.lt(q,base) = (%word : N.lt(q,_); L.u32_to_nat_lt(b))
  Equal.trans(Bool,word_cmp,r,rank_cmp,head,Equal.sym(Bool,rank_cmp,r,below_cut(r,p,q,limit,base,room,{==})))

def carry(+s: U32,+e: U32,+a: U32,+b: U32,keep: Bool) -> F.F64:
  match keep:
    case True{}: F.round.pack(s,e,a,b)
    case False{}: F.round.pack(s,U32.add(e,1),1048576,0)

def ov_equiv(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def carry_case(lt: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {F.round.ov(Bool.not(lt),s,e,a,b) == carry(s,e,a,b,lt) : F.F64}:
  match lt:
    case True{}: {==}
    case False{}: {==}

def carry_of(+s: U32,+e: U32,w: F.W2,keep: Bool) -> F.F64:
  match w:
    case F.W2{a,b}: carry(s,e,a,b,keep)

def packed_after(+s: U32,+e: U32,+base: Nat,+limit: Nat,w: F.W2,word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat}) ->
    {F.round.inc(s,e,w) == carry_of(s,e,w,Nat.is_lt(Inc.decode(base,w),Nat.mul(limit,base))) : F.F64}:
  match w:
    case F.W2{+a,+b}:
      +small = Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base))
      +flag = U32.is_lt(a,2097152)
      %Equal.sym(Bool,U32.is_ge(a,2097152),Bool.not(flag),ov_equiv(U32.cmp(a,2097152))) :
        {F.round.ov(_,s,e,a,b) == carry(s,e,a,b,small) : F.F64}
      %Equal.sym(Bool,flag,small,rank_cut(a,b,2097152,limit,base,word,cut)) :
        {F.round.ov(Bool.not(_),s,e,a,b) == carry(s,e,a,b,small) : F.F64}
      carry_case(small,s,e,a,b)

def decision_exact(+base: Nat,+c: U32,+d: U32,+lo: U32,+sticky: Bool,word: {L.pow2(32n) == base : Nat}) ->
    {F.round.should(c,d,lo,sticky) == Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),base)),
      False{},Nat.is_eq(Nat.mod(U32.to_nat(lo),2n),1n),sticky) : Bool}:
  %word : {F.round.should(c,d,lo,sticky) == Even.nearest(Nat.cmp(Rem.value(_,U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),_)),
    False{},Nat.is_eq(Nat.mod(U32.to_nat(lo),2n),1n),sticky) : Bool}
  Rem.exact_halfway(c,d,lo,sticky)

def bumped(up: Bool,w: F.W2) -> F.W2:
  match up:
    case True{}: F.W2.inc(w)
    case False{}: w

type Rounded<-up: Bool,-s: U32,-e: U32,-a: U32,-b: U32,-base: Nat,-limit: Nat> is Type:
  Rounded{integer: {Inc.decode(base,bumped(up,F.W2{a,b})) == Nat.add(Inc.decode(base,F.W2{a,b}),L.scale(up,1n)) : Nat},
    bound: N.le(Inc.decode(base,bumped(up,F.W2{a,b})),Nat.mul(limit,base)),
    packed: {F.round.up(up,s,e,a,b) == carry_of(s,e,bumped(up,F.W2{a,b}),
      Nat.is_lt(Inc.decode(base,bumped(up,F.W2{a,b})),Nat.mul(limit,base))) : F.F64}}

def not_rounded(+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+limit: Nat,
    +before: N.lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base))) -> Rounded<False{},s,e,a,b,base,limit>:
  +w : F.W2 = F.W2{a,b}
  +r = Inc.decode(base,w)
  +end = Nat.mul(limit,base)
  Rounded{N.add_zero_sym(r),N.le_of_lt(r,end,before),
    (%Equal.sym(Bool,Nat.is_lt(r,end),True{},before) :
      {F.round.pack(s,e,a,b) == carry_of(s,e,w,_) : F.F64}; {==})}

def rounded_up(+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+limit: Nat,
    before: N.lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base)),
    +e_inc: {Inc.decode(base,F.W2.inc(F.W2{a,b})) == 1n+Inc.decode(base,F.W2{a,b}) : Nat},
    out: {F.round.inc(s,e,F.W2.inc(F.W2{a,b})) == carry_of(s,e,F.W2.inc(F.W2{a,b}),
      Nat.is_lt(Inc.decode(base,F.W2.inc(F.W2{a,b})),Nat.mul(limit,base))) : F.F64}) ->
    Rounded<True{},s,e,a,b,base,limit>:
  +q = Inc.decode(base,F.W2{a,b})
  +r = Inc.decode(base,F.W2.inc(F.W2{a,b}))
  Rounded{Equal.trans(Nat,r,1n+q,Nat.add(q,1n),e_inc,N.add_comm(1n,q)),
    (%Equal.sym(Nat,r,1n+q,e_inc) : N.le(_,Nat.mul(limit,base)); N.succ_le_of_lt(q,Nat.mul(limit,base),before)),
    out}

def rounded(up: Bool,+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+limit: Nat,
    +word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},
    before: N.lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base)),a_room: N.lt(1n+U32.to_nat(a),base)) ->
    Rounded<up,s,e,a,b,base,limit>:
  match up:
    case False{}: not_rounded(s,e,a,b,base,limit,before)
    case True{}:
      rounded_up(s,e,a,b,base,limit,before,inc_at(a,b,base,word,a_room),
        packed_after(s,e,base,limit,F.W2.inc(F.W2{a,b}),word,cut))

type Replay<-s: U32,-e: U32,-a: U32,-b: U32,-c: U32,-d: U32,-sticky: Bool,-base: Nat,-limit: Nat> is Type:
  Replay{up: Bool,decision: {Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),base)),
      False{},Nat.is_eq(Nat.mod(U32.to_nat(b),2n),1n),sticky) == up : Bool},
    integer: {Inc.decode(base,bumped(up,F.W2{a,b})) == Nat.add(Inc.decode(base,F.W2{a,b}),L.scale(up,1n)) : Nat},
    bound: N.le(Inc.decode(base,bumped(up,F.W2{a,b})),Nat.mul(limit,base)),
    packed: {F.round.go(s,e,F.W4{a,b,c,d},sticky) == carry_of(s,e,bumped(up,F.W2{a,b}),
      Nat.is_lt(Inc.decode(base,bumped(up,F.W2{a,b})),Nat.mul(limit,base))) : F.F64}}

def from_round(+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,+base: Nat,+limit: Nat,+up: Bool,
    mask: {U32.and(a,2097151) == a : U32},choice: {F.round.should(c,d,b,sticky) == up : Bool},
    abstract: {Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),base)),
      False{},Nat.is_eq(Nat.mod(U32.to_nat(b),2n),1n),sticky) == up : Bool},
    result: Rounded<up,s,e,a,b,base,limit>) -> Replay<s,e,a,b,c,d,sticky,base,limit>:
  Rounded{value,bound,out} = result
  +w = bumped(up,F.W2{a,b})
  +expected = carry_of(s,e,w,Nat.is_lt(Inc.decode(base,w),Nat.mul(limit,base)))
  Replay{up,abstract,value,bound,
    (%Equal.sym(U32,U32.and(a,2097151),a,mask) : {F.round.sig(s,e,_,b,c,d,sticky) == expected : F.F64}
     %Equal.sym(Bool,F.round.should(c,d,b,sticky),up,choice) : {F.round.up(_,s,e,a,b) == expected : F.F64}
     out)}

def aligned_round(+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,+base: Nat,+limit: Nat,
    +word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},mask: {U32.and(a,2097151) == a : U32},
    +high: N.lt(U32.to_nat(a),limit),fit: N.lt(limit,base)) -> Replay<s,e,a,b,c,d,sticky,base,limit>:
  +up = Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(d)),Nat.mul(U32.to_nat(2147483648),base)),
    False{},Nat.is_eq(Nat.mod(U32.to_nat(b),2n),1n),sticky)
  +room : N.lt(U32.to_nat(b),base) = (%word : N.lt(U32.to_nat(b),_); L.u32_to_nat_lt(b))
  +a_room = N.lt_of_le_of_lt(1n+U32.to_nat(a),limit,base,N.succ_le_of_lt(U32.to_nat(a),limit,high),fit)
  from_round(s,e,a,b,c,d,sticky,base,limit,up,mask,decision_exact(base,c,d,b,sticky,word),{==},
    rounded(up,s,e,a,b,base,limit,word,cut,Rem.rem_lt(base,U32.to_nat(a),U32.to_nat(b),limit,high,room),a_room))
