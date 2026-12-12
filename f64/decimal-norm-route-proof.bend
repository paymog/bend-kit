import Base
import ./f64.bend as F
import ./decimal-quotient-top-proof.bend as Q
import ./decimal-reader-left-proof.bend as Shift
import ./decimal-under-proof.bend as Under
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-large-shift-proof.bend as Large
import ./round-remainder-proof.bend as Rem
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nz_b(+b: U32,+c: U32,+d: U32,nonzero: {U32.is_zero(b) == False{} : Bool}) ->
    {F.W4.nz(F.W4{0,b,c,d}) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(b),False{},nonzero) :
    {Bool.not(Bool.and(Bool.and(True{},_),Bool.and(U32.is_zero(c),U32.is_zero(d)))) == True{} : Bool}
  {==}

def HeadFits(+width: Nat,w: F.W4) -> Data:
  match w:
    case F.W4{a,b,c,d}: N.lt(U32.to_nat(b),L.pow2(width))

type Leading<-w: F.W4> is Data:
  Leading{top: U32, bit: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},nz: {F.W4.nz(w) == True{} : Bool},
    below: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool},
    count: N.lt(U32.to_nat(U32.sub(116,top)),52n),
    width: Nat,head: HeadFits(width,w),budget: N.le(Nat.add(U32.to_nat(U32.sub(116,top)),width),53n)}

def known(+b: U32,+c: U32,+d: U32,+top: U32,bit: {F.W4.msb.b(False{},b,c,d) == Some{top} : Maybe<&2,U32>},
    +nonzero: {U32.is_zero(b) == False{} : Bool},below: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool},
    count: N.lt(U32.to_nat(U32.sub(116,top)),52n),+width: Nat,head: N.lt(U32.to_nat(b),L.pow2(width)),
    budget: N.le(Nat.add(U32.to_nat(U32.sub(116,top)),width),53n)) ->
    Leading<F.W4{0,b,c,d}>:
  Leading{top,(%Equal.sym(Bool,U32.is_zero(b),False{},nonzero) : {F.W4.msb.b(_,b,c,d) == Some{top} : Maybe<&2,U32>}; bit),
    nz_b(b,c,d,nonzero),below,left,count,width,head,budget}

def known_b(+b: U32,+x: U32,+c: U32,+d: U32,eq: {U32.to_nat(b) == U32.to_nat(x) : Nat},p: Leading<F.W4{0,x,c,d}>) -> Leading<F.W4{0,b,c,d}>:
  %Equal.sym(U32,b,x,L.u32_to_nat_inj(b,x,eq)) : Leading<F.W4{0,_,c,d}>
  p

def top_case(n: Nat,+b: U32,+c: U32,+d: U32,eq: {U32.to_nat(b) == n : Nat},lo: N.le(2n,n),hi: N.lt(n,8n)) -> Leading<F.W4{0,b,c,d}>:
  match n:
    case 0n: Empty.absurd(Leading<F.W4{0,b,c,d}>,Trunc.false_true(lo))
    case 1n: Empty.absurd(Leading<F.W4{0,b,c,d}>,Trunc.false_true(lo))
    case 2n: known_b(b,2,c,d,eq,known(2,c,d,65,{==},{==},{==},{==},{==},2n,{==},{==}))
    case 3n: known_b(b,3,c,d,eq,known(3,c,d,65,{==},{==},{==},{==},{==},2n,{==},{==}))
    case 4n: known_b(b,4,c,d,eq,known(4,c,d,66,{==},{==},{==},{==},{==},3n,{==},{==}))
    case 5n: known_b(b,5,c,d,eq,known(5,c,d,66,{==},{==},{==},{==},{==},3n,{==},{==}))
    case 6n: known_b(b,6,c,d,eq,known(6,c,d,66,{==},{==},{==},{==},{==},3n,{==},{==}))
    case 7n: known_b(b,7,c,d,eq,known(7,c,d,66,{==},{==},{==},{==},{==},3n,{==},{==}))
    case 8n+p: Empty.absurd(Leading<F.W4{0,b,c,d}>,N.lt_zero(p)(hi))

def leading(+w: F.W4,q: Q.Top<w>) -> Leading<w>:
  Q.Top{+b,+c,+d,form,lo,hi} = q
  %Equal.sym(F.W4,w,F.W4{0,b,c,d},form) : Leading<_>
  top_case(U32.to_nat(b),b,c,d,{==},lo,hi)

def leading_index(+w: F.W4,p: Leading<w>) -> U32:
  Leading{top,bit,nz,below,left,count,width,head,budget} = p
  top

def route(+sign: U32,+exp: U32,+w: F.W4,+sticky: Bool,p: Leading<w>) ->
    {F.norm.go(F.Norm{sign,exp,w,sticky}) == F.norm.left(leading_index(w,p),sign,exp,w,sticky) : F.F64}:
  Leading{+top,bit,nz,below,left,count,width,head,budget} = p
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,sign,exp,w,sticky) == F.norm.left(top,sign,exp,w,sticky) : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},bit) : {F.norm.top(_,sign,exp,w,sticky) == F.norm.left(top,sign,exp,w,sticky) : F.F64}
  %Equal.sym(Bool,U32.is_gt(top,116),False{},below) : {F.norm.hi(_,top,sign,exp,w,sticky) == F.norm.left(top,sign,exp,w,sticky) : F.F64}
  %Equal.sym(Bool,U32.is_lt(top,116),True{},left) : {F.norm.lo(_,top,sign,exp,w,sticky) == F.norm.left(top,sign,exp,w,sticky) : F.F64}
  {==}

def zero_shift(z: Bool,+sign: U32,+room: U32,+w: F.W4,+sticky: Bool,test: {U32.is_zero(room) == z : Bool}) ->
    {F.norm.left.room0(z,room,sign,w,sticky) == F.round.go(sign,4097,F.W4.shl(w,room),sticky) : F.F64}:
  match z:
    case False{}: {==}
    case True{}:
      +r = U32.to_nat(room)
      +is_zero : {Nat.is_eq(r,0n) == True{} : Bool} = (%L.u32_is_eq_nat(room,0) : {_ == True{} : Bool}; test)
      +eq = L.u32_to_nat_inj(room,0,N.eq_of_is_eq(r,0n,is_zero))
      %Equal.sym(U32,room,0,eq) : {F.round.go(sign,4097,w,sticky) == F.round.go(sign,4097,F.W4.shl(w,_),sticky) : F.F64}
      {==}

type Move<-sign: U32,-exp: U32,-need: U32,-room: U32,-w: F.W4,-sticky: Bool> is Data:
  Fitting{guard: {U32.is_le(need,room) == True{} : Bool},
    step: {F.norm.left.room(need,room,sign,exp,w,sticky) == F.round.go(sign,U32.sub(exp,need),F.W4.shl(w,need),sticky) : F.F64}}
  Limited{guard: {U32.is_le(need,room) == False{} : Bool},
    step: {F.norm.left.room(need,room,sign,exp,w,sticky) == F.round.go(sign,4097,F.W4.shl(w,room),sticky) : F.F64}}

def move_case(fit: Bool,+sign: U32,+exp: U32,+need: U32,+room: U32,+w: F.W4,+sticky: Bool,
    +guard: {U32.is_le(need,room) == fit : Bool}) -> Move<sign,exp,need,room,w,sticky>:
  match fit:
    case True{}:
      Fitting{guard,(%Equal.sym(Bool,U32.is_le(need,room),True{},guard) :
        {F.norm.left.fit(_,need,room,sign,exp,w,sticky) == F.round.go(sign,U32.sub(exp,need),F.W4.shl(w,need),sticky) : F.F64}; {==})}
    case False{}:
      Limited{guard,(%Equal.sym(Bool,U32.is_le(need,room),False{},guard) :
        {F.norm.left.fit(_,need,room,sign,exp,w,sticky) == F.round.go(sign,4097,F.W4.shl(w,room),sticky) : F.F64};
        zero_shift(U32.is_zero(room),sign,room,w,sticky,{==}))}

def move(+sign: U32,+exp: U32,+top: U32,+w: F.W4,+sticky: Bool) ->
    Move<sign,exp,U32.sub(116,top),U32.sub(exp,4097),w,sticky>:
  +need = U32.sub(116,top)
  +room = U32.sub(exp,4097)
  move_case(U32.is_le(need,room),sign,exp,need,room,w,sticky,{==})

type Aligned<-base: Nat,-source: F.F64,-sign: U32,-w: F.W4,-sticky: Bool,-original: U32> is Type:
  Aligned{exponent: U32,shift: U32,count: N.lt(U32.to_nat(shift),52n),
    width: Nat,input: N.lt(W.rank(w,base),Nat.mul(L.pow2(width),Nat.mul(base,base))),
    budget: N.le(Nat.add(U32.to_nat(shift),width),53n),
    exponent_fit: Exp.Fits(original,shift,exponent),
    rank: {W.rank(F.W4.shl(w,shift),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(shift))) : Nat},
    step: {source == F.round.go(sign,exponent,F.W4.shl(w,shift),sticky) : F.F64}}

def input_rank(+base: Nat,+width: Nat,+b: U32,+c: U32,+d: U32,word: {L.pow2(32n) == base : Nat},
    fit: N.lt(U32.to_nat(b),L.pow2(width))) ->
    N.lt(W.rank(F.W4{0,b,c,d},base),Nat.mul(L.pow2(width),Nat.mul(base,base))):
  +head = W.push(base,0n,U32.to_nat(b))
  +tail = W.push(base,U32.to_nat(c),U32.to_nat(d))
  +p = Nat.mul(base,base)
  +limit = L.pow2(width)
  %Equal.sym(Nat,W.rank(F.W4{0,b,c,d},base),W.push(p,head,tail),Whole.group_two(base,head,U32.to_nat(c),U32.to_nat(d))) :
    N.lt(_,Nat.mul(limit,p))
  %Equal.sym(Nat,head,U32.to_nat(b),Whole.leading_zero(base,U32.to_nat(b))) :
    N.lt(W.push(p,_,tail),Nat.mul(limit,p))
  Rem.rem_lt(p,U32.to_nat(b),tail,limit,fit,Large.push_room(base,c,d,word))

def assemble(+base: Nat,+source: F.F64,+sign: U32,+exp: U32,+shift: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,+original: U32,
    +word: {L.pow2(32n) == base : Nat},+room: N.lt(U32.to_nat(shift),52n),head: N.lt(U32.to_nat(b),8n),
    +width: Nat,fit: N.lt(U32.to_nat(b),L.pow2(width)),budget: N.le(Nat.add(U32.to_nat(shift),width),53n),
    exponent_fit: Exp.Fits(original,shift,exp),
    step: {source == F.round.go(sign,exp,F.W4.shl(F.W4{0,b,c,d},shift),sticky) : F.F64}) ->
    Aligned<base,source,sign,F.W4{0,b,c,d},sticky,original>:
  Aligned{exp,shift,room,width,input_rank(base,width,b,c,d,word,fit),budget,exponent_fit,Shift.reader(shift,base,b,c,d,word,room,head),step}

def from_move(+base: Nat,+sign: U32,+exp: U32,+need: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,+source: F.F64,
    word: {L.pow2(32n) == base : Nat},fit: N.lt(U32.to_nat(need),52n),head: N.lt(U32.to_nat(b),8n),
    +width: Nat,head_fit: N.lt(U32.to_nat(b),L.pow2(width)),budget: N.le(Nat.add(U32.to_nat(need),width),53n),
    high: N.le(4097n,U32.to_nat(exp)),
    entry: {source == F.norm.left.room(need,U32.sub(exp,4097),sign,exp,F.W4{0,b,c,d},sticky) : F.F64},
    pos: Move<sign,exp,need,U32.sub(exp,4097),F.W4{0,b,c,d},sticky>) -> Aligned<base,source,sign,F.W4{0,b,c,d},sticky,exp>:
  match pos:
    case Fitting{guard,step}:
      +room = U32.sub(exp,4097)
      +w : F.W4 = F.W4{0,b,c,d}
      +e = U32.sub(exp,need)
      assemble(base,source,sign,e,need,b,c,d,sticky,exp,word,fit,head,width,head_fit,budget,Exp.fitted(exp,need,high,guard),
        Equal.trans(F.F64,source,F.norm.left.room(need,room,sign,exp,w,sticky),F.round.go(sign,e,F.W4.shl(w,need),sticky),entry,step))
    case Limited{guard,step}:
      +room = U32.sub(exp,4097)
      +w : F.W4 = F.W4{0,b,c,d}
      +short : N.lt(U32.to_nat(room),U32.to_nat(need)) =
        N.lt_of_not_le(U32.to_nat(need),U32.to_nat(room),(%L.u32_is_le_nat(need,room) : {_ == False{} : Bool}; guard))
      +short_budget = N.le_trans(Nat.add(U32.to_nat(room),width),Nat.add(U32.to_nat(need),width),53n,
        N.add_le_add_right(U32.to_nat(room),U32.to_nat(need),width,N.le_of_lt(U32.to_nat(room),U32.to_nat(need),short)),budget)
      assemble(base,source,sign,4097,room,b,c,d,sticky,exp,word,N.lt_trans(U32.to_nat(room),U32.to_nat(need),52n,short,fit),
        head,width,head_fit,short_budget,Exp.limited(exp,high),
        Equal.trans(F.F64,source,F.norm.left.room(need,room,sign,exp,w,sticky),F.round.go(sign,4097,F.W4.shl(w,room),sticky),entry,step))

def aligned(+base: Nat,+sign: U32,+exp: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,word: {L.pow2(32n) == base : Nat},
    +lead: Leading<F.W4{0,b,c,d}>,head: N.lt(U32.to_nat(b),8n),high: N.le(4097n,U32.to_nat(exp))) ->
    Aligned<base,F.norm.go(F.Norm{sign,exp,F.W4{0,b,c,d},sticky}),sign,F.W4{0,b,c,d},sticky,exp>:
  Leading{+top,bit,nz,below,left,+count,+width,+fit,+budget} = lead
  +w : F.W4 = F.W4{0,b,c,d}
  from_move(base,sign,exp,U32.sub(116,top),b,c,d,sticky,F.norm.go(F.Norm{sign,exp,w,sticky}),
    word,count,head,width,fit,budget,high,route(sign,exp,w,sticky,Leading{top,bit,nz,below,left,count,width,fit,budget}),
    move(sign,exp,top,w,sticky))

def reader(+base: Nat,+sign: U32,+exp: U32,+w: F.W4,+sticky: Bool,word: {L.pow2(32n) == base : Nat},head: Q.Top<w>,
    high: N.le(4097n,U32.to_nat(exp))) ->
    Aligned<base,F.norm.go(F.Norm{sign,exp,w,sticky}),sign,w,sticky,exp>:
  Q.Top{+b,+c,+d,+form,lo,+hi} = head
  %Equal.sym(F.W4,w,F.W4{0,b,c,d},form) : Aligned<base,F.norm.go(F.Norm{sign,exp,_,sticky}),sign,_,sticky,exp>
  aligned(base,sign,exp,b,c,d,sticky,word,top_case(U32.to_nat(b),b,c,d,{==},lo,hi),hi,high)

def reader_under(+base: Nat,+sign: U32,+exp: U32,+w: F.W4,+sticky: Bool,word: {L.pow2(32n) == base : Nat},head: Q.Top<w>,
    +high: {U32.is_lt(exp,4097) == False{} : Bool}) -> Aligned<base,F.under(sign,exp,w,sticky),sign,w,sticky,exp>:
  %Equal.sym(F.F64,F.under(sign,exp,w,sticky),F.norm.go(F.Norm{sign,exp,w,sticky}),Under.unshifted(sign,exp,w,sticky,high)) :
    Aligned<base,_,sign,w,sticky,exp>
  reader(base,sign,exp,w,sticky,word,head,N.le_of_not_lt(U32.to_nat(exp),4097n,
    (%L.u32_is_lt_nat(exp,4097) : {_ == False{} : Bool}; high)))
