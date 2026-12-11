import Base
import ./f64.bend as F
import ./decimal-quotient-top-proof.bend as Q
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nz_b(+b: U32,+c: U32,+d: U32,nonzero: {U32.is_zero(b) == False{} : Bool}) ->
    {F.W4.nz(F.W4{0,b,c,d}) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(b),False{},nonzero) :
    {Bool.not(Bool.and(Bool.and(True{},_),Bool.and(U32.is_zero(c),U32.is_zero(d)))) == True{} : Bool}
  {==}

type Leading<-w: F.W4> is Data:
  Leading{top: U32, bit: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},nz: {F.W4.nz(w) == True{} : Bool},
    below: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool}}

def known(+b: U32,+c: U32,+d: U32,+top: U32,bit: {F.W4.msb.b(False{},b,c,d) == Some{top} : Maybe<&2,U32>},
    +nonzero: {U32.is_zero(b) == False{} : Bool},below: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool}) ->
    Leading<F.W4{0,b,c,d}>:
  Leading{top,(%Equal.sym(Bool,U32.is_zero(b),False{},nonzero) : {F.W4.msb.b(_,b,c,d) == Some{top} : Maybe<&2,U32>}; bit),
    nz_b(b,c,d,nonzero),below,left}

def known_b(+b: U32,+x: U32,+c: U32,+d: U32,eq: {U32.to_nat(b) == U32.to_nat(x) : Nat},p: Leading<F.W4{0,x,c,d}>) -> Leading<F.W4{0,b,c,d}>:
  %Equal.sym(U32,b,x,L.u32_to_nat_inj(b,x,eq)) : Leading<F.W4{0,_,c,d}>
  p

def top_case(n: Nat,+b: U32,+c: U32,+d: U32,eq: {U32.to_nat(b) == n : Nat},lo: N.le(2n,n),hi: N.lt(n,8n)) -> Leading<F.W4{0,b,c,d}>:
  match n:
    case 0n: Empty.absurd(Leading<F.W4{0,b,c,d}>,Trunc.false_true(lo))
    case 1n: Empty.absurd(Leading<F.W4{0,b,c,d}>,Trunc.false_true(lo))
    case 2n: known_b(b,2,c,d,eq,known(2,c,d,65,{==},{==},{==},{==}))
    case 3n: known_b(b,3,c,d,eq,known(3,c,d,65,{==},{==},{==},{==}))
    case 4n: known_b(b,4,c,d,eq,known(4,c,d,66,{==},{==},{==},{==}))
    case 5n: known_b(b,5,c,d,eq,known(5,c,d,66,{==},{==},{==},{==}))
    case 6n: known_b(b,6,c,d,eq,known(6,c,d,66,{==},{==},{==},{==}))
    case 7n: known_b(b,7,c,d,eq,known(7,c,d,66,{==},{==},{==},{==}))
    case 8n+p: Empty.absurd(Leading<F.W4{0,b,c,d}>,N.lt_zero(p)(hi))

def leading(+w: F.W4,q: Q.Top<w>) -> Leading<w>:
  Q.Top{+b,+c,+d,form,lo,hi} = q
  %Equal.sym(F.W4,w,F.W4{0,b,c,d},form) : Leading<_>
  top_case(U32.to_nat(b),b,c,d,{==},lo,hi)

def leading_index(+w: F.W4,p: Leading<w>) -> U32:
  Leading{top,bit,nz,below,left} = p
  top

def route(+sign: U32,+exp: U32,+w: F.W4,+sticky: Bool,p: Leading<w>) ->
    {F.norm.go(F.Norm{sign,exp,w,sticky}) == F.norm.left(leading_index(w,p),sign,exp,w,sticky) : F.F64}:
  Leading{+top,bit,nz,below,left} = p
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
