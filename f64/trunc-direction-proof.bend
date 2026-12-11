import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-proof.bend as T
import ./trunc-order-bits.bend as B
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def neg(hi: U32) -> Bool:
  U32.is_ge(hi,2147483648)

def not_lt(+a: U32, +b: U32, le: {U32.is_le(b,a) == True{} : Bool}) -> {U32.is_lt(a,b) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(b),U32.to_nat(a),(%L.u32_is_le_nat(b,a) : {_ == True{} : Bool}; le))

def lt_eq_false(eq: Bool, +a: U32, +b: U32, h: {U32.is_lt(a,b) == False{} : Bool}) -> {F.F64.lt.eq(eq,a,b) == False{} : Bool}:
  match eq:
    case True{}:
      h
    case False{}:
      {==}

def mag_false(+hi: U32, +lo: U32, +th: U32, +tl: U32, h: {U32.is_le(th,hi) == True{} : Bool}, l: {U32.is_le(tl,lo) == True{} : Bool}) ->
    {F.F64.lt.mag(hi,lo,th,tl) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(hi,th),False{},not_lt(hi,th,h)) : {F.F64.lt.hi(_,U32.is_eq(hi,th),lo,tl) == False{} : Bool}
  lt_eq_false(U32.is_eq(hi,th),lo,tl,not_lt(lo,tl,l))

def guards_zero(za: Bool, zb: Bool, +a: U32, +b: U32, +c: U32, +d: U32,
    h: {F.F64.lt.sign(neg(a),neg(c),a,b,c,d) == False{} : Bool}) -> {F.F64.lt.zero(za,zb,a,b,c,d) == False{} : Bool}:
  match za zb:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      h

def guards(na: Bool, nb: Bool, +a: U32, +b: U32, +c: U32, +d: U32,
    h: {F.F64.lt.sign(neg(a),neg(c),a,b,c,d) == False{} : Bool}) -> {F.F64.lt.nan(na,nb,a,b,c,d) == False{} : Bool}:
  match na nb:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      guards_zero(F.F64.zero.bits(a,b),F.F64.zero.bits(c,d),a,b,c,d,h)

def Chosen(s: Bool, +x: F.F64, +t: F.F64) -> Data:
  match s:
    case True{}:
      {F.ceil.truncated(x,t) == t : F.F64}
    case False{}:
      {F.floor.truncated(x,t) == t : F.F64}

def pick(s: Bool, +hi: U32, +lo: U32, +th: U32, +tl: U32,
    hs: {neg(hi) == s : Bool}, ts: {neg(th) == s : Bool},
    h: {U32.is_le(th,hi) == True{} : Bool}, l: {U32.is_le(tl,lo) == True{} : Bool}) ->
    Chosen(s,F.F64{hi,lo},F.F64{th,tl}):
  match s:
    case True{}:
      %Equal.sym(Bool,F.F64.is_lt(F.F64{th,tl},F.F64{hi,lo}),False{},
        guards(F.F64.nan.bits(th,tl),F.F64.nan.bits(hi,lo),th,tl,hi,lo,
          (%Equal.sym(Bool,neg(th),True{},ts) : {F.F64.lt.sign(_,neg(hi),th,tl,hi,lo) == False{} : Bool};
           %Equal.sym(Bool,neg(hi),True{},hs) : {F.F64.lt.sign(True{},_,th,tl,hi,lo) == False{} : Bool}; mag_false(hi,lo,th,tl,h,l)))) :
        {F.integral.adjust(_,F.F64{th,tl},F.F64.one()) == F.F64{th,tl} : F.F64}
      {==}
    case False{}:
      %Equal.sym(Bool,F.F64.is_lt(F.F64{hi,lo},F.F64{th,tl}),False{},
        guards(F.F64.nan.bits(hi,lo),F.F64.nan.bits(th,tl),hi,lo,th,tl,
          (%Equal.sym(Bool,neg(hi),False{},hs) : {F.F64.lt.sign(_,neg(th),hi,lo,th,tl) == False{} : Bool};
           %Equal.sym(Bool,neg(th),False{},ts) : {F.F64.lt.sign(False{},_,hi,lo,th,tl) == False{} : Bool}; mag_false(hi,lo,th,tl,h,l)))) :
        {F.integral.adjust(_,F.F64{th,tl},F.F64.neg(F.F64.one())) == F.F64{th,tl} : F.F64}
      {==}

def choose_case(small: Bool, +e: Nat, +hi: U32, +lo: U32, h: {Nat.is_lt(e,1023n) == small : Bool}) ->
    Chosen(neg(hi),F.F64{hi,lo},M.choose(small,e,hi,lo)):
  match small:
    case True{}:
      +z = B.trim_word(32n,lo)
      +quoted : {U32.is_le(0,lo) == True{} : Bool} =
        (%T.word_clear_all(32n,lo,{==}) : {U32.is_le(_,lo) == True{} : Bool}; B.trim_le(32n,lo))
      pick(neg(hi),hi,lo,B.trim_word(31n,hi),0,{==},B.sign_keep(31n,hi,{==}),B.trim_le(31n,hi),quoted)
    case False{}:
      +k = Nat.sub(1075n,e)
      +kh = Nat.sub(k,32n)
      +le : N.le(k,52n) = N.sub_le_sub_left(1023n,e,N.le_of_not_lt(e,1023n,h),1075n)
      +bh : N.le(kh,31n) = N.le_trans(kh,20n,31n,N.sub_le_sub_right(k,52n,le,32n),{==})
      pick(neg(hi),hi,lo,B.trim_word(kh,hi),B.trim_word(k,lo),{==},B.sign_keep(kh,hi,bh),B.trim_le(kh,hi),B.trim_le(k,lo))

def model_chosen(x: F.F64) -> Chosen(M.is_negative(x),x,M.truncate(x)):
  match x:
    case F.F64{+hi,+lo}:
      +e = M.exponent(hi)
      choose_case(Nat.is_lt(e,1023n),e,hi,lo,{==})

def selected(s: Bool, +x: F.F64, +t: F.F64, e: {F.F64.trunc(x) == t : F.F64}, p: Chosen(s,x,t)) ->
    {M.floor_ceil(s,x) == F.F64.trunc(x) : F.F64}:
  match s:
    case True{}:
      %Equal.sym(F.F64,F.F64.trunc(x),t,e) : {F.ceil.truncated(x,_) == _ : F.F64}
      p
    case False{}:
      %Equal.sym(F.F64,F.F64.trunc(x),t,e) : {F.floor.truncated(x,_) == _ : F.F64}
      p

def direction(+x: F.F64, nn: {F.F64.is_nan(x) == False{} : Bool}) ->
    {M.floor_ceil(M.is_negative(x),x) == F.F64.trunc(x) : F.F64}:
  selected(M.is_negative(x),x,M.truncate(x),T.exact(x,nn),model_chosen(x))