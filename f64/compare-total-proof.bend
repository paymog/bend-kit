import Base
import ./f64.bend as F
import ./trunc-direction-proof.bend as D
import ./trunc-proof.bend as T
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def cmp_flip(a: Nat, b: Nat) -> {Nat.cmp(b,a) == flip(Nat.cmp(a,b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp_flip(p,q)

def reversed(+a: U32, +b: U32, +c: Cmp, h: {U32.cmp(a,b) == c : Cmp}) -> {U32.cmp(b,a) == flip(c) : Cmp}:
  %h : {U32.cmp(b,a) == flip(_) : Cmp}
  %Equal.sym(Cmp,U32.cmp(b,a),Nat.cmp(U32.to_nat(b),U32.to_nat(a)),L.u32_cmp_nat(b,a)) : {_ == flip(U32.cmp(a,b)) : Cmp}
  %Equal.sym(Cmp,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b)) : {Nat.cmp(U32.to_nat(b),U32.to_nat(a)) == flip(_) : Cmp}
  cmp_flip(U32.to_nat(a),U32.to_nat(b))

def eq_word(+a: U32, +b: U32, h: {U32.cmp(a,b) == EQ{} : Cmp}) -> {a == b : U32}:
  L.u32_to_nat_inj(a,b,N.eq_of_is_eq(U32.to_nat(a),U32.to_nat(b),
    (%L.u32_is_eq_nat(a,b) : {_ == True{} : Bool}; Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(a,b),EQ{},h))))

def mag_hi_lt(+a: U32, +b: U32, +x: U32, +y: U32, h: {U32.cmp(a,b) == LT{} : Cmp}) ->
    {F.F64.lt.mag(a,x,b,y) == True{} : Bool}:
  %Equal.sym(Cmp,U32.cmp(a,b),LT{},h) : {F.F64.lt.hi(Cmp.is_lt(_),Cmp.is_eq(_),x,y) == True{} : Bool}
  {==}

def mag_hi_eq(+a: U32, +b: U32, +x: U32, +y: U32, h: {U32.cmp(a,b) == EQ{} : Cmp}) ->
    {F.F64.lt.mag(a,x,b,y) == U32.is_lt(x,y) : Bool}:
  %Equal.sym(Cmp,U32.cmp(a,b),EQ{},h) : {F.F64.lt.hi(Cmp.is_lt(_),Cmp.is_eq(_),x,y) == U32.is_lt(x,y) : Bool}
  {==}

def Words(+a: U32, +x: U32, +b: U32, +y: U32) -> Type:
  Or({F.F64.lt.mag(a,x,b,y) == True{} : Bool}, {a == b : U32} & {x == y : U32})

def low_case(cl: Cmp, +a: U32, +x: U32, +b: U32, +y: U32,
    eh: {U32.cmp(a,b) == EQ{} : Cmp}, el: {U32.cmp(x,y) == cl : Cmp}, h: {U32.is_lt(y,x) == False{} : Bool}) -> Words(a,x,b,y):
  match cl:
    case LT{}:
      Inl{(%Equal.sym(Bool,F.F64.lt.mag(a,x,b,y),U32.is_lt(x,y),mag_hi_eq(a,b,x,y,eh)) : {_ == True{} : Bool};
        Equal.cong(Cmp,Bool,Cmp.is_lt,U32.cmp(x,y),LT{},el))}
    case EQ{}:
      Inr{(eq_word(a,b,eh),eq_word(x,y,el))}
    case GT{}:
      Empty.absurd(Words(a,x,b,y),T.false_true(Equal.trans(Bool,False{},U32.is_lt(y,x),True{},
        Equal.sym(Bool,U32.is_lt(y,x),False{},h),Equal.cong(Cmp,Bool,Cmp.is_lt,U32.cmp(y,x),LT{},reversed(x,y,GT{},el)))))

def mag_order(ch: Cmp, +a: U32, +x: U32, +b: U32, +y: U32,
    +eh: {U32.cmp(a,b) == ch : Cmp}, h: {F.F64.lt.mag(b,y,a,x) == False{} : Bool}) -> Words(a,x,b,y):
  match ch:
    case LT{}:
      Inl{mag_hi_lt(a,b,x,y,eh)}
    case EQ{}:
      low_case(U32.cmp(x,y),a,x,b,y,eh,{==},
        (%mag_hi_eq(b,a,y,x,reversed(a,b,EQ{},eh)) : {_ == False{} : Bool}; h))
    case GT{}:
      Empty.absurd(Words(a,x,b,y),T.false_true(Equal.trans(Bool,False{},F.F64.lt.mag(b,y,a,x),True{},
        Equal.sym(Bool,F.F64.lt.mag(b,y,a,x),False{},h),mag_hi_lt(b,a,y,x,reversed(a,b,GT{},eh)))))

def zero_refl(z: Bool, +a: U32, +x: U32) -> {F.F64.eq.zero(z,z,a,x,a,x) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool,U32.is_eq(a,a),True{},Equal.trans(Bool,U32.is_eq(a,a),Nat.is_eq(U32.to_nat(a),U32.to_nat(a)),True{},L.u32_is_eq_nat(a,a),N.is_eq_refl(U32.to_nat(a)))) :
        {Bool.and(_,U32.is_eq(x,x)) == True{} : Bool}
      Equal.trans(Bool,U32.is_eq(x,x),Nat.is_eq(U32.to_nat(x),U32.to_nat(x)),True{},L.u32_is_eq_nat(x,x),N.is_eq_refl(U32.to_nat(x)))

def refl(+a: U32, +x: U32, +nn: {F.F64.nan.bits(a,x) == False{} : Bool}) -> {F.F64.is_eq(F.F64{a,x},F.F64{a,x}) == True{} : Bool}:
  %Equal.sym(Bool,F.F64.nan.bits(a,x),False{},nn) : {F.F64.eq.nan(_,_,a,x,a,x) == True{} : Bool}
  zero_refl(F.F64.zero.bits(a,x),a,x)

def orient(+a: U32, +x: U32, +b: U32, +y: U32,
    h: Words(a,x,b,y)) -> Or({F.F64.lt.mag(a,x,b,y) == True{} : Bool}, {b == a : U32} & {y == x : U32}):
  match h:
    case Inl{lt}:
      Inl{lt}
    case Inr{p}:
      (eh, el) = p
      Inr{(Equal.sym(U32,a,b,eh),Equal.sym(U32,x,y,el))}

def signed(sa: Bool, sb: Bool, +a: U32, +x: U32, +b: U32, +y: U32,
    h: {F.F64.lt.sign(sb,sa,b,y,a,x) == False{} : Bool}) ->
    Or({F.F64.lt.sign(sa,sb,a,x,b,y) == True{} : Bool}, {a == b : U32} & {x == y : U32}):
  match sa sb:
    case False{} False{}:
      mag_order(U32.cmp(a,b),a,x,b,y,{==},h)
    case True{} True{}:
      orient(b,y,a,x,mag_order(U32.cmp(b,a),b,y,a,x,{==},h))
    case True{} False{}:
      Inl{{==}}
    case False{} True{}:
      Empty.absurd(Or({False{} == True{} : Bool}, {a == b : U32} & {x == y : U32}),T.false_true(Equal.sym(Bool,True{},False{},h)))

def or_right(a: Bool) -> {Bool.or(a,True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def zero_forward(za: Bool, zb: Bool, +a: U32, +x: U32, +b: U32, +y: U32,
    h: {F.F64.lt.sign(D.neg(a),D.neg(b),a,x,b,y) == True{} : Bool}) ->
    {Bool.or(F.F64.lt.zero(za,zb,a,x,b,y),F.F64.eq.zero(za,zb,a,x,b,y)) == True{} : Bool}:
  match za zb:
    case True{} True{}:
      {==}
    case True{} False{}:
      %Equal.sym(Bool,F.F64.lt.sign(D.neg(a),D.neg(b),a,x,b,y),True{},h) : {Bool.or(_,False{}) == True{} : Bool}
      {==}
    case False{} _:
      %Equal.sym(Bool,F.F64.lt.sign(D.neg(a),D.neg(b),a,x,b,y),True{},h) : {Bool.or(_,F.F64.eq.zero(False{},zb,a,x,b,y)) == True{} : Bool}
      {==}

def eq_forward(+a: U32, +x: U32, +b: U32, +y: U32, eh: {a == b : U32}, el: {x == y : U32},
    nn: {F.F64.nan.bits(a,x) == False{} : Bool}) ->
    {F.F64.is_le(F.F64{a,x},F.F64{b,y}) == True{} : Bool}:
  %eh : {F.F64.is_le(F.F64{a,x},F.F64{_,y}) == True{} : Bool}
  %el : {F.F64.is_le(F.F64{a,x},F.F64{a,_}) == True{} : Bool}
  %Equal.sym(Bool,F.F64.is_eq(F.F64{a,x},F.F64{a,x}),True{},refl(a,x,nn)) :
    {Bool.or(F.F64.is_lt(F.F64{a,x},F.F64{a,x}),_) == True{} : Bool}
  or_right(F.F64.is_lt(F.F64{a,x},F.F64{a,x}))

def non_nan_forward(+a: U32, +x: U32, +b: U32, +y: U32,
    +an: {F.F64.nan.bits(a,x) == False{} : Bool}, +bn: {F.F64.nan.bits(b,y) == False{} : Bool},
    h: Or({F.F64.lt.sign(D.neg(a),D.neg(b),a,x,b,y) == True{} : Bool}, {a == b : U32} & {x == y : U32})) ->
    {F.F64.is_le(F.F64{a,x},F.F64{b,y}) == True{} : Bool}:
  match h:
    case Inl{lt}:
      %Equal.sym(Bool,F.F64.nan.bits(a,x),False{},an) :
        {Bool.or(F.F64.lt.nan(_,F.F64.nan.bits(b,y),a,x,b,y),F.F64.eq.nan(_,F.F64.nan.bits(b,y),a,x,b,y)) == True{} : Bool}
      %Equal.sym(Bool,F.F64.nan.bits(b,y),False{},bn) :
        {Bool.or(F.F64.lt.nb(_,a,x,b,y),F.F64.eq.nb(_,a,x,b,y)) == True{} : Bool}
      zero_forward(F.F64.zero.bits(a,x),F.F64.zero.bits(b,y),a,x,b,y,lt)
    case Inr{p}:
      (eh, el) = p
      eq_forward(a,x,b,y,eh,el,an)

def reverse_lt(+a: U32, +x: U32, +b: U32, +y: U32,
    an: {F.F64.nan.bits(a,x) == False{} : Bool}, bn: {F.F64.nan.bits(b,y) == False{} : Bool},
    h: {F.F64.is_lt(F.F64{b,y},F.F64{a,x}) == False{} : Bool}) ->
    {F.F64.lt.zero(F.F64.zero.bits(b,y),F.F64.zero.bits(a,x),b,y,a,x) == False{} : Bool}:
  %bn : {F.F64.lt.nan(_,False{},b,y,a,x) == False{} : Bool}
  %an : {F.F64.lt.nan(F.F64.nan.bits(b,y),_,b,y,a,x) == False{} : Bool}
  h

def from_zeros(az: Bool, bz: Bool, +a: U32, +x: U32, +b: U32, +y: U32,
    an: {F.F64.nan.bits(a,x) == False{} : Bool}, bn: {F.F64.nan.bits(b,y) == False{} : Bool},
    za: {F.F64.zero.bits(a,x) == az : Bool}, zb: {F.F64.zero.bits(b,y) == bz : Bool},
    h: {F.F64.lt.zero(bz,az,b,y,a,x) == False{} : Bool}) ->
    {F.F64.is_le(F.F64{a,x},F.F64{b,y}) == True{} : Bool}:
  match az bz:
    case True{} True{}:
      %Equal.sym(Bool,F.F64.nan.bits(a,x),False{},an) :
        {Bool.or(F.F64.lt.nan(_,F.F64.nan.bits(b,y),a,x,b,y),F.F64.eq.nan(_,F.F64.nan.bits(b,y),a,x,b,y)) == True{} : Bool}
      %Equal.sym(Bool,F.F64.nan.bits(b,y),False{},bn) :
        {Bool.or(F.F64.lt.nb(_,a,x,b,y),F.F64.eq.nb(_,a,x,b,y)) == True{} : Bool}
      %Equal.sym(Bool,F.F64.zero.bits(a,x),True{},za) :
        {Bool.or(F.F64.lt.zero(_,F.F64.zero.bits(b,y),a,x,b,y),F.F64.eq.zero(_,F.F64.zero.bits(b,y),a,x,b,y)) == True{} : Bool}
      %Equal.sym(Bool,F.F64.zero.bits(b,y),True{},zb) :
        {Bool.or(F.F64.lt.zero(True{},_,a,x,b,y),F.F64.eq.zero(True{},_,a,x,b,y)) == True{} : Bool}
      {==}
    case True{} False{}:
      non_nan_forward(a,x,b,y,an,bn,signed(D.neg(a),D.neg(b),a,x,b,y,h))
    case False{} True{}:
      non_nan_forward(a,x,b,y,an,bn,signed(D.neg(a),D.neg(b),a,x,b,y,h))
    case False{} False{}:
      non_nan_forward(a,x,b,y,an,bn,signed(D.neg(a),D.neg(b),a,x,b,y,h))

def of_not_reverse(+a: F.F64, +b: F.F64, +an: {F.F64.is_nan(a) == False{} : Bool},
    +bn: {F.F64.is_nan(b) == False{} : Bool}, h: {F.F64.is_lt(b,a) == False{} : Bool}) ->
    {F.F64.is_le(a,b) == True{} : Bool}:
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}:
      from_zeros(F.F64.zero.bits(ah,al),F.F64.zero.bits(bh,bl),ah,al,bh,bl,an,bn,{==},{==},reverse_lt(ah,al,bh,bl,an,bn,h))
