import Base
import ./json-number-grammar-proof.bend as G
import ./json-ascii-dispatch-proof.bend as Wire
import ./json-number-input-proof.bend as Input
import ./json-number-string-proof.bend as Text
import ./json-valid.bend as Domain
import ./json.bend as J
import ./json-keyword-match-proof.bend as Match
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../encoding/utf8-spec.bend as Utf8
import bend-mathlib@0.8.0.0/nat.bend as N
import ../json/hub/number-proof.bend as Num
import ../json/hub/number-scan-proof.bend as Hub
import ../json/number-scan-proof.bend as Shared
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref

def stop(+rest: List<&2,U32>,+st: U32) -> Data:
  {99 == Num.next(rest,st) : U32}

def step(+c: U32,+t: List<&2,U32>,+st: U32,+next: U32,+rest: List<&2,U32>,
    e: {Ref.num.trans(st,c) == next : U32},following: Num.boundary(t,next,rest)) -> Num.boundary(c <> t,st,rest):
  %Equal.sym(U32,Ref.num.trans(st,c),next,e) : Num.boundary(t,_,rest)
  following

def run(cs: List<&2,U32>,+tail: List<&2,U32>,+st: U32,+rest: List<&2,U32>,+loop: {Shared.loop(st) == True{} : Bool},
    digits: Scan.Oks(~Ref.digit,cs),end: Num.boundary(tail,st,rest)) -> Num.boundary(List.append(&2,U32,cs,tail),st,rest):
  match cs:
    case Nil{}: end
    case Con{+h,+t}:
      (yes,more) = digits
      step(h,List.append(&2,U32,t,tail),st,st,rest,Hub.stay(st,h,loop,yes),run(t,tail,st,rest,loop,more,end))

def exp_state(e: G.Exponent,+m: G.Mantissa) -> U32:
  match e:
    case G.NoExponent{}: G.state(m)
    case G.Exponent{letter,sig,d}: 8

def exp_digit_start(signed: Bool,+h: U32,yes: {Ref.digit(h) == True{} : Bool}) ->
    {Ref.num.trans(Bool.pick(U32,signed,7,6),h) == 8 : U32}:
  match signed:
    case True{}: G.after_sign_digit(h,yes)
    case False{}: G.exponent_digit(h,yes)

def exp_digits(+signed: Bool,d: G.Digits,+rest: List<&2,U32>,h: stop(rest,8)) ->
    Num.boundary(G.digits(d,Nil{}),Bool.pick(U32,signed,7,6),rest):
  G.Digits{+lead,+t,ok,digits} = d
  step(lead,List.append(&2,U32,t,Nil{}),Bool.pick(U32,signed,7,6),8,rest,exp_digit_start(signed,lead,ok),run(t,Nil{},8,rest,{==},digits,h))

def sign(s: G.Sign,+d: G.Digits,+rest: List<&2,U32>,h: stop(rest,8)) -> Num.boundary(G.sign(s,d),6,rest):
  match s:
    case G.Unsigned{}: exp_digits(False{},d,rest,h)
    case G.Plus{}: step(43,G.digits(d,Nil{}),6,7,rest,{==},exp_digits(True{},d,rest,h))
    case G.Minus{}: step(45,G.digits(d,Nil{}),6,7,rest,{==},exp_digits(True{},d,rest,h))

def exponent(e: G.Exponent,+m: G.Mantissa,+rest: List<&2,U32>,h: stop(rest,exp_state(e,m))) ->
    Num.boundary(G.exponent(e),G.state(m),rest):
  match e:
    case G.NoExponent{}: h
    case G.Exponent{G.Lower{},+s,+d}:
      step(101,G.sign(s,d),G.state(m),6,rest,G.exp_enter(m,G.Lower{}),sign(s,d,rest,h))
    case G.Exponent{G.Upper{},+s,+d}:
      step(69,G.sign(s,d),G.state(m),6,rest,G.exp_enter(m,G.Upper{}),sign(s,d,rest,h))

def fraction_digit(+h: U32,yes: {Ref.digit(h) == True{} : Bool}) -> {Ref.num.trans(4,h) == 5 : U32}:
  %Equal.sym(Bool,Ref.digit(h),True{},yes) :
    {Bool.pick(U32,_,5,Bool.pick(U32,Bool.and(Bool.or(U32.is_eq(h,101),U32.is_eq(h,69)),False{}),6,99)) == 5 : U32}
  {==}

def fraction_digits(d: G.Digits,+e: G.Exponent,+rest: List<&2,U32>,h: stop(rest,exp_state(e,G.FractionRun{}))) ->
    Num.boundary(G.digits(d,G.exponent(e)),4,rest):
  G.Digits{+lead,+t,ok,digits} = d
  +tail = G.exponent(e)
  step(lead,List.append(&2,U32,t,tail),4,5,rest,fraction_digit(lead,ok),run(t,tail,5,rest,{==},digits,exponent(e,G.FractionRun{},rest,h)))

def mantissa(f: G.Fraction,z: Bool) -> G.Mantissa:
  match f z:
    case G.NoFraction{} True{}: G.LeadingZero{}
    case G.NoFraction{} False{}: G.IntegerRun{}
    case G.Fraction{d} _: G.FractionRun{}

def fraction(z: Bool,f: G.Fraction,+e: G.Exponent,+rest: List<&2,U32>,h: stop(rest,exp_state(e,mantissa(f,z)))) ->
    Num.boundary(G.fraction(f,G.exponent(e)),G.int_state(z),rest):
  match z f:
    case True{} G.NoFraction{}: exponent(e,G.LeadingZero{},rest,h)
    case False{} G.NoFraction{}: exponent(e,G.IntegerRun{},rest,h)
    case True{} G.Fraction{+d}: step(46,G.digits(d,G.exponent(e)),2,4,rest,{==},fraction_digits(d,e,rest,h))
    case False{} G.Fraction{+d}: step(46,G.digits(d,G.exponent(e)),3,4,rest,{==},fraction_digits(d,e,rest,h))

def is_zero(i: G.Integer) -> Bool:
  match i:
    case G.IntZero{}: True{}
    case G.Nonzero{h,t,ok,nz,more}: False{}

def terminal(+i: G.Integer,+f: G.Fraction,+e: G.Exponent) -> U32:
  exp_state(e,mantissa(f,is_zero(i)))

def integer(i: G.Integer,+f: G.Fraction,+e: G.Exponent,+neg: Bool,+rest: List<&2,U32>,h: stop(rest,terminal(i,f,e))) ->
    Num.boundary(G.integer(i,G.fraction(f,G.exponent(e))),G.entry(neg),rest):
  match i:
    case G.IntZero{}:
      +tail = G.fraction(f,G.exponent(e))
      step(48,tail,G.entry(neg),2,rest,G.int_zero(neg),fraction(True{},f,e,rest,h))
    case G.Nonzero{+lead,+t,ok,nz,digits}:
      +tail = G.fraction(f,G.exponent(e))
      step(lead,List.append(&2,U32,t,tail),G.entry(neg),3,rest,G.int_first(neg,lead,ok,nz),
        run(t,tail,3,rest,{==},digits,fraction(False{},f,e,rest,h)))

def signed(neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+rest: List<&2,U32>,h: stop(rest,terminal(i,f,e))) ->
    Num.boundary(G.signed(neg,i,G.fraction(f,G.exponent(e))),0,rest):
  match neg:
    case False{}: integer(i,f,e,False{},rest,h)
    case True{}: step(45,G.integer(i,G.fraction(f,G.exponent(e))),0,1,rest,{==},integer(i,f,e,True{},rest,h))

def no_high_digit(+h: U32,+high: N.le(128n,U32.to_nat(h))) -> {Ref.digit(h) == False{} : Bool}:
  +bad : {U32.is_le(h,57) == False{} : Bool} = (%Equal.sym(Bool,U32.is_le(h,57),Nat.is_le(U32.to_nat(h),57n),L.u32_is_le_nat(h,57)) : {_ == False{} : Bool};
    N.not_le_of_lt(57n,U32.to_nat(h),N.lt_of_lt_of_le(57n,128n,U32.to_nat(h),{==},high)))
  %Equal.sym(Bool,U32.is_le(h,57),False{},bad) : {Bool.and(U32.is_le(48,h),_) == False{} : Bool}
  Match.and_false(U32.is_le(48,h))

def no_high_exp(+h: U32,+high: N.le(128n,U32.to_nat(h))) -> {J.is_e(h) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(h,101),False{},Wire.u32_ascii_ne(h,101,high,{==})) : {Bool.or(_,U32.is_eq(h,69)) == False{} : Bool}
  Wire.u32_ascii_ne(h,69,high,{==})

def digit_false(s: String,stop: Text.no_digit(s)) -> {Ref.digit(Wire.first(s)) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: stop

def dot_false(s: String,stop: Text.no_dot(s)) -> {U32.is_eq(Wire.first(s),46) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: stop

def exp_false(s: String,stop: Text.no_exp(s)) -> {J.is_e(Wire.first(s)) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: stop

def wire_digit(+s: String,valid: Utf8.scalars(s),stop: Text.no_digit(s)) -> {Ref.digit(Wire.wire_head(s)) == False{} : Bool}:
  %Equal.sym(Bool,Ref.digit(Wire.wire_head(s)),Ref.digit(Wire.first(s)),Wire.transport(~Ref.digit,~no_high_digit,s,valid)) : {_ == False{} : Bool}
  digit_false(s,stop)

def wire_dot(+s: String,valid: Utf8.scalars(s),stop: Text.no_dot(s)) -> {U32.is_eq(Wire.wire_head(s),46) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(Wire.wire_head(s),46),U32.is_eq(Wire.first(s),46),Wire.dot(s,valid)) : {_ == False{} : Bool}
  dot_false(s,stop)

def wire_e(+s: String,valid: Utf8.scalars(s),stop: Text.no_exp(s)) -> {J.is_e(Wire.wire_head(s)) == False{} : Bool}:
  %Equal.sym(Bool,J.is_e(Wire.wire_head(s)),J.is_e(Wire.first(s)),Wire.transport(~J.is_e,~no_high_exp,s,valid)) : {_ == False{} : Bool}
  exp_false(s,stop)

def at_zero(d: Bool,+c: U32,e: {Ref.digit(c) == d : Bool},dot: {U32.is_eq(c,46) == False{} : Bool},exp: {J.is_e(c) == False{} : Bool}) ->
    {99 == Ref.num.trans(2,c) : U32}:
  %Equal.sym(Bool,Ref.digit(c),d,e) : {99 == Bool.pick(U32,Bool.and(_,False{}),3,Bool.pick(U32,U32.is_eq(c,46),4,Bool.pick(U32,J.is_e(c),6,99))) : U32}
  %Equal.sym(Bool,Bool.and(d,False{}),False{},Match.and_false(d)) : {99 == Bool.pick(U32,_,3,Bool.pick(U32,U32.is_eq(c,46),4,Bool.pick(U32,J.is_e(c),6,99))) : U32}
  %Equal.sym(Bool,U32.is_eq(c,46),False{},dot) : {99 == Bool.pick(U32,_,4,Bool.pick(U32,J.is_e(c),6,99)) : U32}
  %Equal.sym(Bool,J.is_e(c),False{},exp) : {99 == Bool.pick(U32,_,6,99) : U32}
  {==}

def at_integer(+c: U32,digit: {Ref.digit(c) == False{} : Bool},dot: {U32.is_eq(c,46) == False{} : Bool},exp: {J.is_e(c) == False{} : Bool}) ->
    {99 == Ref.num.trans(3,c) : U32}:
  %Equal.sym(Bool,Ref.digit(c),False{},digit) : {99 == Bool.pick(U32,Bool.and(_,True{}),3,Bool.pick(U32,U32.is_eq(c,46),4,Bool.pick(U32,J.is_e(c),6,99))) : U32}
  %Equal.sym(Bool,U32.is_eq(c,46),False{},dot) : {99 == Bool.pick(U32,_,4,Bool.pick(U32,J.is_e(c),6,99)) : U32}
  %Equal.sym(Bool,J.is_e(c),False{},exp) : {99 == Bool.pick(U32,_,6,99) : U32}
  {==}

def at_fraction(+c: U32,digit: {Ref.digit(c) == False{} : Bool},exp: {J.is_e(c) == False{} : Bool}) ->
    {99 == Ref.num.trans(5,c) : U32}:
  %Equal.sym(Bool,Ref.digit(c),False{},digit) : {99 == Bool.pick(U32,_,5,Bool.pick(U32,Bool.and(J.is_e(c),True{}),6,99)) : U32}
  %Equal.sym(Bool,J.is_e(c),False{},exp) : {99 == Bool.pick(U32,Bool.and(_,True{}),6,99) : U32}
  {==}

def at_exponent(+c: U32,digit: {Ref.digit(c) == False{} : Bool}) -> {99 == Ref.num.trans(8,c) : U32}:
  %Equal.sym(Bool,Ref.digit(c),False{},digit) : {99 == Bool.pick(U32,_,8,99) : U32}
  {==}

def next(xs: List<&2,U32>,+st: U32,done: {99 == Ref.num.trans(st,Scan.first(xs)) : U32}) -> stop(xs,st):
  match xs:
    case Nil{}: {==}
    case Con{h,t}: done

def terminal_integer(i: G.Integer,+s: String,+valid: Utf8.scalars(s),known: Input.int_stop(i,s),dot: Text.no_dot(s),exp: Text.no_exp(s)) ->
    stop(Domain.codes(Utf8.encode(s)),terminal(i,G.NoFraction{},G.NoExponent{})):
  match i:
    case G.IntZero{}:
      +c = Wire.wire_head(s)
      next(Domain.codes(Utf8.encode(s)),2,at_zero(Ref.digit(c),c,{==},wire_dot(s,valid,dot),wire_e(s,valid,exp)))
    case G.Nonzero{h,t,ok,nz,more}:
      next(Domain.codes(Utf8.encode(s)),3,at_integer(Wire.wire_head(s),wire_digit(s,valid,known),wire_dot(s,valid,dot),wire_e(s,valid,exp)))

def terminal_fraction(f: G.Fraction,+i: G.Integer,+s: String,+valid: Utf8.scalars(s),
    known: Input.int_stop(i,Text.fraction_text(f) ++ s),frac: Input.frac_stop(f,s),exp: Text.no_exp(s)) ->
    stop(Domain.codes(Utf8.encode(s)),terminal(i,f,G.NoExponent{})):
  match f:
    case G.NoFraction{}: terminal_integer(i,s,valid,known,frac,exp)
    case G.Fraction{d}: next(Domain.codes(Utf8.encode(s)),5,at_fraction(Wire.wire_head(s),wire_digit(s,valid,frac),wire_e(s,valid,exp)))

def actual(e: G.Exponent,+neg: Bool,+i: G.Integer,+f: G.Fraction,+s: String,valid: Utf8.scalars(s),
    known: Input.int_stop(i,Text.fraction_text(f) ++ (Text.exponent_text(e) ++ s)),frac: Input.frac_stop(f,Text.exponent_text(e) ++ s),
    exp: Input.exp_stop(e,s)) -> Num.boundary(G.signed(neg,i,G.fraction(f,G.exponent(e))),0,Domain.codes(Utf8.encode(s))):
  match e:
    case G.NoExponent{}: signed(neg,i,f,G.NoExponent{},Domain.codes(Utf8.encode(s)),terminal_fraction(f,i,s,valid,known,frac,exp))
    case G.Exponent{letter,sig,d}:
      signed(neg,i,f,G.Exponent{letter,sig,d},Domain.codes(Utf8.encode(s)),
        next(Domain.codes(Utf8.encode(s)),8,at_exponent(Wire.wire_head(s),wire_digit(s,valid,exp))))
