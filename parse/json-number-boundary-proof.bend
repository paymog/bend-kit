import Base
import ./json-number-grammar-proof.bend as G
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

def mantissa(z: Bool,f: G.Fraction) -> G.Mantissa:
  match z f:
    case True{} G.NoFraction{}: G.LeadingZero{}
    case False{} G.NoFraction{}: G.IntegerRun{}
    case _ G.Fraction{d}: G.FractionRun{}

def fraction(z: Bool,f: G.Fraction,+e: G.Exponent,+rest: List<&2,U32>,h: stop(rest,exp_state(e,mantissa(z,f)))) ->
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
  exp_state(e,mantissa(is_zero(i),f))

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
