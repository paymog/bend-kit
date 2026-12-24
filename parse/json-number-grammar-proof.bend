import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../json/hub/number-proof.bend as Num
import ../json/hub/number-scan-proof.bend as ScanNum
import ../json/number-scan-proof.bend as Shared
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Digits is Data:
  Digits{head: U32, tail: List<&2,U32>, head_ok: {Ref.digit(head) == True{} : Bool}, tail_ok: Scan.Oks(~Ref.digit,tail)}

type Integer is Data:
  IntZero{}
  Nonzero{head: U32, tail: List<&2,U32>, head_ok: {Ref.digit(head) == True{} : Bool}, nz: {U32.is_eq(head,48) == False{} : Bool},
    tail_ok: Scan.Oks(~Ref.digit,tail)}

type Sign is Data:
  Unsigned{}
  Plus{}
  Minus{}

type Letter is Data:
  Lower{}
  Upper{}

type Exponent is Data:
  NoExponent{}
  Exponent{tag: Letter, sign: Sign, digits: Digits}

type Fraction is Data:
  NoFraction{}
  Fraction{digits: Digits}

type Number is Data:
  Number{negative: Bool, integer: Integer, fraction: Fraction, exponent: Exponent}

# The spelling is independent of the automaton's numeric states.
def digits(g: Digits,+rest: List<&2,U32>) -> List<&2,U32>:
  Digits{h,t,head_ok,tail_ok} = g
  h <> List.append(&2,U32,t,rest)

def integer(i: Integer,+rest: List<&2,U32>) -> List<&2,U32>:
  match i:
    case IntZero{}: 48 <> rest
    case Nonzero{h,t,ok,nz,ws}: h <> List.append(&2,U32,t,rest)

def sign(s: Sign,+d: Digits) -> List<&2,U32>:
  match s:
    case Unsigned{}: digits(d,Nil{})
    case Plus{}: 43 <> digits(d,Nil{})
    case Minus{}: 45 <> digits(d,Nil{})

def exponent(e: Exponent) -> List<&2,U32>:
  match e:
    case NoExponent{}: Nil{}
    case Exponent{Lower{},s,d}: 101 <> sign(s,d)
    case Exponent{Upper{},s,d}: 69 <> sign(s,d)

def fraction(f: Fraction,+rest: List<&2,U32>) -> List<&2,U32>:
  match f:
    case NoFraction{}: rest
    case Fraction{d}: 46 <> digits(d,rest)

def signed(negative: Bool,+i: Integer,+rest: List<&2,U32>) -> List<&2,U32>:
  match negative:
    case False{}: integer(i,rest)
    case True{}: 45 <> integer(i,rest)

def render(n: Number) -> List<&2,U32>:
  Number{neg,i,f,e} = n
  signed(neg,i,fraction(f,exponent(e)))

def consume(+c: U32,+t: List<&2,U32>,+st: U32,+n: U32,e: {Ref.num.trans(st,c) == n : U32},
    good: {U32.is_eq(n,99) == False{} : Bool},tail: Num.valid(t,n)) -> Num.valid(c <> t,st):
  %Equal.sym(U32,Ref.num.trans(st,c),n,e) : Sigma<&2,&2,{U32.is_eq(_,99) == False{} : Bool},h => Num.valid(t,_)>
  (good,tail)

def digit_tail(+cs: List<&2,U32>,+rest: List<&2,U32>,+st: U32,+loop: {Shared.loop(st) == True{} : Bool},
    +good: {U32.is_eq(st,99) == False{} : Bool},ok: Scan.Oks(~Ref.digit,cs),tail: Num.valid(rest,st)) ->
    Num.valid(List.append(&2,U32,cs,rest),st):
  match cs:
    case Nil{}: tail
    case Con{+c,+t}:
      (yes,more) = ok
      consume(c,List.append(&2,U32,t,rest),st,st,ScanNum.stay(st,c,loop,yes),good,digit_tail(t,rest,st,loop,good,more,tail))

def digit_lo(+c: U32,ok: {Ref.digit(c) == True{} : Bool}) -> N.le(48n,U32.to_nat(c)):
  Shared.le.of.u32(48,c,Shared.and.left(U32.is_le(48,c),U32.is_le(c,57),ok))

def digit_not_at(eq: Bool,+c: U32,+d: U32,e: {U32.is_eq(c,d) == eq : Bool},small: N.lt(U32.to_nat(d),48n),
    lo: N.le(48n,U32.to_nat(c))) -> {U32.is_eq(c,d) == False{} : Bool}:
  match eq:
    case False{}: e
    case True{}:
      +h = N.lt_of_lt_of_le(U32.to_nat(d),48n,U32.to_nat(c),small,lo)
      +eq = Word.u32_eq_true(c,d,e)
      Empty.absurd({U32.is_eq(c,d) == False{} : Bool},N.lt_irrefl(U32.to_nat(d))((%eq : N.lt(U32.to_nat(d),U32.to_nat(_)); h)))

def digit_not(+c: U32,+d: U32,small: N.lt(U32.to_nat(d),48n),lo: N.le(48n,U32.to_nat(c))) -> {U32.is_eq(c,d) == False{} : Bool}:
  digit_not_at(U32.is_eq(c,d),c,d,{==},small,lo)

def exponent_digit(+c: U32,+ok: {Ref.digit(c) == True{} : Bool}) -> {Ref.num.trans(6,c) == 8 : U32}:
  +lo = digit_lo(c,ok)
  %Equal.sym(Bool,U32.is_eq(c,43),False{},digit_not(c,43,{==},lo)) :
    {Bool.pick(U32,Bool.or(_,U32.is_eq(c,45)),7,Bool.pick(U32,Ref.digit(c),8,99)) == 8 : U32}
  %Equal.sym(Bool,U32.is_eq(c,45),False{},digit_not(c,45,{==},lo)) :
    {Bool.pick(U32,Bool.or(False{},_),7,Bool.pick(U32,Ref.digit(c),8,99)) == 8 : U32}
  %Equal.sym(Bool,Ref.digit(c),True{},ok) : {Bool.pick(U32,_,8,99) == 8 : U32}
  {==}

def after_sign_digit(+c: U32,ok: {Ref.digit(c) == True{} : Bool}) -> {Ref.num.trans(7,c) == 8 : U32}:
  %Equal.sym(Bool,Ref.digit(c),True{},ok) : {Bool.pick(U32,_,8,99) == 8 : U32}
  {==}

def exponent_digits_at(signed: Bool,+h: U32,+t: List<&2,U32>,+ok: {Ref.digit(h) == True{} : Bool},tail_ok: Scan.Oks(~Ref.digit,t)) ->
    Num.valid(h <> List.append(&2,U32,t,Nil{}),Bool.pick(U32,signed,7,6)):
  match signed:
    case True{}: consume(h,List.append(&2,U32,t,Nil{}),7,8,after_sign_digit(h,ok),{==},digit_tail(t,Nil{},8,{==},{==},tail_ok,{==}))
    case False{}: consume(h,List.append(&2,U32,t,Nil{}),6,8,exponent_digit(h,ok),{==},digit_tail(t,Nil{},8,{==},{==},tail_ok,{==}))

def exponent_digits(signed: Bool,+d: Digits) -> Num.valid(digits(d,Nil{}),Bool.pick(U32,signed,7,6)):
  Digits{+h,+t,+ok,tail_ok} = d
  exponent_digits_at(signed,h,t,ok,tail_ok)

type Mantissa is Data:
  LeadingZero{}
  IntegerRun{}
  FractionRun{}

def state(m: Mantissa) -> U32:
  match m:
    case LeadingZero{}: 2
    case IntegerRun{}: 3
    case FractionRun{}: 5

def sign_valid(s: Sign,+d: Digits) -> Num.valid(sign(s,d),6):
  match s:
    case Unsigned{}: exponent_digits(False{},d)
    case Plus{}: consume(43,digits(d,Nil{}),6,7,{==},{==},exponent_digits(True{},d))
    case Minus{}: consume(45,digits(d,Nil{}),6,7,{==},{==},exponent_digits(True{},d))

def letter_upper(l: Letter) -> Bool:
  match l:
    case Lower{}: False{}
    case Upper{}: True{}

def exp_enter(m: Mantissa,l: Letter) -> {Ref.num.trans(state(m),Bool.pick(U32,letter_upper(l),69,101)) == 6 : U32}:
  match m l:
    case LeadingZero{} Lower{}: {==}
    case LeadingZero{} Upper{}: {==}
    case IntegerRun{} Lower{}: {==}
    case IntegerRun{} Upper{}: {==}
    case FractionRun{} Lower{}: {==}
    case FractionRun{} Upper{}: {==}

def final(m: Mantissa) -> {Ref.num.accepts(state(m)) == True{} : Bool}:
  match m:
    case LeadingZero{}: {==}
    case IntegerRun{}: {==}
    case FractionRun{}: {==}

def exp_valid(e: Exponent,+m: Mantissa) -> Num.valid(exponent(e),state(m)):
  match e:
    case NoExponent{}: final(m)
    case Exponent{Lower{},+s,+d}: consume(101,sign(s,d),state(m),6,exp_enter(m,Lower{}),{==},sign_valid(s,d))
    case Exponent{Upper{},+s,+d}: consume(69,sign(s,d),state(m),6,exp_enter(m,Upper{}),{==},sign_valid(s,d))

def frac_head(+h: U32,+t: List<&2,U32>,+e: Exponent,ok: {Ref.digit(h) == True{} : Bool},tail_ok: Scan.Oks(~Ref.digit,t)) ->
    Num.valid(h <> List.append(&2,U32,t,exponent(e)),4):
  +go : {Ref.num.trans(4,h) == 5 : U32} = (%Equal.sym(Bool,Ref.digit(h),True{},ok) :
    {Bool.pick(U32,_,5,Bool.pick(U32,Bool.and(Bool.or(U32.is_eq(h,101),U32.is_eq(h,69)),False{}),6,99)) == 5 : U32}; {==})
  consume(h,List.append(&2,U32,t,exponent(e)),4,5,go,{==},digit_tail(t,exponent(e),5,{==},{==},tail_ok,exp_valid(e,FractionRun{})))

def frac_digits(d: Digits,+e: Exponent) -> Num.valid(digits(d,exponent(e)),4):
  Digits{h,t,ok,tail_ok} = d
  frac_head(h,t,e,ok,tail_ok)

def int_state(z: Bool) -> U32:
  match z:
    case True{}: 2
    case False{}: 3

def int_exp(z: Bool,+e: Exponent) -> Num.valid(exponent(e),int_state(z)):
  match z:
    case True{}: exp_valid(e,LeadingZero{})
    case False{}: exp_valid(e,IntegerRun{})

def point(z: Bool) -> {Ref.num.trans(int_state(z),46) == 4 : U32}:
  match z:
    case True{}: {==}
    case False{}: {==}

def frac_valid(f: Fraction,+e: Exponent,+z: Bool) -> Num.valid(fraction(f,exponent(e)),int_state(z)):
  match f:
    case NoFraction{}: int_exp(z,e)
    case Fraction{+d}: consume(46,digits(d,exponent(e)),int_state(z),4,point(z),{==},frac_digits(d,e))

def entry(negative: Bool) -> U32:
  match negative:
    case False{}: 0
    case True{}: 1

def int_zero(negative: Bool) -> {Ref.num.trans(entry(negative),48) == 2 : U32}:
  match negative:
    case False{}: {==}
    case True{}: {==}

def int_digit(+c: U32,ok: {Ref.digit(c) == True{} : Bool},nz: {U32.is_eq(c,48) == False{} : Bool}) ->
    {Bool.pick(U32,U32.is_eq(c,48),2,Bool.pick(U32,Ref.digit(c),3,99)) == 3 : U32}:
  %Equal.sym(Bool,U32.is_eq(c,48),False{},nz) : {Bool.pick(U32,_,2,Bool.pick(U32,Ref.digit(c),3,99)) == 3 : U32}
  %Equal.sym(Bool,Ref.digit(c),True{},ok) : {Bool.pick(U32,_,3,99) == 3 : U32}
  {==}

def int_first(negative: Bool,+c: U32,+ok: {Ref.digit(c) == True{} : Bool},nz: {U32.is_eq(c,48) == False{} : Bool}) ->
    {Ref.num.trans(entry(negative),c) == 3 : U32}:
  match negative:
    case True{}: int_digit(c,ok,nz)
    case False{}:
      %Equal.sym(Bool,U32.is_eq(c,45),False{},digit_not(c,45,{==},digit_lo(c,ok))) :
        {Bool.pick(U32,_,1,Bool.pick(U32,U32.is_eq(c,48),2,Bool.pick(U32,Ref.digit(c),3,99))) == 3 : U32}
      int_digit(c,ok,nz)

def int_valid(i: Integer,+f: Fraction,+e: Exponent,+neg: Bool) -> Num.valid(integer(i,fraction(f,exponent(e))),entry(neg)):
  match i:
    case IntZero{}: consume(48,fraction(f,exponent(e)),entry(neg),2,int_zero(neg),{==},frac_valid(f,e,True{}))
    case Nonzero{+h,+t,+ok,nz,tail_ok}:
      +r = fraction(f,exponent(e))
      consume(h,List.append(&2,U32,t,r),entry(neg),3,int_first(neg,h,ok,nz),{==},
        digit_tail(t,r,3,{==},{==},tail_ok,frac_valid(f,e,False{})))

def signed_valid(neg: Bool,+i: Integer,+f: Fraction,+e: Exponent) -> Num.valid(signed(neg,i,fraction(f,exponent(e))),0):
  match neg:
    case False{}: int_valid(i,f,e,False{})
    case True{}: consume(45,integer(i,fraction(f,exponent(e))),0,1,{==},{==},int_valid(i,f,e,True{}))

def valid(n: Number) -> Num.valid(render(n),0):
  Number{neg,i,f,e} = n
  signed_valid(neg,i,f,e)

def ascii_digit(+c: U32,ok: {Ref.digit(c) == True{} : Bool}) -> {U32.is_lt(c,128) == True{} : Bool}:
  +hi = Shared.le.of.u32(c,57,Shared.and.right(U32.is_le(48,c),U32.is_le(c,57),ok))
  %Equal.sym(Bool,U32.is_lt(c,128),Nat.is_lt(U32.to_nat(c),128n),L.u32_is_lt_nat(c,128)) : {_ == True{} : Bool}
  N.lt_of_le_of_lt(U32.to_nat(c),57n,128n,hi,{==})

def Ascii(s: List<&2,U32>) -> Data:
  Scan.Oks(~(c => U32.is_lt(c,128)),s)

def ascii_tail(cs: List<&2,U32>,+rest: List<&2,U32>,ok: Scan.Oks(~Ref.digit,cs),after: Ascii(rest)) ->
    Ascii(List.append(&2,U32,cs,rest)):
  match cs:
    case Nil{}: after
    case Con{c,t}:
      (yes,more) = ok
      (ascii_digit(c,yes),ascii_tail(t,rest,more,after))

def ascii_digits(d: Digits,+rest: List<&2,U32>,after: Ascii(rest)) -> Ascii(digits(d,rest)):
  Digits{h,t,yes,more} = d
  (ascii_digit(h,yes),ascii_tail(t,rest,more,after))

def ascii_sign(s: Sign,+d: Digits) -> Ascii(sign(s,d)):
  match s:
    case Unsigned{}: ascii_digits(d,Nil{},Unit{})
    case Plus{}: ({==},ascii_digits(d,Nil{},Unit{}))
    case Minus{}: ({==},ascii_digits(d,Nil{},Unit{}))

def ascii_exp(e: Exponent) -> Ascii(exponent(e)):
  match e:
    case NoExponent{}: Unit{}
    case Exponent{Lower{},s,d}: ({==},ascii_sign(s,d))
    case Exponent{Upper{},s,d}: ({==},ascii_sign(s,d))

def ascii_frac(f: Fraction,+rest: List<&2,U32>,after: Ascii(rest)) -> Ascii(fraction(f,rest)):
  match f:
    case NoFraction{}: after
    case Fraction{d}: ({==},ascii_digits(d,rest,after))

def ascii_int(i: Integer,+rest: List<&2,U32>,after: Ascii(rest)) -> Ascii(integer(i,rest)):
  match i:
    case IntZero{}: ({==},after)
    case Nonzero{h,t,yes,nz,more}: (ascii_digit(h,yes),ascii_tail(t,rest,more,after))

def ascii_signed(neg: Bool,+i: Integer,+rest: List<&2,U32>,after: Ascii(rest)) -> Ascii(signed(neg,i,rest)):
  match neg:
    case False{}: ascii_int(i,rest,after)
    case True{}: ({==},ascii_int(i,rest,after))

def ascii_number(n: Number) -> Ascii(render(n)):
  Number{neg,i,+f,+e} = n
  ascii_signed(neg,i,fraction(f,exponent(e)),ascii_frac(f,exponent(e),ascii_exp(e)))
