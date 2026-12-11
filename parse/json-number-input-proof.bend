import Base
import ./json.bend as J
import ./json-number-string-proof.bend as StringSide
import ./json-token-proof.bend as Token
import ./json-number-grammar-proof.bend as Grammar
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/list.bend as ListProof
import ../bytes/append-proof.bend as Word

type Run<-s: String> is Data:
  Run{digits: List<&2,U32>, rest: String, spelling: {s == Model.byte.text(digits) ++ rest : String},
    valid: Scan.Oks(~Ref.digit,digits), stopped: StringSide.no_digit(rest)}

def first_is_digit(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{h},t}: Ref.digit(h)

def extend(+h: U32,+s: String,yes: {Ref.digit(h) == True{} : Bool},r: Run<s>) -> Run<SCon{Chr{h},s}>:
  Run{+p,+t,spell,valid,stopped} = r
  Run{h <> p,t,Equal.cong(String,String,x => SCon{Chr{h},x},s,Model.byte.text(p) ++ t,spell),(yes,valid),stopped}

def run(s: String,b: Bool,e: {first_is_digit(s) == b : Bool}) -> Run<s>:
  match s b:
    case SNil{} _: Run{Nil{},SNil{},{==},Unit{},Unit{}}
    case SCon{Chr{+h},+t} False{}: Run{Nil{},SCon{Chr{h},t},{==},Unit{},e}
    case SCon{Chr{+h},+t} True{}: extend(h,t,e,run(t,first_is_digit(t),{==}))

def span(+s: String) -> Run<s>:
  run(s,first_is_digit(s),{==})

type Digits<-s: String> is Data:
  Good{digits: Grammar.Digits, rest: String, spelling: {s == StringSide.digit_text(digits) ++ rest : String},
    stopped: StringSide.no_digit(rest)}
  Bad{stopped: StringSide.no_digit(s)}

def digit_run(+h: U32,+s: String,+yes: {Ref.digit(h) == True{} : Bool},r: Run<s>) -> Digits<SCon{Chr{h},s}>:
  Run{+p,+t,spell,+valid,stopped} = r
  +g : Grammar.Digits = Grammar.Digits{h,p,yes,valid}
  +raw = Model.byte.text(p)
  +packed = Model.byte.text(List.append(&2,U32,p,Nil{}))
  Good{g,t,Equal.trans(String,SCon{Chr{h},s},SCon{Chr{h},raw ++ t},SCon{Chr{h},packed ++ t},
    Equal.cong(String,String,x => SCon{Chr{h},x},s,raw ++ t,spell),
    Equal.cong(List<&2,U32>,String,x => SCon{Chr{h},Model.byte.text(x) ++ t},p,List.append(&2,U32,p,Nil{}),
      Equal.sym(List<&2,U32>,List.append(&2,U32,p,Nil{}),p,ListProof.append_nil(&2,U32,p)))),stopped}

def at(s: String,b: Bool,e: {first_is_digit(s) == b : Bool}) -> Digits<s>:
  match s b:
    case SNil{} _: Bad{Unit{}}
    case SCon{Chr{+h},+t} False{}: Bad{e}
    case SCon{Chr{+h},+t} True{}: digit_run(h,t,e,span(t))

def digits(+s: String) -> Digits<s>:
  at(s,first_is_digit(s),{==})

def int_stop(i: Grammar.Integer,+s: String) -> Data:
  match i:
    case Grammar.IntZero{}: Unit
    case Grammar.Nonzero{h,t,ok,nz,more}: StringSide.no_digit(s)

type Integer<-s: String> is Data:
  IntGood{integer: Grammar.Integer, rest: String, spelling: {s == StringSide.integer_text(integer) ++ rest : String},
    stopped: int_stop(integer,rest)}
  IntBad{stopped: StringSide.no_digit(s)}

def integer_nonzero(+h: U32,+s: String,yes: {Ref.digit(h) == True{} : Bool},nz: {U32.is_eq(h,48) == False{} : Bool},r: Run<s>) ->
    Integer<SCon{Chr{h},s}>:
  Run{+p,+t,spell,valid,stopped} = r
  +g : Grammar.Integer = Grammar.Nonzero{h,p,yes,nz,valid}
  +raw = Model.byte.text(p)
  IntGood{g,t,Equal.trans(String,SCon{Chr{h},s},SCon{Chr{h},raw ++ t},StringSide.integer_text(g) ++ t,
    Equal.cong(String,String,x => SCon{Chr{h},x},s,raw ++ t,spell),
    Equal.cong(List<&2,U32>,String,x => SCon{Chr{h},Model.byte.text(x) ++ t},p,List.append(&2,U32,p,Nil{}),
      Equal.sym(List<&2,U32>,List.append(&2,U32,p,Nil{}),p,ListProof.append_nil(&2,U32,p)))),stopped}

def after_zero(is_digit: Bool,+h: U32,+s: String,digit: {Ref.digit(h) == is_digit : Bool},nz: {U32.is_eq(h,48) == False{} : Bool}) ->
    Integer<SCon{Chr{h},s}>:
  match is_digit:
    case False{}: IntBad{digit}
    case True{}: integer_nonzero(h,s,digit,nz,span(s))

def integer_head(zero: Bool,+h: U32,+s: String,e: {U32.is_eq(h,48) == zero : Bool}) -> Integer<SCon{Chr{h},s}>:
  match zero:
    case True{}:
      IntGood{Grammar.IntZero{},s,Equal.cong(U32,String,x => SCon{Chr{x},s},h,48,Word.u32_eq_true(h,48,e)),Unit{}}
    case False{}: after_zero(Ref.digit(h),h,s,{==},e)

def integer(s: String) -> Integer<s>:
  match s:
    case SNil{}: IntBad{Unit{}}
    case SCon{Chr{+h},t}: integer_head(U32.is_eq(h,48),h,t,{==})

def frac_stop(f: Grammar.Fraction,+s: String) -> Data:
  match f:
    case Grammar.NoFraction{}: StringSide.no_dot(s)
    case Grammar.Fraction{d}: StringSide.no_digit(s)

type Fraction<-s: String> is Data:
  FracGood{frac: Grammar.Fraction, rest: String, spelling: {s == StringSide.fraction_text(frac) ++ rest : String},
    stopped: frac_stop(frac,rest)}
  FracBad{rest: String, spelling: {s == SCon{Chr{46},rest} : String}, stopped: StringSide.no_digit(rest)}

def dot_body(+s: String,r: Digits<s>) -> Fraction<SCon{Chr{46},s}>:
  match r:
    case Good{+d,+tail,e,stopped}:
      FracGood{Grammar.Fraction{d},tail,Equal.cong(String,String,x => SCon{Chr{46},x},s,StringSide.digit_text(d) ++ tail,e),stopped}
    case Bad{stopped}: FracBad{s,{==},stopped}

def fraction_head(dot: Bool,+h: U32,+s: String,e: {U32.is_eq(h,46) == dot : Bool}) -> Fraction<SCon{Chr{h},s}>:
  match dot:
    case False{}: FracGood{Grammar.NoFraction{},SCon{Chr{h},s},{==},e}
    case True{}:
      %Equal.sym(U32,h,46,Word.u32_eq_true(h,46,e)) : Fraction<SCon{Chr{_},s}>
      dot_body(s,digits(s))

def fraction(s: String) -> Fraction<s>:
  match s:
    case SNil{}: FracGood{Grammar.NoFraction{},SNil{},{==},Unit{}}
    case SCon{Chr{+h},t}: fraction_head(U32.is_eq(h,46),h,t,{==})

def lead_sign(sign: Grammar.Sign) -> String:
  match sign:
    case Grammar.Unsigned{}: SNil{}
    case Grammar.Plus{}: "+"
    case Grammar.Minus{}: "-"

def no_sign(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},t}: {J.is_sign(h) == False{} : Bool}

def sign_stop(sign: Grammar.Sign,+s: String) -> Data:
  match sign:
    case Grammar.Unsigned{}: no_sign(s)
    case Grammar.Plus{}: Unit
    case Grammar.Minus{}: Unit

type Sign<-s: String> is Data:
  Sign{sign: Grammar.Sign, rest: String, spelling: {s == lead_sign(sign) ++ rest : String}, stopped: sign_stop(sign,rest)}

def check_minus(minus: Bool,+h: U32,+t: String,minus_eq: {U32.is_eq(h,45) == minus : Bool},
    plus_off: {U32.is_eq(h,43) == False{} : Bool}) -> Sign<SCon{Chr{h},t}>:
  match minus:
    case True{}: Sign{Grammar.Minus{},t,Equal.cong(U32,String,c => SCon{Chr{c},t},h,45,Word.u32_eq_true(h,45,minus_eq)),Unit{}}
    case False{}:
      Sign{Grammar.Unsigned{},SCon{Chr{h},t},{==},
        (%Equal.sym(Bool,U32.is_eq(h,43),False{},plus_off) : {Bool.or(_,U32.is_eq(h,45)) == False{} : Bool}; minus_eq)}

def check_plus(plus: Bool,+h: U32,+t: String,plus_eq: {U32.is_eq(h,43) == plus : Bool}) -> Sign<SCon{Chr{h},t}>:
  match plus:
    case True{}: Sign{Grammar.Plus{},t,Equal.cong(U32,String,c => SCon{Chr{c},t},h,43,Word.u32_eq_true(h,43,plus_eq)),Unit{}}
    case False{}: check_minus(U32.is_eq(h,45),h,t,{==},plus_eq)

def sign(s: String) -> Sign<s>:
  match s:
    case SNil{}: Sign{Grammar.Unsigned{},SNil{},{==},Unit{}}
    case SCon{Chr{+h},t}: check_plus(U32.is_eq(h,43),h,t,{==})

def exp_stop(e: Grammar.Exponent,+s: String) -> Data:
  match e:
    case Grammar.NoExponent{}: StringSide.no_exp(s)
    case Grammar.Exponent{h,sign,d}: StringSide.no_digit(s)

def lead_letter(letter: Grammar.Letter) -> U32:
  match letter:
    case Grammar.Lower{}: 101
    case Grammar.Upper{}: 69

type Exponent<-s: String> is Data:
  ExpGood{exp: Grammar.Exponent,rest: String,spelling: {s == StringSide.exponent_text(exp) ++ rest : String},stopped: exp_stop(exp,rest)}
  ExpBad{letter: Grammar.Letter, sign: Grammar.Sign, rest: String, spelling: {s == SCon{Chr{lead_letter(letter)},lead_sign(sign) ++ rest} : String},
    stopped: StringSide.no_digit(rest), sign_boundary: sign_stop(sign,rest)}

def exp_text(letter: Grammar.Letter,+sig: Grammar.Sign,+d: Grammar.Digits,+s: String) ->
    {StringSide.exponent_text(Grammar.Exponent{letter,sig,d}) ++ s == SCon{Chr{lead_letter(letter)},StringSide.signed_text(sig,d) ++ s} : String}:
  match letter:
    case Grammar.Lower{}: {==}
    case Grammar.Upper{}: {==}

def signed_spelling(sig: Grammar.Sign,+d: Grammar.Digits,+s: String) ->
    {lead_sign(sig) ++ (StringSide.digit_text(d) ++ s) == StringSide.signed_text(sig,d) ++ s : String}:
  match sig:
    case Grammar.Unsigned{}: {==}
    case Grammar.Plus{}: {==}
    case Grammar.Minus{}: {==}

def exp_digits(+letter: Grammar.Letter,+sig: Grammar.Sign,+s: String,+rest: String,
    spelled: {s == lead_sign(sig) ++ rest : String},stop: sign_stop(sig,rest),r: Digits<rest>) -> Exponent<SCon{Chr{lead_letter(letter)},s}>:
  match r:
    case Bad{stopped}:
      ExpBad{letter,sig,rest,Equal.cong(String,String,x => SCon{Chr{lead_letter(letter)},x},s,lead_sign(sig) ++ rest,spelled),stopped,stop}
    case Good{+d,+end,e,stopped}:
      +k = lead_letter(letter)
      +p = lead_sign(sig)
      +digit = StringSide.digit_text(d)
      +sp = StringSide.signed_text(sig,d)
      +m : Grammar.Exponent = Grammar.Exponent{letter,sig,d}
      +both = Equal.trans(String,s,p ++ rest,sp ++ end,spelled,Equal.trans(String,p ++ rest,p ++ (digit ++ end),sp ++ end,
        Equal.cong(String,String,x => p ++ x,rest,digit ++ end,e),signed_spelling(sig,d,end)))
      ExpGood{m,end,Equal.trans(String,SCon{Chr{k},s},SCon{Chr{k},sp ++ end},StringSide.exponent_text(m) ++ end,
        Equal.cong(String,String,x => SCon{Chr{k},x},s,sp ++ end,both),
        Equal.sym(String,StringSide.exponent_text(m) ++ end,SCon{Chr{k},sp ++ end},exp_text(letter,sig,d,end))),stopped}

def exp_signed(+letter: Grammar.Letter,+s: String,result: Sign<s>) -> Exponent<SCon{Chr{lead_letter(letter)},s}>:
  Sign{sig,+rest,spelled,stop} = result
  exp_digits(letter,sig,s,rest,spelled,stop,digits(rest))

def check_upper(upper: Bool,+h: U32,+t: String,e: {U32.is_eq(h,69) == upper : Bool},
    lower_off: {U32.is_eq(h,101) == False{} : Bool}) -> Exponent<SCon{Chr{h},t}>:
  match upper:
    case True{}:
      %Equal.sym(U32,h,69,Word.u32_eq_true(h,69,e)) : Exponent<SCon{Chr{_},t}>
      exp_signed(Grammar.Upper{},t,sign(t))
    case False{}:
      ExpGood{Grammar.NoExponent{},SCon{Chr{h},t},{==},
        (%Equal.sym(Bool,U32.is_eq(h,101),False{},lower_off) : {Bool.or(_,U32.is_eq(h,69)) == False{} : Bool}; e)}

def check_lower(lower: Bool,+h: U32,+t: String,e: {U32.is_eq(h,101) == lower : Bool}) -> Exponent<SCon{Chr{h},t}>:
  match lower:
    case True{}:
      %Equal.sym(U32,h,101,Word.u32_eq_true(h,101,e)) : Exponent<SCon{Chr{_},t}>
      exp_signed(Grammar.Lower{},t,sign(t))
    case False{}: check_upper(U32.is_eq(h,69),h,t,{==},e)

def exponent(s: String) -> Exponent<s>:
  match s:
    case SNil{}: ExpGood{Grammar.NoExponent{},SNil{},{==},Unit{}}
    case SCon{Chr{+h},t}: check_lower(U32.is_eq(h,101),h,t,{==})

type Body<-s: String> is Data:
  NoInteger{stopped: StringSide.no_digit(s)}
  NoFraction{integer: Grammar.Integer, next: String, missing: String,
    spelling: {s == StringSide.integer_text(integer) ++ next : String}, integer_stop: int_stop(integer,next),
    dot: {next == SCon{Chr{46},missing} : String}, stopped: StringSide.no_digit(missing)}
  NoExponent{integer: Grammar.Integer, frac: Grammar.Fraction, letter: Grammar.Letter, sign: Grammar.Sign,
    after_integer: String, after_fraction: String, missing: String,
    i: {s == StringSide.integer_text(integer) ++ after_integer : String}, integer_stop: int_stop(integer,after_integer),
    f: {after_integer == StringSide.fraction_text(frac) ++ after_fraction : String}, fraction_stop: frac_stop(frac,after_fraction),
    e: {after_fraction == SCon{Chr{lead_letter(letter)},lead_sign(sign) ++ missing} : String},
    sign_boundary: sign_stop(sign,missing), stopped: StringSide.no_digit(missing)}
  Complete{integer: Grammar.Integer, frac: Grammar.Fraction, exp: Grammar.Exponent,
    after_integer: String, after_fraction: String, rest: String,
    i: {s == StringSide.integer_text(integer) ++ after_integer : String}, integer_stop: int_stop(integer,after_integer),
    f: {after_integer == StringSide.fraction_text(frac) ++ after_fraction : String}, fraction_stop: frac_stop(frac,after_fraction),
    e: {after_fraction == StringSide.exponent_text(exp) ++ rest : String}, exponent_stop: exp_stop(exp,rest)}

def with_exponent(+s: String,+i: Grammar.Integer,+f: Grammar.Fraction,+a: String,+b: String,
    hi: {s == StringSide.integer_text(i) ++ a : String},si: int_stop(i,a),
    hf: {a == StringSide.fraction_text(f) ++ b : String},sf: frac_stop(f,b),e: Exponent<b>) -> Body<s>:
  match e:
    case ExpGood{exp,r,spell,stop}: Complete{i,f,exp,a,b,r,hi,si,hf,sf,spell,stop}
    case ExpBad{letter,sig,r,spell,stop,sign_boundary}: NoExponent{i,f,letter,sig,a,b,r,hi,si,hf,sf,spell,sign_boundary,stop}

def with_fraction(+s: String,+i: Grammar.Integer,+a: String,hi: {s == StringSide.integer_text(i) ++ a : String},si: int_stop(i,a),
    f: Fraction<a>) -> Body<s>:
  match f:
    case FracBad{r,spell,stop}: NoFraction{i,a,r,hi,si,spell,stop}
    case FracGood{frac,+b,spell,stop}: with_exponent(s,i,frac,a,b,hi,si,spell,stop,exponent(b))

def with_integer(+s: String,i: Integer<s>) -> Body<s>:
  match i:
    case IntBad{stop}: NoInteger{stop}
    case IntGood{int,+a,spell,stop}: with_fraction(s,int,a,spell,stop,fraction(a))

def body(+s: String) -> Body<s>:
  with_integer(s,integer(s))

def minus_prefix(neg: Bool,+s: String) -> String:
  match neg:
    case False{}: s
    case True{}: SCon{Chr{45},s}

def no_minus(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},t}: {U32.is_eq(h,45) == False{} : Bool}

def minus_stop(neg: Bool,+s: String) -> Data:
  match neg:
    case False{}: no_minus(s)
    case True{}: Unit

type Number<-s: String> is Data:
  Parts{negative: Bool, body: String, spelling: {s == minus_prefix(negative,body) : String}, stop: minus_stop(negative,body), parts: Body<body>}

def minus_head(neg: Bool,+h: U32,+t: String,e: {U32.is_eq(h,45) == neg : Bool}) -> Number<SCon{Chr{h},t}>:
  match neg:
    case False{}: Parts{False{},SCon{Chr{h},t},{==},e,body(SCon{Chr{h},t})}
    case True{}:
      Parts{True{},t,Equal.cong(U32,String,c => SCon{Chr{c},t},h,45,Word.u32_eq_true(h,45,e)),Unit{},body(t)}

def number(s: String) -> Number<s>:
  match s:
    case SNil{}: Parts{False{},SNil{},{==},Unit{},NoInteger{Unit{}}}
    case SCon{Chr{+h},t}: minus_head(U32.is_eq(h,45),h,t,{==})
