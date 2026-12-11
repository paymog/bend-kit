import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-number-input-proof.bend as Syntax
import ./json-number-lex-proof.bend as Lex
import ./json-number-string-proof.bend as Text
import ./json-whitespace-proof.bend as Space
import ./json-value-miss-proof.bend as Miss
import ../bytes/append-proof.bend as Word
import ../json/number-scan-proof.bend as Shared
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def digit_forget(+h: U32,+ok: {J.is_digit1(h) == True{} : Bool}) -> {J.is_digit(h) == True{} : Bool}:
  +a = U32.is_le(49,h)
  +b = U32.is_le(h,57)
  +c = U32.is_le(48,h)
  +lo = Shared.le.of.u32(49,h,Shared.and.left(a,b,ok))
  +yes : {c == True{} : Bool} = (%Equal.sym(Bool,c,Nat.is_le(48n,U32.to_nat(h)),L.u32_is_le_nat(48,h)) : {_ == True{} : Bool};
    N.le_trans(48n,49n,U32.to_nat(h),{==},lo))
  %Equal.sym(Bool,c,True{},yes) : {Bool.and(_,b) == True{} : Bool}
  Shared.and.right(a,b,ok)

def digit1_miss(b: Bool,+h: U32,e: {J.is_digit1(h) == b : Bool},no: {J.is_digit(h) == False{} : Bool}) -> {J.is_digit1(h) == False{} : Bool}:
  match b:
    case False{}: e
    case True{}:
      Empty.absurd({J.is_digit1(h) == False{} : Bool},Shared.false_true(Equal.trans(Bool,False{},J.is_digit(h),True{},
        Equal.sym(Bool,J.is_digit(h),False{},no),digit_forget(h,e))))

def zero_miss(b: Bool,+h: U32,e: {U32.is_eq(h,48) == b : Bool},no: {J.is_digit(h) == False{} : Bool}) -> {U32.is_eq(h,48) == False{} : Bool}:
  match b:
    case False{}: e
    case True{}:
      +false : {True{} == False{} : Bool} = (%Word.u32_eq_true(h,48,e) : {J.is_digit(_) == False{} : Bool}; no)
      Empty.absurd({U32.is_eq(h,48) == False{} : Bool},Shared.false_true(Equal.sym(Bool,True{},False{},false)))

def int(s: String,+o: U32,+n: Nat,+stop: Text.no_digit(s)) -> {J.int(P.Cur{s,o,n}) == P.Err{o,Space.num_want()} : P.Res<String>}:
  match s:
    case SNil{}: Space.merge(~String,o,P.quote("0"),"digit")
    case SCon{Chr{+h},t}:
      Miss.int_miss(h,t,o,n,zero_miss(U32.is_eq(h,48),h,{==},stop),digit1_miss(J.is_digit1(h),h,{==},stop))

def digits(s: String,+o: U32,+n: Nat,stop: Text.no_digit(s)) -> {J.digits1(P.Cur{s,o,n}) == P.Err{o,"digit"} : P.Res<String>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+h},+t}:
      %Equal.sym(Bool,J.is_digit(h),False{},stop) :
        {P.text.r(P.Both(U32,String),SCon{Chr{h},t},o,
          P.seq.a(~U32,~String,~(f => P.take_while(~J.is_digit,f)),P.satisfy.if(_,h,t,o,n,"digit"))) == P.Err{o,"digit"} : P.Res<String>}
      {==}

def digit_body(+s: String,+o: U32,+n: Nat,stop: Text.no_digit(s)) ->
    {J.num.body(P.Cur{s,o,n}) == P.Err{o,Space.num_want()} : P.Res<Lex.Parts()>}:
  Space.seq_error(~String,~P.Both(Maybe<&2,String>,Lex.Exponent()),~J.int,
    ~(d => P.seq(~Maybe<&2,String>,~Lex.Exponent(),~J.frac,~J.exp,d)),P.Cur{s,o,n},o,Space.num_want(),int(s,o,n,stop))

def minus(s: String,+o: U32,+n: Nat,stop: Syntax.no_minus(s)) ->
    {P.opt(~U32,~(f => P.char(45,f)),P.Cur{s,o,n}) == P.Ok{None{},P.Cur{s,o,n}} : P.Res<Maybe<&2,U32>>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: Lex.minus_miss(h,t,o,n,stop)

def number_miss(+s: String,+source: String,+o: U32,+n: Nat,+mid: P.Cur,+sign: Maybe<&2,U32>,+at: U32,+why: String,
    hs: {P.opt(~U32,~(f => P.char(45,f)),P.Cur{source,o,n}) == P.Ok{sign,mid} : P.Res<Maybe<&2,U32>>},
    hb: {J.num.body(mid) == P.Err{at,why} : P.Res<Lex.Parts()>}) ->
    {J.num(P.Cur{source,o,n}) == P.Err{at,why} : P.Res<String>}:
  +c : P.Cur = P.Cur{source,o,n}
  %Equal.sym(P.Res<Maybe<&2,U32>>,P.opt(~U32,~(f => P.char(45,f)),c),P.Ok{sign,mid},hs) :
    {P.text.r(P.Both(Maybe<&2,U32>,Lex.Parts()),source,o,P.seq.a(~Maybe<&2,U32>,~Lex.Parts(),~J.num.body,_)) == P.Err{at,why} : P.Res<String>}
  %Equal.sym(P.Res<Lex.Parts()>,J.num.body(mid),P.Err{at,why},hb) :
    {P.text.r(P.Both(Maybe<&2,U32>,Lex.Parts()),source,o,P.seq.b(Maybe<&2,U32>,Lex.Parts(),sign,_)) == P.Err{at,why} : P.Res<String>}
  {==}

def no_integer(neg: Bool,+s: String,+o: U32,+n: Nat,sign: Syntax.minus_stop(neg,s),stop: Text.no_digit(s)) ->
    {J.num(P.Cur{Syntax.minus_prefix(neg,s),o,n}) == P.Err{Bool.pick(U32,neg,U32.add(o,1),o),Space.num_want()} : P.Res<String>}:
  match neg:
    case False{}: number_miss(s,s,o,n,P.Cur{s,o,n},None{},o,Space.num_want(),minus(s,o,n,sign),digit_body(s,o,n,stop))
    case True{}:
      +i = U32.add(o,1)
      +left = P.dec(n)
      number_miss(s,SCon{Chr{45},s},o,n,P.Cur{s,i,left},Some{45},i,Space.num_want(),Lex.minus_hit(s,o,n),digit_body(s,i,left,stop))
