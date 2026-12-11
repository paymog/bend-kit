import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-number-lex-proof.bend as Lex
import ./json-hex-proof.bend as Cursor
import ./json-leaf-proof.bend as Leaf
import ./json-string-driver-proof.bend as Driver
import ./json-number-grammar-proof.bend as Grammar
import ../json/value-model.bend as Model
import ../json/number-scan-proof.bend as Shared
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../bytes/append-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def digit(+h: U32,ok: {Ref.digit(h) == True{} : Bool}) -> {J.is_digit(h) == True{} : Bool}:
  ok

def trailing_digits(xs: List<&2,U32>,ok: Scan.Oks(~Ref.digit,xs)) ->
    Token.All(~J.is_digit,Model.byte.text(List.append(&2,U32,xs,Nil{}))):
  match xs:
    case Nil{}: Unit{}
    case Con{h,t}:
      (yes,more) = ok
      (digit(h,yes),trailing_digits(t,more))

def positive_part(k: Nat,+h: U32,e: {U32.to_nat(h) == Nat.add(k,48n) : Nat},nz: {U32.is_eq(h,48) == False{} : Bool}) -> N.le(49n,U32.to_nat(h)):
  match k:
    case 0n:
      +eq = L.u32_to_nat_inj(h,48,e)
      Empty.absurd(N.le(49n,U32.to_nat(h)),Shared.false_true(Equal.sym(Bool,True{},False{},(%eq : {U32.is_eq(_,48) == False{} : Bool}; nz))))
    case 1n+ +t:
      %Equal.sym(Nat,U32.to_nat(h),1n+Nat.add(t,48n),e) : N.le(49n,_)
      N.le_add_left(48n,t)

def first_nonzero(+h: U32,+ok: {Ref.digit(h) == True{} : Bool},nz: {U32.is_eq(h,48) == False{} : Bool}) -> {J.is_digit1(h) == True{} : Bool}:
  +n = U32.to_nat(h)
  +k = Nat.sub(n,48n)
  +lo = positive_part(k,h,Equal.sym(Nat,Nat.add(k,48n),n,N.sub_add_cancel(n,48n,Grammar.digit_lo(h,ok))),nz)
  +low : {U32.is_le(49,h) == True{} : Bool} =
    (%Equal.sym(Bool,U32.is_le(49,h),Nat.is_le(49n,n),L.u32_is_le_nat(49,h)) : {_ == True{} : Bool}; lo)
  %Equal.sym(Bool,U32.is_le(49,h),True{},low) : {Bool.and(_,U32.is_le(h,57)) == True{} : Bool}
  Shared.and.right(U32.is_le(48,h),U32.is_le(h,57),ok)

def digit_span(d: Grammar.Digits,+tail: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),stop: Token.Stopped(~J.is_digit,tail),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Model.byte.text(Grammar.digits(d,Nil{})))),lim)) ->
    {J.digits1(P.Cur{Model.byte.text(Grammar.digits(d,Nil{})) ++ tail,o,n}) ==
      P.Ok{Model.byte.text(Grammar.digits(d,Nil{})),Token.advance(Model.byte.text(Grammar.digits(d,Nil{})),tail,o,n)} : P.Res<String>}:
  Grammar.Digits{+h,+t,ok,more} = d
  +r = Model.byte.text(List.append(&2,U32,t,Nil{}))
  Lex.at_least_one(h,r,tail,o,n,digit(h,ok),trailing_digits(t,more),stop,
    N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(SCon{Chr{h},r})),lim,L.pow2(32n),fit,cap))

def integer_text(i: Grammar.Integer) -> String:
  Model.byte.text(Grammar.integer(i,Nil{}))

def leading_zero(n: Nat,+o: U32,+tail: String) ->
    {J.int(P.Cur{SCon{Chr{48},tail},o,n}) == P.Ok{"0",P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<String>}:
  match n:
    case 0n: Lex.int_zero(tail,o,0n)
    case 1n+ +k:
      %N.sub_zero(k) : {J.int(P.Cur{SCon{Chr{48},tail},o,1n+k}) == P.Ok{"0",P.Cur{tail,U32.add(o,1),_}} : P.Res<String>}
      Lex.int_zero(tail,o,1n+k)

def integer_span(i: Grammar.Integer,+tail: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),stop: Token.Stopped(~J.is_digit,tail),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(integer_text(i))),lim)) ->
    {J.int(P.Cur{integer_text(i) ++ tail,o,n}) == P.Ok{integer_text(i),Token.advance(integer_text(i),tail,o,n)} : P.Res<String>}:
  match i:
    case Grammar.IntZero{}: leading_zero(n,o,tail)
    case Grammar.Nonzero{+h,+t,+ok,+nz,more}:
      +r = Model.byte.text(List.append(&2,U32,t,Nil{}))
      Lex.int_nonzero(h,r,tail,o,n,nz,first_nonzero(h,ok,nz),trailing_digits(t,more),stop,
        N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(SCon{Chr{h},r})),lim,L.pow2(32n),fit,cap))

def tail_room(+o: U32,+k: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),+fit: N.lt(Nat.add(U32.to_nat(o),1n+k),lim)) ->
    N.lt(Nat.add(U32.to_nat(U32.add(o,1)),k),lim):
  +x = U32.to_nat(o)
  +full = Nat.add(x,1n+k)
  +front : N.le(1n+x,full) = (%Equal.sym(Nat,full,1n+Nat.add(x,k),N.add_succ(x,k)) : N.le(1n+x,_); N.le_add_right(x,k))
  +e = Word.add_one_nat(o,N.lt_of_le_of_lt(1n+x,full,L.pow2(32n),front,N.lt_of_lt_of_le(full,lim,L.pow2(32n),fit,cap)))
  %Equal.sym(Nat,U32.to_nat(U32.add(o,1)),1n+x,e) : N.lt(Nat.add(_,k),lim)
  %N.add_succ(x,k) : N.lt(_,lim)
  fit

def digit_text(d: Grammar.Digits) -> String:
  Model.byte.text(Grammar.digits(d,Nil{}))

def fraction_text(f: Grammar.Fraction) -> String:
  Model.byte.text(Grammar.fraction(f,Nil{}))

def fraction_value(f: Grammar.Fraction) -> Maybe<&2,String>:
  match f:
    case Grammar.NoFraction{}: None{}
    case Grammar.Fraction{d}: Some{digit_text(d)}

def no_dot(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},r}: {U32.is_eq(h,46) == False{} : Bool}

def no_exp(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},r}: {J.is_e(h) == False{} : Bool}

def fraction_miss(s: String,+o: U32,+n: Nat,free: no_dot(s)) ->
    {J.frac(P.Cur{s,o,n}) == P.Ok{None{},P.Cur{s,o,n}} : P.Res<Maybe<&2,String>>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: Lex.frac_miss(h,t,o,n,free)

def fraction_span(f: Grammar.Fraction,+tail: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),free: no_dot(tail),fit: N.lt(Nat.add(U32.to_nat(o),String.length(fraction_text(f))),lim)) ->
    {J.frac(P.Cur{fraction_text(f) ++ tail,o,n}) ==
      P.Ok{fraction_value(f),Token.advance(fraction_text(f),tail,o,n)} : P.Res<Maybe<&2,String>>}:
  match f:
    case Grammar.NoFraction{}: fraction_miss(tail,o,n,free)
    case Grammar.Fraction{+d}:
      +p = digit_text(d)
      +k = String.length(p)
      +j = U32.add(o,1)
      +left = P.dec(n)
      Lex.frac_hit(p ++ tail,o,n,Token.advance(p,tail,j,left),p,digit_span(d,tail,j,left,lim,cap,stop,tail_room(o,k,lim,cap,fit)))

def not_sign(+h: U32,ok: {Ref.digit(h) == True{} : Bool}) -> {J.is_sign(h) == False{} : Bool}:
  +lo = Grammar.digit_lo(h,ok)
  %Equal.sym(Bool,U32.is_eq(h,43),False{},Grammar.digit_not(h,43,{==},lo)) : {Bool.or(_,U32.is_eq(h,45)) == False{} : Bool}
  Grammar.digit_not(h,45,{==},lo)

def unsigned(d: Grammar.Digits,+tail: String,+o: U32,+n: Nat) ->
    {P.opt(~U32,~(e => P.satisfy(~J.is_sign,"sign",e)),P.Cur{digit_text(d) ++ tail,o,n}) ==
      P.Ok{None{},P.Cur{digit_text(d) ++ tail,o,n}} : P.Res<Maybe<&2,U32>>}:
  Grammar.Digits{+h,t,ok,more} = d
  Lex.exponent_sign_miss(h,Model.byte.text(List.append(&2,U32,t,Nil{})) ++ tail,o,n,not_sign(h,ok))

def sign_value(s: Grammar.Sign) -> Maybe<&2,U32>:
  match s:
    case Grammar.Unsigned{}: None{}
    case Grammar.Plus{}: Some{43}
    case Grammar.Minus{}: Some{45}

def signed_text(s: Grammar.Sign,d: Grammar.Digits) -> String:
  Model.byte.text(Grammar.sign(s,d))

def exp_digits_at(+h: U32,+d: Grammar.Digits,+tail: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),s: {J.is_sign(h) == True{} : Bool},
    fit: N.lt(Nat.add(U32.to_nat(o),1n+String.length(digit_text(d))),lim)) ->
    {J.exp.tail(P.Cur{SCon{Chr{h},digit_text(d) ++ tail},o,n}) ==
      P.Ok{(Some{h},digit_text(d)),Token.advance(digit_text(d),tail,U32.add(o,1),P.dec(n))} : P.Res<P.Both(Maybe<&2,U32>,String)>}:
  +p = digit_text(d)
  +j = U32.add(o,1)
  +left = P.dec(n)
  Lex.exponent_tail(P.Cur{SCon{Chr{h},p ++ tail},o,n},P.Cur{p ++ tail,j,left},Token.advance(p,tail,j,left),Some{h},p,
    Lex.exponent_sign_hit(h,p ++ tail,o,n,s),digit_span(d,tail,j,left,lim,cap,stop,tail_room(o,String.length(p),lim,cap,fit)))

def exp_digits(s: Grammar.Sign,+d: Grammar.Digits,+tail: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),fit: N.lt(Nat.add(U32.to_nat(o),String.length(signed_text(s,d))),lim)) ->
    {J.exp.tail(P.Cur{signed_text(s,d) ++ tail,o,n}) ==
      P.Ok{(sign_value(s),digit_text(d)),Token.advance(signed_text(s,d),tail,o,n)} : P.Res<P.Both(Maybe<&2,U32>,String)>}:
  match s:
    case Grammar.Unsigned{}:
      +p = digit_text(d)
      +c : P.Cur = P.Cur{p ++ tail,o,n}
      Lex.exponent_tail(c,c,Token.advance(p,tail,o,n),None{},p,unsigned(d,tail,o,n),digit_span(d,tail,o,n,lim,cap,stop,fit))
    case Grammar.Plus{}: exp_digits_at(43,d,tail,o,n,lim,cap,stop,{==},fit)
    case Grammar.Minus{}: exp_digits_at(45,d,tail,o,n,lim,cap,stop,{==},fit)

def exp_miss(s: String,+o: U32,+n: Nat,free: no_exp(s)) ->
    {J.exp(P.Cur{s,o,n}) == P.Ok{None{},P.Cur{s,o,n}} : P.Res<Lex.Exponent()>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: Lex.exponent_miss(h,t,o,n,free)

def exponent_text(e: Grammar.Exponent) -> String:
  Model.byte.text(Grammar.exponent(e))

def exponent_value(e: Grammar.Exponent) -> Lex.Exponent():
  match e:
    case Grammar.NoExponent{}: None{}
    case Grammar.Exponent{Grammar.Lower{},s,d}: Some{(101,(sign_value(s),digit_text(d)))}
    case Grammar.Exponent{Grammar.Upper{},s,d}: Some{(69,(sign_value(s),digit_text(d)))}

def exponent_at(+h: U32,+s: Grammar.Sign,+d: Grammar.Digits,+tail: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),tag: {J.is_e(h) == True{} : Bool},
    fit: N.lt(Nat.add(U32.to_nat(o),1n+String.length(signed_text(s,d))),lim)) ->
    {J.exp(P.Cur{SCon{Chr{h},signed_text(s,d) ++ tail},o,n}) ==
      P.Ok{Some{(h,(sign_value(s),digit_text(d)))},Token.advance(signed_text(s,d),tail,U32.add(o,1),P.dec(n))} : P.Res<Lex.Exponent()>}:
  +p = signed_text(s,d)
  +j = U32.add(o,1)
  +left = P.dec(n)
  Lex.exponent_hit(h,p ++ tail,o,n,Token.advance(p,tail,j,left),(sign_value(s),digit_text(d)),tag,
    exp_digits(s,d,tail,j,left,lim,cap,stop,tail_room(o,String.length(p),lim,cap,fit)))

def exponent_span(e: Grammar.Exponent,+tail: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),free: no_exp(tail),fit: N.lt(Nat.add(U32.to_nat(o),String.length(exponent_text(e))),lim)) ->
    {J.exp(P.Cur{exponent_text(e) ++ tail,o,n}) ==
      P.Ok{exponent_value(e),Token.advance(exponent_text(e),tail,o,n)} : P.Res<Lex.Exponent()>}:
  match e:
    case Grammar.NoExponent{}: exp_miss(tail,o,n,free)
    case Grammar.Exponent{Grammar.Lower{},s,d}: exponent_at(101,s,d,tail,o,n,lim,cap,stop,{==},fit)
    case Grammar.Exponent{Grammar.Upper{},s,d}: exponent_at(69,s,d,tail,o,n,lim,cap,stop,{==},fit)

def length_append(p: String,+s: String) -> {String.length(p ++ s) == Nat.add(String.length(p),String.length(s)) : Nat}:
  match p:
    case SNil{}: {==}
    case SCon{h,t}:
      Equal.cong(Nat,Nat,n => 1n+n,String.length(t ++ s),Nat.add(String.length(t),String.length(s)),length_append(t,s))

def prefix_room(+p: String,+s: String,+o: U32,+lim: Nat,fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim)) ->
    N.lt(Nat.add(U32.to_nat(o),String.length(p)),lim):
  +x = U32.to_nat(o)
  +k = String.length(p)
  +l = String.length(s)
  +room : N.lt(Nat.add(x,Nat.add(k,l)),lim) = (%length_append(p,s) : N.lt(Nat.add(x,_),lim); fit)
  N.lt_of_le_of_lt(Nat.add(x,k),Nat.add(x,Nat.add(k,l)),lim,N.add_le_add_left(k,Nat.add(k,l),x,N.le_add_right(k,l)),room)

def fit_after(+p: String,+s: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim)) ->
    N.lt(Nat.add(U32.to_nat(P.off(Token.advance(p,s,o,n))),String.length(s)),lim):
  +x = U32.to_nat(o)
  +k = String.length(p)
  +l = String.length(s)
  +j = U32.to_nat(P.off(Token.advance(p,s,o,n)))
  +pre : N.lt(Nat.add(k,x),lim) = (%N.add_comm(x,k) : N.lt(_,lim); prefix_room(p,s,o,lim,fit))
  %Equal.sym(Nat,j,Nat.add(k,x),Cursor.advance_nat(p,s,o,n,lim,cap,pre)) : N.lt(Nat.add(_,l),lim)
  %N.add_comm(x,k) : N.lt(Nat.add(_,l),lim)
  %Equal.sym(Nat,Nat.add(Nat.add(x,k),l),Nat.add(x,Nat.add(k,l)),N.add_assoc(x,k,l)) : N.lt(_,lim)
  %length_append(p,s) : N.lt(Nat.add(x,_),lim)
  fit

def place(+s: String,+c: P.Cur) -> P.Cur:
  P.Cur{s,P.off(c),P.fuel(c)}

def advance_from(+p: String,+s: String,+c: P.Cur) -> P.Cur:
  Token.advance(p,s,P.off(c),P.fuel(c))

def at_tail(p: String,+s: String,+o: U32,+n: Nat) -> {Token.advance(p,s,o,n) == place(s,Token.advance(p,s,o,n)) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{h,t}: at_tail(t,s,U32.add(o,1),P.dec(n))

def advance_append(a: String,+b: String,+s: String,+o: U32,+n: Nat) ->
    {Token.advance(a ++ b,s,o,n) == advance_from(b,s,Token.advance(a,b ++ s,o,n)) : P.Cur}:
  match a:
    case SNil{}: {==}
    case SCon{c,t}: advance_append(t,b,s,U32.add(o,1),P.dec(n))

def end3(+a: String,+b: String,+c: String,+s: String,+o: U32,+n: Nat) -> P.Cur:
  advance_from(c,s,advance_from(b,c ++ s,Token.advance(a,b ++ (c ++ s),o,n)))

def advance_three(a: String,+b: String,+c: String,+s: String,+o: U32,+n: Nat) ->
    {Token.advance(a ++ (b ++ c),s,o,n) == end3(a,b,c,s,o,n) : P.Cur}:
  match a:
    case SNil{}: advance_append(b,c,s,o,n)
    case SCon{h,t}: advance_three(t,b,c,s,U32.add(o,1),P.dec(n))

def after_exponent(e: Grammar.Exponent,+tail: String,stop: Token.Stopped(~J.is_digit,tail)) ->
    Token.Stopped(~J.is_digit,exponent_text(e) ++ tail):
  match e:
    case Grammar.NoExponent{}: stop
    case Grammar.Exponent{Grammar.Lower{},s,d}: {==}
    case Grammar.Exponent{Grammar.Upper{},s,d}: {==}

def exponent_no_dot(e: Grammar.Exponent,+tail: String,free: no_dot(tail)) -> no_dot(exponent_text(e) ++ tail):
  match e:
    case Grammar.NoExponent{}: free
    case Grammar.Exponent{Grammar.Lower{},s,d}: {==}
    case Grammar.Exponent{Grammar.Upper{},s,d}: {==}

def after_integer(f: Grammar.Fraction,+e: Grammar.Exponent,+tail: String,stop: Token.Stopped(~J.is_digit,tail)) ->
    Token.Stopped(~J.is_digit,fraction_text(f) ++ (exponent_text(e) ++ tail)):
  match f:
    case Grammar.NoFraction{}: after_exponent(e,tail,stop)
    case Grammar.Fraction{d}: {==}

def fraction_stage(+f: Grammar.Fraction,+e: Grammar.Exponent,+tail: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    stop: Token.Stopped(~J.is_digit,tail),dot: no_dot(tail),fit: N.lt(Nat.add(U32.to_nat(o),String.length(fraction_text(f))),lim)) ->
    {J.frac(P.Cur{fraction_text(f) ++ (exponent_text(e) ++ tail),o,n}) ==
      P.Ok{fraction_value(f),Token.advance(fraction_text(f),exponent_text(e) ++ tail,o,n)} : P.Res<Maybe<&2,String>>}:
  fraction_span(f,exponent_text(e) ++ tail,o,n,lim,cap,after_exponent(e,tail,stop),exponent_no_dot(e,tail,dot),fit)

def body_text(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) -> String:
  integer_text(i) ++ (fraction_text(f) ++ exponent_text(e))

def body_join(+a: String,+b: String,+c: String,+tail: String,+o: U32,+n: Nat,+i: String,+f: Maybe<&2,String>,+e: Lex.Exponent(),
    hi: {J.int(P.Cur{a ++ (b ++ (c ++ tail)),o,n}) == P.Ok{i,Token.advance(a,b ++ (c ++ tail),o,n)} : P.Res<String>},
    hf: {J.frac(Token.advance(a,b ++ (c ++ tail),o,n)) == P.Ok{f,advance_from(b,c ++ tail,Token.advance(a,b ++ (c ++ tail),o,n))} :
      P.Res<Maybe<&2,String>>},
    he: {J.exp(advance_from(b,c ++ tail,Token.advance(a,b ++ (c ++ tail),o,n))) == P.Ok{e,end3(a,b,c,tail,o,n)} : P.Res<Lex.Exponent()>}) ->
    {J.num.body(P.Cur{(a ++ (b ++ c)) ++ tail,o,n}) == P.Ok{(i,(f,e)),Token.advance(a ++ (b ++ c),tail,o,n)} : P.Res<Lex.Parts()>}:
  +input = a ++ (b ++ (c ++ tail))
  +r = end3(a,b,c,tail,o,n)
  +mid1 = Token.advance(a,b ++ (c ++ tail),o,n)
  +mid2 = advance_from(b,c ++ tail,mid1)
  +assoc = Equal.trans(String,(a ++ (b ++ c)) ++ tail,a ++ ((b ++ c) ++ tail),input,Token.append_assoc(a,b ++ c,tail),
    Equal.cong(String,String,s => a ++ s,(b ++ c) ++ tail,b ++ (c ++ tail),Token.append_assoc(b,c,tail)))
  %Equal.sym(String,(a ++ (b ++ c)) ++ tail,input,assoc) :
    {J.num.body(P.Cur{_,o,n}) == P.Ok{(i,(f,e)),Token.advance(a ++ (b ++ c),tail,o,n)} : P.Res<Lex.Parts()>}
  %Equal.sym(P.Cur,Token.advance(a ++ (b ++ c),tail,o,n),r,advance_three(a,b,c,tail,o,n)) :
    {J.num.body(P.Cur{input,o,n}) == P.Ok{(i,(f,e)),_} : P.Res<Lex.Parts()>}
  Lex.parts(P.Cur{input,o,n},mid1,mid2,r,i,f,e,hi,hf,he)

def no_digit(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},r}: {J.is_digit(h) == False{} : Bool}

def digit_stop(s: String,h: no_digit(s)) -> Token.Stopped(~J.is_digit,s):
  match s:
    case SNil{}: h
    case SCon{Chr{c},r}: h

type Fence<-s: String> is Data:
  Fence{digit: no_digit(s),dot: no_dot(s),exp: no_exp(s)}

def body_span(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+tail: String,+o: U32,+n: Nat,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),fence: Fence<tail>,fit: N.lt(Nat.add(U32.to_nat(o),String.length(body_text(i,f,e) ++ tail)),lim)) ->
    {J.num.body(P.Cur{body_text(i,f,e) ++ tail,o,n}) ==
      P.Ok{(integer_text(i),(fraction_value(f),exponent_value(e))),Token.advance(body_text(i,f,e),tail,o,n)} : P.Res<Lex.Parts()>}:
  Fence{+nd,dot,ex} = fence
  +a = integer_text(i)
  +b = fraction_text(f)
  +c = exponent_text(e)
  +r = c ++ tail
  +s = b ++ r
  +m = Token.advance(a,s,o,n)
  +j = P.off(m)
  +jn = P.fuel(m)
  +q = Token.advance(b,r,j,jn)
  +k = P.off(q)
  +kn = P.fuel(q)
  +assoc = Equal.trans(String,(a ++ (b ++ c)) ++ tail,a ++ ((b ++ c) ++ tail),a ++ s,Token.append_assoc(a,b ++ c,tail),
    Equal.cong(String,String,x => a ++ x,(b ++ c) ++ tail,s,Token.append_assoc(b,c,tail)))
  +full : N.lt(Nat.add(U32.to_nat(o),String.length(a ++ s)),lim) = (%assoc : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +left : N.lt(Nat.add(U32.to_nat(j),String.length(s)),lim) = fit_after(a,s,o,n,lim,cap,full)
  +right : N.lt(Nat.add(U32.to_nat(k),String.length(r)),lim) = fit_after(b,r,j,jn,lim,cap,left)
  +ih = integer_span(i,s,o,n,lim,cap,after_integer(f,e,tail,digit_stop(tail,nd)),prefix_room(a,s,o,lim,full))
  +fh = Equal.trans(P.Res<Maybe<&2,String>>,J.frac(m),J.frac(place(s,m)),P.Ok{fraction_value(f),q},
    Equal.cong(P.Cur,P.Res<Maybe<&2,String>>,J.frac,m,place(s,m),at_tail(a,s,o,n)),
    fraction_stage(f,e,tail,j,jn,lim,cap,digit_stop(tail,nd),dot,prefix_room(b,r,j,lim,left)))
  +eh = Equal.trans(P.Res<Lex.Exponent()>,J.exp(q),J.exp(place(r,q)),P.Ok{exponent_value(e),Token.advance(c,tail,k,kn)},
    Equal.cong(P.Cur,P.Res<Lex.Exponent()>,J.exp,q,place(r,q),at_tail(b,r,j,jn)),
    exponent_span(e,tail,k,kn,lim,cap,digit_stop(tail,nd),ex,prefix_room(c,tail,k,lim,right)))
  body_join(a,b,c,tail,o,n,integer_text(i),fraction_value(f),exponent_value(e),ih,fh,eh)

def text_join(xs: List<&2,U32>,+ys: List<&2,U32>) ->
    {Model.byte.text(List.append(&2,U32,xs,ys)) == Model.byte.text(List.append(&2,U32,xs,Nil{})) ++ Model.byte.text(ys) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      Equal.cong(String,String,s => SCon{Chr{h},s},Model.byte.text(List.append(&2,U32,t,ys)),
        Model.byte.text(List.append(&2,U32,t,Nil{})) ++ Model.byte.text(ys),text_join(t,ys))

def digits_join(d: Grammar.Digits,+r: List<&2,U32>) ->
    {Model.byte.text(Grammar.digits(d,r)) == digit_text(d) ++ Model.byte.text(r) : String}:
  Grammar.Digits{+h,+t,yes,more} = d
  Equal.cong(String,String,s => SCon{Chr{h},s},Model.byte.text(List.append(&2,U32,t,r)),
    Model.byte.text(List.append(&2,U32,t,Nil{})) ++ Model.byte.text(r),text_join(t,r))

def fraction_join(f: Grammar.Fraction,+r: List<&2,U32>) ->
    {Model.byte.text(Grammar.fraction(f,r)) == fraction_text(f) ++ Model.byte.text(r) : String}:
  match f:
    case Grammar.NoFraction{}: {==}
    case Grammar.Fraction{+d}:
      Equal.cong(String,String,s => SCon{Chr{46},s},Model.byte.text(Grammar.digits(d,r)),digit_text(d) ++ Model.byte.text(r),digits_join(d,r))

def integer_join(i: Grammar.Integer,+r: List<&2,U32>) ->
    {Model.byte.text(Grammar.integer(i,r)) == integer_text(i) ++ Model.byte.text(r) : String}:
  match i:
    case Grammar.IntZero{}: {==}
    case Grammar.Nonzero{+h,+t,yes,nz,more}:
      Equal.cong(String,String,s => SCon{Chr{h},s},Model.byte.text(List.append(&2,U32,t,r)),
        Model.byte.text(List.append(&2,U32,t,Nil{})) ++ Model.byte.text(r),text_join(t,r))

def packed_body(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) ->
    {Model.byte.text(Grammar.integer(i,Grammar.fraction(f,Grammar.exponent(e)))) == body_text(i,f,e) : String}:
  +r = Grammar.fraction(f,Grammar.exponent(e))
  Equal.trans(String,Model.byte.text(Grammar.integer(i,r)),integer_text(i) ++ Model.byte.text(r),body_text(i,f,e),
    integer_join(i,r),Equal.cong(String,String,t => integer_text(i) ++ t,Model.byte.text(r),fraction_text(f) ++ exponent_text(e),
      fraction_join(f,Grammar.exponent(e))))

def number_text(negative: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) -> String:
  match negative:
    case False{}: body_text(i,f,e)
    case True{}: SCon{Chr{45},body_text(i,f,e)}

def same_text(negative: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) ->
    {Model.byte.text(Grammar.signed(negative,i,Grammar.fraction(f,Grammar.exponent(e)))) == number_text(negative,i,f,e) : String}:
  match negative:
    case False{}: packed_body(i,f,e)
    case True{}:
      Equal.cong(String,String,s => SCon{Chr{45},s},Model.byte.text(Grammar.integer(i,Grammar.fraction(f,Grammar.exponent(e)))),
        body_text(i,f,e),packed_body(i,f,e))

def spelled(n: Grammar.Number) -> String:
  Grammar.Number{neg,i,f,e} = n
  number_text(neg,i,f,e)

def same_spelling(n: Grammar.Number) -> {Model.byte.text(Grammar.render(n)) == spelled(n) : String}:
  Grammar.Number{neg,i,f,e} = n
  same_text(neg,i,f,e)

def minus_miss(i: Grammar.Integer,+s: String,+o: U32,+n: Nat) ->
    {P.opt(~U32,~(f => P.char(45,f)),P.Cur{integer_text(i) ++ s,o,n}) ==
      P.Ok{None{},P.Cur{integer_text(i) ++ s,o,n}} : P.Res<Maybe<&2,U32>>}:
  match i:
    case Grammar.IntZero{}: Lex.minus_miss(48,s,o,n,{==})
    case Grammar.Nonzero{+h,t,ok,nz,more}:
      Lex.minus_miss(h,Model.byte.text(List.append(&2,U32,t,Nil{})) ++ s,o,n,Grammar.digit_not(h,45,{==},Grammar.digit_lo(h,ok)))

def minus_miss_body(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+tail: String,+o: U32,+n: Nat) ->
    {P.opt(~U32,~(p => P.char(45,p)),P.Cur{body_text(i,f,e) ++ tail,o,n}) ==
      P.Ok{None{},P.Cur{body_text(i,f,e) ++ tail,o,n}} : P.Res<Maybe<&2,U32>>}:
  +a = integer_text(i)
  +b = fraction_text(f) ++ exponent_text(e)
  %Equal.sym(String,(a ++ b) ++ tail,a ++ (b ++ tail),Token.append_assoc(a,b,tail)) :
    {P.opt(~U32,~(p => P.char(45,p)),P.Cur{_,o,n}) == P.Ok{None{},P.Cur{_,o,n}} : P.Res<Maybe<&2,U32>>}
  minus_miss(i,b ++ tail,o,n)

def parts_value(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) -> Lex.Parts():
  (integer_text(i),(fraction_value(f),exponent_value(e)))

def token_span(negative: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+tail: String,+o: U32,+n: Nat,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),fence: Fence<tail>,
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(number_text(negative,i,f,e) ++ tail)),lim)) ->
    {J.num(P.Cur{number_text(negative,i,f,e) ++ tail,o,n}) ==
      P.Ok{number_text(negative,i,f,e),Token.advance(number_text(negative,i,f,e),tail,o,n)} : P.Res<String>}:
  match negative:
    case False{}:
      +b = body_text(i,f,e)
      +body_input = b ++ tail
      +v = parts_value(i,f,e)
      +end = Token.advance(b,tail,o,n)
      Lex.num_at(b,tail,o,n,P.Cur{body_input,o,n},end,None{},v,minus_miss_body(i,f,e,tail,o,n),
        body_span(i,f,e,tail,o,n,lim,cap,fence,fit),
        Cursor.distance(b,tail,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(b)),lim,L.pow2(32n),prefix_room(b,tail,o,lim,fit),cap)))
    case True{}:
      +b = body_text(i,f,e)
      +body_input = b ++ tail
      +v = parts_value(i,f,e)
      +w : String = SCon{Chr{45},b}
      +j = U32.add(o,1)
      +left = P.dec(n)
      +end = Token.advance(b,tail,j,left)
      Lex.num_at(w,tail,o,n,P.Cur{body_input,j,left},end,Some{45},v,Lex.minus_hit(body_input,o,n),
        body_span(i,f,e,tail,j,left,lim,cap,fence,tail_room(o,String.length(body_input),lim,cap,fit)),
        Cursor.distance(w,tail,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(w)),lim,L.pow2(32n),prefix_room(w,tail,o,lim,fit),cap)))

def grammar_span(+number: Grammar.Number,+tail: String,+o: U32,+n: Nat,+lim: Nat,
    cap: N.le(lim,L.pow2(32n)),fence: Fence<tail>,fit: N.lt(Nat.add(U32.to_nat(o),String.length(Model.byte.text(Grammar.render(number)) ++ tail)),lim)) ->
    {J.num(P.Cur{Model.byte.text(Grammar.render(number)) ++ tail,o,n}) ==
      P.Ok{Model.byte.text(Grammar.render(number)),Token.advance(Model.byte.text(Grammar.render(number)),tail,o,n)} : P.Res<String>}:
  Grammar.Number{+neg,+i,+f,+e} = number
  +r = Model.byte.text(Grammar.render(Grammar.Number{neg,i,f,e}))
  +s = number_text(neg,i,f,e)
  +eq = same_text(neg,i,f,e)
  %Equal.sym(String,r,s,eq) : {J.num(P.Cur{_ ++ tail,o,n}) == P.Ok{_,Token.advance(_,tail,o,n)} : P.Res<String>}
  token_span(neg,i,f,e,tail,o,n,lim,cap,fence,(%eq : N.lt(Nat.add(U32.to_nat(o),String.length(_ ++ tail)),lim); fit))

def above_digit(eq: Bool,+h: U32,+c: U32,e: {U32.is_eq(h,c) == eq : Bool},hi: N.le(U32.to_nat(h),57n),
    big: N.lt(57n,U32.to_nat(c))) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +z = Word.u32_eq_true(h,c,e)
      +bad : N.le(U32.to_nat(c),57n) = (%z : N.le(U32.to_nat(_),57n); hi)
      Empty.absurd({True{} == False{} : Bool},N.lt_irrefl(57n)(N.lt_of_lt_of_le(57n,U32.to_nat(c),57n,big,bad)))

def high_digit(+h: U32,+c: U32,+hi: N.le(U32.to_nat(h),57n),big: N.lt(57n,U32.to_nat(c))) ->
    {U32.is_eq(h,c) == False{} : Bool}:
  above_digit(U32.is_eq(h,c),h,c,{==},hi,big)

def no_whitespace(+h: U32,+a: {U32.is_eq(h,32) == False{} : Bool},+b: {U32.is_eq(h,9) == False{} : Bool},
    +c: {U32.is_eq(h,10) == False{} : Bool},+d: {U32.is_eq(h,13) == False{} : Bool}) -> {J.is_ws(h) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(h,32),False{},a) : {Bool.or(_,Bool.or(U32.is_eq(h,9),Bool.or(U32.is_eq(h,10),U32.is_eq(h,13)))) == False{} : Bool}
  %Equal.sym(Bool,U32.is_eq(h,9),False{},b) : {Bool.or(_,Bool.or(U32.is_eq(h,10),U32.is_eq(h,13))) == False{} : Bool}
  %Equal.sym(Bool,U32.is_eq(h,10),False{},c) : {Bool.or(_,U32.is_eq(h,13)) == False{} : Bool}
  d

def open_at(+h: U32,+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    ws: {J.is_ws(h) == False{} : Bool},a: {U32.is_eq(h,91) == False{} : Bool},b: {U32.is_eq(h,123) == False{} : Bool},
    k: {U32.is_eq(h,110) == False{} : Bool},t: {U32.is_eq(h,116) == False{} : Bool},
    f: {U32.is_eq(h,102) == False{} : Bool},q: {U32.is_eq(h,34) == False{} : Bool},
    num: {J.num(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},tail},o,n}
  Leaf.open_leaf(c,c,end,"",J.Num{v},o,P.quote("["),o,P.quote("{"),
    Token.scan_empty(~J.is_ws,SCon{Chr{h},tail},o,n,ws),Leaf.arr_miss(h,tail,o,n,a),Leaf.obj_miss(h,tail,o,n,b),
    Leaf.number_at(h,tail,o,n,v,end,k,t,f,q,num))

def open_digit(+h: U32,+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,+ok: {Ref.digit(h) == True{} : Bool},
    num: {J.num(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  +lo = Grammar.digit_lo(h,ok)
  +hi : N.le(U32.to_nat(h),57n) = (%L.u32_is_le_nat(h,57) : {_ == True{} : Bool};
    Shared.and.right(U32.is_le(48,h),U32.is_le(h,57),ok))
  open_at(h,tail,o,n,v,end,
    no_whitespace(h,Grammar.digit_not(h,32,{==},lo),Grammar.digit_not(h,9,{==},lo),Grammar.digit_not(h,10,{==},lo),Grammar.digit_not(h,13,{==},lo)),
    high_digit(h,91,hi,{==}),high_digit(h,123,hi,{==}),high_digit(h,110,hi,{==}),high_digit(h,116,hi,{==}),
    high_digit(h,102,hi,{==}),Grammar.digit_not(h,34,{==},lo),num)

def open_integer(i: Grammar.Integer,+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    num: {J.num(P.Cur{integer_text(i) ++ tail,o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{integer_text(i) ++ tail,o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  match i:
    case Grammar.IntZero{}: open_digit(48,tail,o,n,v,end,{==},num)
    case Grammar.Nonzero{+h,t,ok,nz,more}:
      open_digit(h,Model.byte.text(List.append(&2,U32,t,Nil{})) ++ tail,o,n,v,end,ok,num)

def open_number(neg: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    num: {J.num(P.Cur{number_text(neg,i,f,e),o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{number_text(neg,i,f,e),o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  match neg:
    case False{}: open_integer(i,fraction_text(f) ++ exponent_text(e),o,n,v,end,num)
    case True{}: open_at(45,body_text(i,f,e),o,n,v,end,{==},{==},{==},{==},{==},{==},{==},num)

def body_nonempty(i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) ->
    N.lt(0n,String.length(body_text(i,f,e))):
  match i:
    case Grammar.IntZero{}: {==}
    case Grammar.Nonzero{h,t,ok,nz,more}: {==}

def nonempty(neg: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent) ->
    N.lt(0n,String.length(number_text(neg,i,f,e))):
  match neg:
    case False{}: body_nonempty(i,f,e)
    case True{}: {==}

def progress(+s: String,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(String.length(s),lim),
    more: N.lt(0n,String.length(s))) -> {U32.is_lt(0,P.off(Token.advance(s,SNil{},0,n))) == True{} : Bool}:
  +j = P.off(Token.advance(s,SNil{},0,n))
  +k = String.length(s)
  +eq = Cursor.advance_nat(s,SNil{},0,n,lim,cap,(%Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : N.lt(_,lim); fit))
  %Equal.sym(Bool,U32.is_lt(0,j),Nat.is_lt(0n,U32.to_nat(j)),L.u32_is_lt_nat(0,j)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(j),Nat.add(k,0n),eq) : {Nat.is_lt(0n,_) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : {Nat.is_lt(0n,_) == True{} : Bool}
  more

def finish(+s: String,+at: U32,+n: Nat,
    open: {J.open(P.start(s)) == P.Ok{P.Leaf{J.Num{s}},P.Cur{SNil{},at,n}} : P.Res<P.Step<J.Val,J.Fr>>},
    go: {U32.is_lt(0,at) == True{} : Bool}) -> {J.parse(s) == Some{J.Num{s}} : Maybe<&2,J.Val>}:
  +c = P.start(s)
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,r => J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,r)),J.value(c),
    P.Ok{J.Num{s},P.Cur{SNil{},at,n}},Driver.value_leaf(c,J.Num{s},at,n,open,go))

def finish_at(+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(String.length(s),lim),more: N.lt(0n,String.length(s)),
    opened: {J.open(P.start(s)) == P.Ok{P.Leaf{J.Num{s}},Token.advance(s,SNil{},0,String.length(s))} : P.Res<P.Step<J.Val,J.Fr>>}) ->
    {J.parse(s) == Some{J.Num{s}} : Maybe<&2,J.Val>}:
  +end = Token.advance(s,SNil{},0,String.length(s))
  +j = P.off(end)
  +n = P.fuel(end)
  finish(s,j,n,Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.start(s)),P.Ok{P.Leaf{J.Num{s}},end},
    P.Ok{P.Leaf{J.Num{s}},place(SNil{},end)},opened,
    Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,c => P.Ok{P.Leaf{J.Num{s}},c},end,place(SNil{},end),at_tail(s,SNil{},0,String.length(s)))),
    progress(s,String.length(s),lim,cap,fit,more))

def document_at(+neg: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),+fit: N.lt(String.length(number_text(neg,i,f,e)),lim)) ->
    {J.parse(number_text(neg,i,f,e)) == Some{J.Num{number_text(neg,i,f,e)}} : Maybe<&2,J.Val>}:
  +s = number_text(neg,i,f,e)
  +n = String.length(s)
  +end = Token.advance(s,SNil{},0,n)
  +same = Token.append_empty(s)
  +num : {J.num(P.Cur{s,0,n}) == P.Ok{s,end} : P.Res<String>} =
    (%same : {J.num(P.Cur{_,0,n}) == P.Ok{s,end} : P.Res<String>}
     token_span(neg,i,f,e,SNil{},0,n,lim,cap,Fence{Unit{},Unit{},Unit{}},
       (%Equal.sym(String,s ++ SNil{},s,same) : N.lt(String.length(_),lim); fit)))
  finish_at(s,lim,cap,fit,nonempty(neg,i,f,e),open_number(neg,i,f,e,0,n,s,end,num))

def document(+number: Grammar.Number,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(String.length(Model.byte.text(Grammar.render(number))),lim)) ->
    {J.parse(Model.byte.text(Grammar.render(number))) == Some{J.Num{Model.byte.text(Grammar.render(number))}} : Maybe<&2,J.Val>}:
  Grammar.Number{+neg,+i,+f,+e} = number
  +s = number_text(neg,i,f,e)
  +r = Model.byte.text(Grammar.render(Grammar.Number{neg,i,f,e}))
  +eq = same_text(neg,i,f,e)
  %Equal.sym(String,r,s,eq) : {J.parse(_) == Some{J.Num{_}} : Maybe<&2,J.Val>}
  document_at(neg,i,f,e,lim,cap,(%eq : N.lt(String.length(_),lim); fit))
