import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-number-lex-proof.bend as Lex
import ./json-number-string-proof.bend as S
import ./json-number-input-proof.bend as Input
import ./json-number-grammar-proof.bend as Grammar
import ./json-hex-proof.bend as Cursor
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def integer(i: Grammar.Integer,+s: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(S.integer_text(i))),lim),stop: Input.int_stop(i,s)) ->
    {J.int(P.Cur{S.integer_text(i) ++ s,o,n}) == P.Ok{S.integer_text(i),Token.advance(S.integer_text(i),s,o,n)} : P.Res<String>}:
  match i:
    case Grammar.IntZero{}: S.leading_zero(n,o,s)
    case Grammar.Nonzero{+h,+t,+yes,+nz,+more}:
      S.integer_span(Grammar.Nonzero{h,t,yes,nz,more},s,o,n,lim,cap,S.digit_stop(s,stop),fit)

def fraction(f: Grammar.Fraction,+s: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(S.fraction_text(f))),lim),stop: Input.frac_stop(f,s)) ->
    {J.frac(P.Cur{S.fraction_text(f) ++ s,o,n}) ==
      P.Ok{S.fraction_value(f),Token.advance(S.fraction_text(f),s,o,n)} : P.Res<Maybe<&2,String>>}:
  match f:
    case Grammar.NoFraction{}: S.fraction_miss(s,o,n,stop)
    case Grammar.Fraction{+d}:
      +p = S.digit_text(d)
      +at = U32.add(o,1)
      +left = P.dec(n)
      Lex.frac_hit(p ++ s,o,n,Token.advance(p,s,at,left),p,
        S.digit_span(d,s,at,left,lim,cap,S.digit_stop(s,stop),S.tail_room(o,String.length(p),lim,cap,fit)))

def exponent(e: Grammar.Exponent,+s: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(S.exponent_text(e))),lim),stop: Input.exp_stop(e,s)) ->
    {J.exp(P.Cur{S.exponent_text(e) ++ s,o,n}) ==
      P.Ok{S.exponent_value(e),Token.advance(S.exponent_text(e),s,o,n)} : P.Res<Lex.Exponent()>}:
  match e:
    case Grammar.NoExponent{}: S.exp_miss(s,o,n,stop)
    case Grammar.Exponent{Grammar.Lower{},sig,d}: S.exponent_at(101,sig,d,s,o,n,lim,cap,S.digit_stop(s,stop),{==},fit)
    case Grammar.Exponent{Grammar.Upper{},sig,d}: S.exponent_at(69,sig,d,s,o,n,lim,cap,S.digit_stop(s,stop),{==},fit)

def append_three(+a: String,+b: String,+c: String,+tail: String) ->
    {(a ++ (b ++ c)) ++ tail == a ++ (b ++ (c ++ tail)) : String}:
  Equal.trans(String,(a ++ (b ++ c)) ++ tail,a ++ ((b ++ c) ++ tail),a ++ (b ++ (c ++ tail)),Token.append_assoc(a,b ++ c,tail),
    Equal.cong(String,String,x => a ++ x,(b ++ c) ++ tail,b ++ (c ++ tail),Token.append_assoc(b,c,tail)))

def spelling(+s: String,+a: String,+b: String,+c: String,+z: String,+y: String,+x: String,
    i: {s == a ++ z : String},f: {z == b ++ y : String},e: {y == c ++ x : String}) -> {s == (a ++ (b ++ c)) ++ x : String}:
  +t = a ++ (b ++ (c ++ x))
  +r = (a ++ (b ++ c)) ++ x
  Equal.trans(String,s,t,r,Equal.trans(String,s,a ++ z,t,i,Equal.cong(String,String,p => a ++ p,z,b ++ (c ++ x),
    Equal.trans(String,z,b ++ y,b ++ (c ++ x),f,Equal.cong(String,String,p => b ++ p,y,c ++ x,e)))),
    Equal.sym(String,r,t,append_three(a,b,c,x)))

def body(+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+s: String,+o: U32,+n: Nat,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),fit: N.lt(Nat.add(U32.to_nat(o),String.length(S.body_text(i,f,e) ++ s)),lim),
    hi: Input.int_stop(i,S.fraction_text(f) ++ (S.exponent_text(e) ++ s)),
    hf: Input.frac_stop(f,S.exponent_text(e) ++ s),he: Input.exp_stop(e,s)) ->
    {J.num.body(P.Cur{S.body_text(i,f,e) ++ s,o,n}) ==
      P.Ok{S.parts_value(i,f,e),Token.advance(S.body_text(i,f,e),s,o,n)} : P.Res<Lex.Parts()>}:
  +a = S.integer_text(i)
  +b = S.fraction_text(f)
  +c = S.exponent_text(e)
  +r = c ++ s
  +t = b ++ r
  +m = Token.advance(a,t,o,n)
  +j = P.off(m)
  +jn = P.fuel(m)
  +q = Token.advance(b,r,j,jn)
  +k = P.off(q)
  +kn = P.fuel(q)
  +full : N.lt(Nat.add(U32.to_nat(o),String.length(a ++ t)),lim) = (%append_three(a,b,c,s) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +left : N.lt(Nat.add(U32.to_nat(j),String.length(t)),lim) = S.fit_after(a,t,o,n,lim,cap,full)
  +right : N.lt(Nat.add(U32.to_nat(k),String.length(r)),lim) = S.fit_after(b,r,j,jn,lim,cap,left)
  +ih = integer(i,t,o,n,lim,cap,S.prefix_room(a,t,o,lim,full),hi)
  +fh = Equal.trans(P.Res<Maybe<&2,String>>,J.frac(m),J.frac(S.place(t,m)),P.Ok{S.fraction_value(f),q},
    Equal.cong(P.Cur,P.Res<Maybe<&2,String>>,J.frac,m,S.place(t,m),S.at_tail(a,t,o,n)),
    fraction(f,r,j,jn,lim,cap,S.prefix_room(b,r,j,lim,left),hf))
  +eh = Equal.trans(P.Res<Lex.Exponent()>,J.exp(q),J.exp(S.place(r,q)),P.Ok{S.exponent_value(e),Token.advance(c,s,k,kn)},
    Equal.cong(P.Cur,P.Res<Lex.Exponent()>,J.exp,q,S.place(r,q),S.at_tail(b,r,j,jn)),
    exponent(e,s,k,kn,lim,cap,S.prefix_room(c,s,k,lim,right),he))
  S.body_join(a,b,c,s,o,n,S.integer_text(i),S.fraction_value(f),S.exponent_value(e),ih,fh,eh)

def good(negative: Bool,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+s: String,+o: U32,+n: Nat,
    +lim: Nat,+cap: N.le(lim,L.pow2(32n)),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(S.number_text(negative,i,f,e) ++ s)),lim),
    hi: Input.int_stop(i,S.fraction_text(f) ++ (S.exponent_text(e) ++ s)),
    hf: Input.frac_stop(f,S.exponent_text(e) ++ s),he: Input.exp_stop(e,s)) ->
    {J.num(P.Cur{S.number_text(negative,i,f,e) ++ s,o,n}) ==
      P.Ok{S.number_text(negative,i,f,e),Token.advance(S.number_text(negative,i,f,e),s,o,n)} : P.Res<String>}:
  match negative:
    case False{}:
      +p = S.body_text(i,f,e)
      +end = Token.advance(p,s,o,n)
      Lex.num_at(p,s,o,n,P.Cur{p ++ s,o,n},end,None{},S.parts_value(i,f,e),S.minus_miss_body(i,f,e,s,o,n),
        body(i,f,e,s,o,n,lim,cap,fit,hi,hf,he),
        Cursor.distance(p,s,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(p)),lim,L.pow2(32n),S.prefix_room(p,s,o,lim,fit),cap)))
    case True{}:
      +p = S.body_text(i,f,e)
      +w : String = SCon{Chr{45},p}
      +at = U32.add(o,1)
      +left = P.dec(n)
      +end = Token.advance(w,s,o,n)
      Lex.num_at(w,s,o,n,P.Cur{p ++ s,at,left},end,Some{45},S.parts_value(i,f,e),Lex.minus_hit(p ++ s,o,n),
        body(i,f,e,s,at,left,lim,cap,S.tail_room(o,String.length(p ++ s),lim,cap,fit),hi,hf,he),
        Cursor.distance(w,s,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(w)),lim,L.pow2(32n),S.prefix_room(w,s,o,lim,fit),cap)))

def whole_spelling(neg: Bool,+s: String,+b: String,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+rest: String,
    first: {s == Input.minus_prefix(neg,b) : String},parts: {b == S.body_text(i,f,e) ++ rest : String}) ->
    {s == S.number_text(neg,i,f,e) ++ rest : String}:
  match neg:
    case False{}: Equal.trans(String,s,b,S.body_text(i,f,e) ++ rest,first,parts)
    case True{}:
      Equal.trans(String,s,SCon{Chr{45},b},SCon{Chr{45},S.body_text(i,f,e) ++ rest},first,
        Equal.cong(String,String,x => SCon{Chr{45},x},b,S.body_text(i,f,e) ++ rest,parts))

def observed(+neg: Bool,+s: String,+b: String,+i: Grammar.Integer,+f: Grammar.Fraction,+e: Grammar.Exponent,+a: String,+r: String,+tail: String,
    +o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),
    sign: {s == Input.minus_prefix(neg,b) : String},ei: {b == S.integer_text(i) ++ a : String},+ef: {a == S.fraction_text(f) ++ r : String},
    +ee: {r == S.exponent_text(e) ++ tail : String},hi: Input.int_stop(i,a),hf: Input.frac_stop(f,r),he: Input.exp_stop(e,tail)) ->
    {J.num(P.Cur{s,o,n}) == P.Ok{S.number_text(neg,i,f,e),Token.advance(S.number_text(neg,i,f,e),tail,o,n)} : P.Res<String>}:
  +p = S.number_text(neg,i,f,e)
  +q = S.fraction_text(f) ++ (S.exponent_text(e) ++ tail)
  +a_end = Equal.trans(String,a,S.fraction_text(f) ++ r,q,ef,
    Equal.cong(String,String,x => S.fraction_text(f) ++ x,r,S.exponent_text(e) ++ tail,ee))
  +b_end = spelling(b,S.integer_text(i),S.fraction_text(f),S.exponent_text(e),a,r,tail,ei,ef,ee)
  +all = whole_spelling(neg,s,b,i,f,e,tail,sign,b_end)
  %Equal.sym(String,s,p ++ tail,all) : {J.num(P.Cur{_,o,n}) == P.Ok{p,Token.advance(p,tail,o,n)} : P.Res<String>}
  good(neg,i,f,e,tail,o,n,lim,cap,(%all : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit),
    (%a_end : Input.int_stop(i,_); hi),(%ee : Input.frac_stop(f,_); hf),he)
