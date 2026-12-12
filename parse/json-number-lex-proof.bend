import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-hex-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def first_digit(~first: @+c: U32 -> Bool,+h: U32,+s: String,+o: U32,+n: Nat,ok: {first(h) == True{} : Bool}) ->
    {P.satisfy(~first,"digit",P.Cur{SCon{Chr{h},s},o,n}) == P.Ok{h,P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<U32>}:
  %Equal.sym(Bool,first(h),True{},ok) :
    {P.satisfy.if(_,h,s,o,n,"digit") == P.Ok{h,P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<U32>}
  {==}

def digit_seq(~first: @+c: U32 -> Bool,+h: U32,+digits: String,+tail: String,+o: U32,+n: Nat,
    begin: {first(h) == True{} : Bool},rest: Token.All(~J.is_digit,digits),stop: Token.Stopped(~J.is_digit,tail)) ->
    {P.seq(~U32,~String,~(e => P.satisfy(~first,"digit",e)),~(e => P.take_while(~J.is_digit,e)),P.Cur{SCon{Chr{h},digits ++ tail},o,n}) ==
      P.Ok{(h,digits),Token.advance(SCon{Chr{h},digits},tail,o,n)} : P.Res<P.Both(U32,String)>}:
  +s = digits ++ tail
  +mid : P.Cur = P.Cur{s,U32.add(o,1),P.dec(n)}
  +end = Token.advance(digits,tail,U32.add(o,1),P.dec(n))
  %Equal.sym(P.Res<U32>,P.satisfy(~first,"digit",P.Cur{SCon{Chr{h},s},o,n}),P.Ok{h,mid},first_digit(~first,h,s,o,n,begin)) :
    {P.seq.a(~U32,~String,~(e => P.take_while(~J.is_digit,e)),_) == P.Ok{(h,digits),end} : P.Res<P.Both(U32,String)>}
  Equal.cong(P.Res<String>,P.Res<P.Both(U32,String)>,r => P.seq.b(U32,String,h,r),P.take_while(~J.is_digit,mid),P.Ok{digits,end},
    Token.scan(~J.is_digit,digits,tail,U32.add(o,1),P.dec(n),rest,stop))

def run(~first: @+c: U32 -> Bool,+h: U32,+digits: String,+tail: String,+o: U32,+n: Nat,
    begin: {first(h) == True{} : Bool},rest: Token.All(~J.is_digit,digits),stop: Token.Stopped(~J.is_digit,tail),
    room: N.lt(Nat.add(U32.to_nat(o),String.length(SCon{Chr{h},digits})),L.pow2(32n))) ->
    {P.text(~P.Both(U32,String),~(d => P.seq(~U32,~String,~(e => P.satisfy(~first,"digit",e)),~(e => P.take_while(~J.is_digit,e)),d)),
      P.Cur{SCon{Chr{h},digits ++ tail},o,n}) == P.Ok{SCon{Chr{h},digits},Token.advance(SCon{Chr{h},digits},tail,o,n)} : P.Res<String>}:
  +w : String = SCon{Chr{h},digits}
  +end = Token.advance(w,tail,o,n)
  Cursor.text_ok(~P.Both(U32,String),~(d => P.seq(~U32,~String,~(e => P.satisfy(~first,"digit",e)),~(e => P.take_while(~J.is_digit,e)),d)),
    w ++ tail,o,n,end,(h,digits),w,digit_seq(~first,h,digits,tail,o,n,begin,rest,stop),Cursor.capture(w,tail,o,n,Cursor.distance(w,tail,o,n,room)))

def at_least_one(+h: U32,+digits: String,+tail: String,+o: U32,+n: Nat,
    begin: {J.is_digit(h) == True{} : Bool},rest: Token.All(~J.is_digit,digits),stop: Token.Stopped(~J.is_digit,tail),
    room: N.lt(Nat.add(U32.to_nat(o),String.length(SCon{Chr{h},digits})),L.pow2(32n))) ->
    {J.digits1(P.Cur{SCon{Chr{h},digits ++ tail},o,n}) == P.Ok{SCon{Chr{h},digits},Token.advance(SCon{Chr{h},digits},tail,o,n)} : P.Res<String>}:
  run(~J.is_digit,h,digits,tail,o,n,begin,rest,stop,room)

def int_zero(+tail: String,+o: U32,+n: Nat) ->
    {J.int(P.Cur{SCon{Chr{48},tail},o,n}) == P.Ok{"0",P.Cur{tail,U32.add(o,1),Nat.sub(n,1n)}} : P.Res<String>}:
  Equal.cong(String,P.Res<String>,s => P.Ok{"0",P.Cur{s,U32.add(o,1),Nat.sub(n,1n)}},String.drop(tail,0n),tail,Token.drop_zero(tail))

def zero_miss(+h: U32,+s: String,+o: U32,+n: Nat,b: {U32.is_eq(h,48) == False{} : Bool}) ->
    {P.lit("0",P.Cur{SCon{Chr{h},s},o,n}) == P.Err{o,P.quote("0")} : P.Res<String>}:
  %Equal.sym(Bool,U32.is_eq(h,48),False{},b) :
    {P.lit.if(String.starts_with.go.if("",s,_),"0",SCon{Chr{h},s},o,n) == P.Err{o,P.quote("0")} : P.Res<String>}
  {==}

def int_nonzero(+h: U32,+digits: String,+tail: String,+o: U32,+n: Nat,
    nz: {U32.is_eq(h,48) == False{} : Bool},begin: {J.is_digit1(h) == True{} : Bool},
    rest: Token.All(~J.is_digit,digits),stop: Token.Stopped(~J.is_digit,tail),
    room: N.lt(Nat.add(U32.to_nat(o),String.length(SCon{Chr{h},digits})),L.pow2(32n))) ->
    {J.int(P.Cur{SCon{Chr{h},digits ++ tail},o,n}) == P.Ok{SCon{Chr{h},digits},Token.advance(SCon{Chr{h},digits},tail,o,n)} : P.Res<String>}:
  +w : String = SCon{Chr{h},digits}
  +c : P.Cur = P.Cur{w ++ tail,o,n}
  +end = Token.advance(w,tail,o,n)
  %Equal.sym(P.Res<String>,P.lit("0",c),P.Err{o,P.quote("0")},zero_miss(h,digits ++ tail,o,n,nz)) :
    {P.alt.r(~String,~(d => P.text(~P.Both(U32,String),~(e => P.seq(~U32,~String,~(f => P.satisfy(~J.is_digit1,"digit",f)),
      ~(f => P.take_while(~J.is_digit,f)),e)),d)),c,_) == P.Ok{w,end} : P.Res<String>}
  +j = U32.add(o,1)
  +k = P.dec(n)
  +s = digits ++ tail
  %Equal.sym(Bool,J.is_digit1(h),True{},begin) :
    {P.alt.e(String,o,P.quote("0"),P.text.r(P.Both(U32,String),w ++ tail,o,
      P.seq.a(~U32,~String,~(f => P.take_while(~J.is_digit,f)),P.satisfy.if(_,h,s,o,n,"digit")))) == P.Ok{w,end} : P.Res<String>}
  %Equal.sym(P.Res<String>,P.take_while(~J.is_digit,P.Cur{s,j,k}),P.Ok{digits,end},Token.scan(~J.is_digit,digits,tail,j,k,rest,stop)) :
    {P.alt.e(String,o,P.quote("0"),P.text.r(P.Both(U32,String),w ++ tail,o,P.seq.b(U32,String,h,_))) == P.Ok{w,end} : P.Res<String>}
  Equal.cong(String,P.Res<String>,s => P.Ok{s,end},String.take(w ++ tail,U32.to_nat(U32.sub(P.off(end),o))),w,
    Cursor.capture(w,tail,o,n,Cursor.distance(w,tail,o,n,room)))

def opt_hit(~A: Data,~p: P.Cur -> P.Res<A>,+c: P.Cur,+end: P.Cur,+v: A,
    h: {p(c) == P.Ok{v,end} : P.Res<A>}) -> {P.opt(~A,~p,c) == P.Ok{Some{v},end} : P.Res<Maybe<&2,A>>}:
  Equal.cong(P.Res<A>,P.Res<Maybe<&2,A>>,r => P.opt.r(A,c,r),p(c),P.Ok{v,end},h)

def opt_miss(~A: Data,~p: P.Cur -> P.Res<A>,+c: P.Cur,+o: U32,+why: String,
    h: {p(c) == P.Err{o,why} : P.Res<A>}) -> {P.opt(~A,~p,c) == P.Ok{None{},c} : P.Res<Maybe<&2,A>>}:
  Equal.cong(P.Res<A>,P.Res<Maybe<&2,A>>,r => P.opt.r(A,c,r),p(c),P.Err{o,why},h)

def frac_hit(+s: String,+o: U32,+n: Nat,+end: P.Cur,+v: String,
    h: {J.digits1(P.Cur{s,U32.add(o,1),P.dec(n)}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.frac(P.Cur{SCon{Chr{46},s},o,n}) == P.Ok{Some{v},end} : P.Res<Maybe<&2,String>>}:
  opt_hit(~String,~(d => P.right(~U32,~String,~(e => P.char(46,e)),~J.digits1,d)),P.Cur{SCon{Chr{46},s},o,n},end,v,h)

def frac_miss(+h: U32,+s: String,+o: U32,+n: Nat,b: {U32.is_eq(h,46) == False{} : Bool}) ->
    {J.frac(P.Cur{SCon{Chr{h},s},o,n}) == P.Ok{None{},P.Cur{SCon{Chr{h},s},o,n}} : P.Res<Maybe<&2,String>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},s},o,n}
  %Equal.sym(Bool,U32.is_eq(h,46),False{},b) :
    {P.opt.r(String,c,P.skip.a(~U32,~String,~J.digits1,P.satisfy.if(_,h,s,o,n,P.quote(".")))) == P.Ok{None{},c} : P.Res<Maybe<&2,String>>}
  {==}

def exponent_sign_hit(+h: U32,+s: String,+o: U32,+n: Nat,ok: {J.is_sign(h) == True{} : Bool}) ->
    {P.opt(~U32,~(e => P.satisfy(~J.is_sign,"sign",e)),P.Cur{SCon{Chr{h},s},o,n}) ==
      P.Ok{Some{h},P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<Maybe<&2,U32>>}:
  %Equal.sym(Bool,J.is_sign(h),True{},ok) :
    {P.opt.r(U32,P.Cur{SCon{Chr{h},s},o,n},P.satisfy.if(_,h,s,o,n,"sign")) ==
      P.Ok{Some{h},P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<Maybe<&2,U32>>}
  {==}

def exponent_sign_miss(+h: U32,+s: String,+o: U32,+n: Nat,no: {J.is_sign(h) == False{} : Bool}) ->
    {P.opt(~U32,~(e => P.satisfy(~J.is_sign,"sign",e)),P.Cur{SCon{Chr{h},s},o,n}) ==
      P.Ok{None{},P.Cur{SCon{Chr{h},s},o,n}} : P.Res<Maybe<&2,U32>>}:
  %Equal.sym(Bool,J.is_sign(h),False{},no) :
    {P.opt.r(U32,P.Cur{SCon{Chr{h},s},o,n},P.satisfy.if(_,h,s,o,n,"sign")) ==
      P.Ok{None{},P.Cur{SCon{Chr{h},s},o,n}} : P.Res<Maybe<&2,U32>>}
  {==}

def exponent_tail(+c: P.Cur,+mid: P.Cur,+end: P.Cur,+sign: Maybe<&2,U32>,+digits: String,
    hs: {P.opt(~U32,~(e => P.satisfy(~J.is_sign,"sign",e)),c) == P.Ok{sign,mid} : P.Res<Maybe<&2,U32>>},
    hd: {J.digits1(mid) == P.Ok{digits,end} : P.Res<String>}) ->
    {J.exp.tail(c) == P.Ok{(sign,digits),end} : P.Res<P.Both(Maybe<&2,U32>,String)>}:
  %Equal.sym(P.Res<Maybe<&2,U32>>,P.opt(~U32,~(e => P.satisfy(~J.is_sign,"sign",e)),c),P.Ok{sign,mid},hs) :
    {P.seq.a(~Maybe<&2,U32>,~String,~J.digits1,_) == P.Ok{(sign,digits),end} : P.Res<P.Both(Maybe<&2,U32>,String)>}
  Equal.cong(P.Res<String>,P.Res<P.Both(Maybe<&2,U32>,String)>,r => P.seq.b(Maybe<&2,U32>,String,sign,r),J.digits1(mid),P.Ok{digits,end},hd)

def exponent_body(+h: U32,+s: String,+o: U32,+n: Nat,+end: P.Cur,+v: P.Both(Maybe<&2,U32>,String),
    ok: {J.is_e(h) == True{} : Bool},tail: {J.exp.tail(P.Cur{s,U32.add(o,1),P.dec(n)}) == P.Ok{v,end} : P.Res<P.Both(Maybe<&2,U32>,String)>}) ->
    {P.seq(~U32,~P.Both(Maybe<&2,U32>,String),~(e => P.satisfy(~J.is_e,"exponent",e)),~J.exp.tail,P.Cur{SCon{Chr{h},s},o,n}) ==
      P.Ok{(h,v),end} : P.Res<P.Both(U32,P.Both(Maybe<&2,U32>,String))>}:
  +mid : P.Cur = P.Cur{s,U32.add(o,1),P.dec(n)}
  %Equal.sym(Bool,J.is_e(h),True{},ok) :
    {P.seq.a(~U32,~P.Both(Maybe<&2,U32>,String),~J.exp.tail,P.satisfy.if(_,h,s,o,n,"exponent")) ==
      P.Ok{(h,v),end} : P.Res<P.Both(U32,P.Both(Maybe<&2,U32>,String))>}
  Equal.cong(P.Res<P.Both(Maybe<&2,U32>,String)>,P.Res<P.Both(U32,P.Both(Maybe<&2,U32>,String))>,
    r => P.seq.b(U32,P.Both(Maybe<&2,U32>,String),h,r),J.exp.tail(mid),P.Ok{v,end},tail)

def exponent_hit(+h: U32,+s: String,+o: U32,+n: Nat,+end: P.Cur,+v: P.Both(Maybe<&2,U32>,String),
    ok: {J.is_e(h) == True{} : Bool},tail: {J.exp.tail(P.Cur{s,U32.add(o,1),P.dec(n)}) == P.Ok{v,end} : P.Res<P.Both(Maybe<&2,U32>,String)>}) ->
    {J.exp(P.Cur{SCon{Chr{h},s},o,n}) == P.Ok{Some{(h,v)},end} : P.Res<Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>>}:
  opt_hit(~P.Both(U32,P.Both(Maybe<&2,U32>,String)),~(d => P.seq(~U32,~P.Both(Maybe<&2,U32>,String),
    ~(e => P.satisfy(~J.is_e,"exponent",e)),~J.exp.tail,d)),P.Cur{SCon{Chr{h},s},o,n},end,(h,v),exponent_body(h,s,o,n,end,v,ok,tail))

def exponent_miss(+h: U32,+s: String,+o: U32,+n: Nat,b: {J.is_e(h) == False{} : Bool}) ->
    {J.exp(P.Cur{SCon{Chr{h},s},o,n}) ==
      P.Ok{None{},P.Cur{SCon{Chr{h},s},o,n}} : P.Res<Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},s},o,n}
  %Equal.sym(Bool,J.is_e(h),False{},b) :
    {P.opt.r(P.Both(U32,P.Both(Maybe<&2,U32>,String)),c,P.seq.a(~U32,~P.Both(Maybe<&2,U32>,String),~J.exp.tail,
      P.satisfy.if(_,h,s,o,n,"exponent"))) == P.Ok{None{},c} : P.Res<Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>>}
  {==}

def seq_hit(~A: Data,~B: Data,~p: P.Cur -> P.Res<A>,~q: P.Cur -> P.Res<B>,+c: P.Cur,+mid: P.Cur,+end: P.Cur,+a: A,+b: B,
    h: {p(c) == P.Ok{a,mid} : P.Res<A>},k: {q(mid) == P.Ok{b,end} : P.Res<B>}) ->
    {P.seq(~A,~B,~p,~q,c) == P.Ok{(a,b),end} : P.Res<P.Both(A,B)>}:
  %Equal.sym(P.Res<A>,p(c),P.Ok{a,mid},h) : {P.seq.a(~A,~B,~q,_) == P.Ok{(a,b),end} : P.Res<P.Both(A,B)>}
  Equal.cong(P.Res<B>,P.Res<P.Both(A,B)>,r => P.seq.b(A,B,a,r),q(mid),P.Ok{b,end},k)

def Exponent() -> Data:
  Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>

def Parts() -> Data:
  P.Both(String,P.Both(Maybe<&2,String>,Exponent()))

def parts(+c: P.Cur,+mid1: P.Cur,+mid2: P.Cur,+end: P.Cur,+i: String,+f: Maybe<&2,String>,+e: Exponent(),
    integer: {J.int(c) == P.Ok{i,mid1} : P.Res<String>},fraction: {J.frac(mid1) == P.Ok{f,mid2} : P.Res<Maybe<&2,String>>},
    exponent: {J.exp(mid2) == P.Ok{e,end} : P.Res<Exponent()>}) -> {J.num.body(c) == P.Ok{(i,(f,e)),end} : P.Res<Parts()>}:
  +fe = seq_hit(~Maybe<&2,String>,~Exponent(),~J.frac,~J.exp,mid1,mid2,end,f,e,fraction,exponent)
  seq_hit(~String,~P.Both(Maybe<&2,String>,Exponent()),~J.int,~(d => P.seq(~Maybe<&2,String>,~Exponent(),~J.frac,~J.exp,d)),
    c,mid1,end,i,(f,e),integer,fe)

def minus_hit(+s: String,+o: U32,+n: Nat) ->
    {P.opt(~U32,~(f => P.char(45,f)),P.Cur{SCon{Chr{45},s},o,n}) ==
      P.Ok{Some{45},P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<Maybe<&2,U32>>}:
  {==}

def minus_miss(+h: U32,+s: String,+o: U32,+n: Nat,no: {U32.is_eq(h,45) == False{} : Bool}) ->
    {P.opt(~U32,~(f => P.char(45,f)),P.Cur{SCon{Chr{h},s},o,n}) == P.Ok{None{},P.Cur{SCon{Chr{h},s},o,n}} : P.Res<Maybe<&2,U32>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},s},o,n}
  %Equal.sym(Bool,U32.is_eq(h,45),False{},no) : {P.opt.r(U32,c,P.satisfy.if(_,h,s,o,n,P.quote("-"))) == P.Ok{None{},c} : P.Res<Maybe<&2,U32>>}
  {==}

def num_at(+w: String,+tail: String,+o: U32,+n: Nat,+mid: P.Cur,+end: P.Cur,+sign: Maybe<&2,U32>,+v: Parts(),
    hs: {P.opt(~U32,~(f => P.char(45,f)),P.Cur{w ++ tail,o,n}) == P.Ok{sign,mid} : P.Res<Maybe<&2,U32>>},
    hp: {J.num.body(mid) == P.Ok{v,end} : P.Res<Parts()>},
    width: {U32.to_nat(U32.sub(P.off(end),o)) == String.length(w) : Nat}) ->
    {J.num(P.Cur{w ++ tail,o,n}) == P.Ok{w,end} : P.Res<String>}:
  +s = w ++ tail
  +c : P.Cur = P.Cur{s,o,n}
  +seq = seq_hit(~Maybe<&2,U32>,~Parts(),~(e => P.opt(~U32,~(f => P.char(45,f)),e)),~J.num.body,c,mid,end,sign,v,hs,hp)
  +take : {String.take(s,U32.to_nat(U32.sub(P.off(end),o))) == w : String} = (
    %Equal.sym(Nat,U32.to_nat(U32.sub(P.off(end),o)),String.length(w),width) : {String.take(s,_) == w : String}
    Token.take_prefix(w,tail))
  Cursor.text_ok(~P.Both(Maybe<&2,U32>,Parts()),~(d => P.seq(~Maybe<&2,U32>,~Parts(),
    ~(e => P.opt(~U32,~(f => P.char(45,f)),e)),~J.num.body,d)),s,o,n,end,(sign,v),w,seq,take)
