import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-leaf-proof.bend as Leaf
import ./json-number-lex-proof.bend as Lex
import ./json-whitespace-proof.bend as Space

def lit_miss(+text: String,+s: String,+o: U32,+n: Nat,h: {String.starts_with(s,text) == False{} : Bool}) ->
    {P.lit(text,P.Cur{s,o,n}) == P.Err{o,P.quote(text)} : P.Res<String>}:
  %Equal.sym(Bool,String.starts_with(s,text),False{},h) : {P.lit.if(_,text,s,o,n) == P.Err{o,P.quote(text)} : P.Res<String>}
  {==}

def int_tail_miss(+h: U32,+s: String,+o: U32,+n: Nat,digit: {J.is_digit1(h) == False{} : Bool}) ->
    {P.text(~P.Both(U32,String),~(e => P.seq(~U32,~String,~(f => P.satisfy(~J.is_digit1,"digit",f)),~(f => P.take_while(~J.is_digit,f)),e)),
      P.Cur{SCon{Chr{h},s},o,n}) == P.Err{o,"digit"} : P.Res<String>}:
  %Equal.sym(Bool,J.is_digit1(h),False{},digit) :
    {P.text.r(P.Both(U32,String),SCon{Chr{h},s},o,
      P.seq.a(~U32,~String,~(f => P.take_while(~J.is_digit,f)),P.satisfy.if(_,h,s,o,n,"digit"))) == P.Err{o,"digit"} : P.Res<String>}
  {==}

def int_miss(+h: U32,+s: String,+o: U32,+n: Nat,zero: {U32.is_eq(h,48) == False{} : Bool},digit: {J.is_digit1(h) == False{} : Bool}) ->
    {J.int(P.Cur{SCon{Chr{h},s},o,n}) == P.Err{o,Space.num_want()} : P.Res<String>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},s},o,n}
  %Equal.sym(P.Res<String>,P.lit("0",c),P.Err{o,P.quote("0")},Leaf.miss(48,"",h,s,o,n,zero)) :
    {P.alt.r(~String,~(d => P.text(~P.Both(U32,String),~(e => P.seq(~U32,~String,~(f => P.satisfy(~J.is_digit1,"digit",f)),
      ~(f => P.take_while(~J.is_digit,f)),e)),d)),c,_) == P.Err{o,Space.num_want()} : P.Res<String>}
  Space.prepend(~String,o,P.quote("0"),"digit",P.text(~P.Both(U32,String),
    ~(e => P.seq(~U32,~String,~(f => P.satisfy(~J.is_digit1,"digit",f)),~(f => P.take_while(~J.is_digit,f)),e)),c),int_tail_miss(h,s,o,n,digit))

def number_miss(+h: U32,+s: String,+o: U32,+n: Nat,minus: {U32.is_eq(h,45) == False{} : Bool},
    zero: {U32.is_eq(h,48) == False{} : Bool},digit: {J.is_digit1(h) == False{} : Bool}) ->
    {J.num(P.Cur{SCon{Chr{h},s},o,n}) == P.Err{o,Space.num_want()} : P.Res<String>}:
  +text : String = SCon{Chr{h},s}
  +c : P.Cur = P.Cur{text,o,n}
  +p = Space.seq_error(~String,~P.Both(Maybe<&2,String>,Lex.Exponent()),~J.int,
    ~(d => P.seq(~Maybe<&2,String>,~Lex.Exponent(),~J.frac,~J.exp,d)),c,o,Space.num_want(),int_miss(h,s,o,n,zero,digit))
  %Equal.sym(P.Res<Maybe<&2,U32>>,P.opt(~U32,~(f => P.char(45,f)),c),P.Ok{None{},c},Lex.minus_miss(h,s,o,n,minus)) :
    {P.text.r(P.Both(Maybe<&2,U32>,Lex.Parts()),text,o,P.seq.a(~Maybe<&2,U32>,~Lex.Parts(),~J.num.body,_)) == P.Err{o,Space.num_want()} : P.Res<String>}
  %Equal.sym(P.Res<Lex.Parts()>,J.num.body(c),P.Err{o,Space.num_want()},p) :
    {P.text.r(P.Both(Maybe<&2,U32>,Lex.Parts()),text,o,P.seq.b(Maybe<&2,U32>,Lex.Parts(),None{},_)) == P.Err{o,Space.num_want()} : P.Res<String>}
  {==}

def leaf_miss(+c: P.Cur,+o: U32,
    nl: {P.lit("null",c) == P.Err{o,P.quote("null")} : P.Res<String>},
    tr: {P.lit("true",c) == P.Err{o,P.quote("true")} : P.Res<String>},
    fl: {P.lit("false",c) == P.Err{o,P.quote("false")} : P.Res<String>},
    st: {J.str(c) == P.Err{o,P.quote("\"")} : P.Res<String>},
    nm: {J.num(c) == P.Err{o,Space.num_want()} : P.Res<String>}) ->
    {J.leaf(c) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}:
  %Equal.sym(P.Res<String>,P.lit("null",c),P.Err{o,P.quote("null")},nl) :
    {P.alt.r(~J.Val,~(d => P.alt(~J.Val,~(e => P.map(~String,~J.Val,~(s => J.Flag{True{}}),~(f => P.lit("true",f)),e)),
      ~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
        ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),d)),c,
      P.map.r(~String,~J.Val,~(s => J.Null{}),_)) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,P.lit("true",c),P.Err{o,P.quote("true")},tr) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.r(~J.Val,~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{True{}}),_))) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,P.lit("false",c),P.Err{o,P.quote("false")},fl) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.r(~J.Val,
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{False{}}),_)))) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,J.str(c),P.Err{o,P.quote("\"")},st) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.r(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),c,P.map.r(~String,~J.Val,~(s => J.Str{s}),_))))) ==
      P.Err{o,Space.leaf_want()} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,J.num(c),P.Err{o,Space.num_want()},nm) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.e(J.Val,o,P.quote("\""),P.map.r(~String,~J.Val,~(s => J.Num{s}),_))))) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}
  +q = Space.joined(P.quote("\""),Space.num_want())
  +f = Space.joined(P.quote("false"),q)
  +t = Space.joined(P.quote("true"),f)
  +rq = P.alt.e(J.Val,o,P.quote("\""),P.Err{o,Space.num_want()})
  +rf = P.alt.e(J.Val,o,P.quote("false"),rq)
  +rt = P.alt.e(J.Val,o,P.quote("true"),rf)
  Space.prepend(~J.Val,o,P.quote("null"),t,rt,Space.prepend(~J.Val,o,P.quote("true"),f,rf,
    Space.prepend(~J.Val,o,P.quote("false"),q,rq,Space.merge(~J.Val,o,P.quote("\""),Space.num_want()))))

def open_miss(+c: P.Cur,+mid: P.Cur,+prefix: String,+o: U32,
    ws: {J.ws(c) == P.Ok{prefix,mid} : P.Res<String>},
    arr: {J.arr.open(mid) == P.Err{o,P.quote("[")} : P.Res<P.Step<J.Val,J.Fr>>},
    obj: {J.obj.open(mid) == P.Err{o,P.quote("{")} : P.Res<P.Step<J.Val,J.Fr>>},
    leaf: {J.leaf(mid) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}) ->
    {J.open(c) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}:
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{prefix,mid},ws) :
    {P.skip.a(~String,~P.Step<J.Val,J.Fr>,~(d => P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
      ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_) ==
        P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.arr.open(mid),P.Err{o,P.quote("[")},arr) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),mid,_) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.obj.open(mid),P.Err{o,P.quote("{")},obj) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.r(~P.Step<J.Val,J.Fr>,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),mid,_)) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<J.Val>,J.leaf(mid),P.Err{o,Space.leaf_want()},leaf) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),
      P.map.r(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),_))) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  Space.prepend(~P.Step<J.Val,J.Fr>,o,P.quote("["),Space.joined(P.quote("{"),Space.leaf_want()),
    P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),P.Err{o,Space.leaf_want()}),Space.merge(~P.Step<J.Val,J.Fr>,o,P.quote("{"),Space.leaf_want()))
