import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-string-driver-proof.bend as Driver

def miss(+a: U32,+w: String,+c: U32,+tail: String,+o: U32,+n: Nat,b: {U32.is_eq(c,a) == False{} : Bool}) ->
    {P.lit(SCon{Chr{a},w},P.Cur{SCon{Chr{c},tail},o,n}) == P.Err{o,P.quote(SCon{Chr{a},w})} : P.Res<String>}:
  +tag : String = SCon{Chr{a},w}
  %Equal.sym(Bool,U32.is_eq(c,a),False{},b) :
    {P.lit.if(String.starts_with.go.if(w,tail,_),tag,SCon{Chr{c},tail},o,n) == P.Err{o,P.quote(tag)} : P.Res<String>}
  {==}

def null_at(+s: String,+o: U32,+n: Nat) ->
    {J.leaf(P.Cur{"null" ++ s,o,n}) == P.Ok{J.Null{},P.Cur{s,U32.add(o,4),Nat.sub(n,4n)}} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{"null" ++ s,o,n}
  +d : P.Cur = P.Cur{s,U32.add(o,4),Nat.sub(n,4n)}
  %Equal.sym(P.Res<String>,P.lit("null",c),P.Ok{"null",d},Token.literal("null",s,o,n)) :
    {P.alt.r(~J.Val,~(d => P.alt(~J.Val,~(e => P.map(~String,~J.Val,~(s => J.Flag{True{}}),~(f => P.lit("true",f)),e)),
      ~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
        ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),
          ~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),d)),c,
      P.map.r(~String,~J.Val,~(s => J.Null{}),_)) == P.Ok{J.Null{},d} : P.Res<J.Val>}
  {==}

def true_at(+s: String,+o: U32,+n: Nat) ->
    {J.leaf(P.Cur{"true" ++ s,o,n}) == P.Ok{J.Flag{True{}},P.Cur{s,U32.add(o,4),Nat.sub(n,4n)}} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{"true" ++ s,o,n}
  +d : P.Cur = P.Cur{s,U32.add(o,4),Nat.sub(n,4n)}
  %Equal.sym(P.Res<String>,P.lit("true",c),P.Ok{"true",d},Token.literal("true",s,o,n)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.r(~J.Val,
      ~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
        ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{True{}}),_))) == P.Ok{J.Flag{True{}},d} : P.Res<J.Val>}
  {==}

def false_at(+s: String,+o: U32,+n: Nat) ->
    {J.leaf(P.Cur{"false" ++ s,o,n}) == P.Ok{J.Flag{False{}},P.Cur{s,U32.add(o,5),Nat.sub(n,5n)}} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{"false" ++ s,o,n}
  +d : P.Cur = P.Cur{s,U32.add(o,5),Nat.sub(n,5n)}
  %Equal.sym(P.Res<String>,P.lit("false",c),P.Ok{"false",d},Token.literal("false",s,o,n)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.r(~J.Val,
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{False{}}),_)))) == P.Ok{J.Flag{False{}},d} : P.Res<J.Val>}
  {==}

def open_leaf(+c: P.Cur,+mid: P.Cur,+end: P.Cur,+space: String,+v: J.Val,+oa: U32,+ma: String,+ob: U32,+mb: String,
    ws: {J.ws(c) == P.Ok{space,mid} : P.Res<String>},
    arr: {J.arr.open(mid) == P.Err{oa,ma} : P.Res<P.Step<J.Val,J.Fr>>},
    obj: {J.obj.open(mid) == P.Err{ob,mb} : P.Res<P.Step<J.Val,J.Fr>>},
    leaf: {J.leaf(mid) == P.Ok{v,end} : P.Res<J.Val>}) -> {J.open(c) == P.Ok{P.Leaf{v},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{space,mid},ws) :
    {P.skip.a(~String,~P.Step<J.Val,J.Fr>,~(d => P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
      ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_) ==
      P.Ok{P.Leaf{v},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.arr.open(mid),P.Err{oa,ma},arr) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),mid,_) == P.Ok{P.Leaf{v},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.obj.open(mid),P.Err{ob,mb},obj) :
    {P.alt.e(P.Step<J.Val,J.Fr>,oa,ma,P.alt.r(~P.Step<J.Val,J.Fr>,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),mid,_)) == P.Ok{P.Leaf{v},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<J.Val>,J.leaf(mid),P.Ok{v,end},leaf) :
    {P.alt.e(P.Step<J.Val,J.Fr>,oa,ma,P.alt.e(P.Step<J.Val,J.Fr>,ob,mb,
      P.map.r(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),_))) == P.Ok{P.Leaf{v},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def arr_miss(+h: U32,+tail: String,+o: U32,+n: Nat,+b: {U32.is_eq(h,91) == False{} : Bool}) ->
    {J.arr.open(P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("[")} : P.Res<P.Step<J.Val,J.Fr>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},tail},o,n}
  +w = P.quote("[")
  %Equal.sym(Bool,U32.is_eq(h,91),False{},b) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(d => P.map(~U32,~P.Step<J.Val,J.Fr>,~(x => P.Open{J.FArr{Nil{}}}),~(e => P.char(91,e)),d)),c,
      P.map.r(~U32,~P.Step<J.Val,J.Fr>,~(x => P.Leaf{J.Arr{Nil{}}}),P.skip.a(~U32,~U32,~(f => J.tok(93,f)),P.satisfy.if(_,h,tail,o,n,w)))) ==
      P.Err{o,w} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(Bool,U32.is_eq(h,91),False{},b) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,w,P.map.r(~U32,~P.Step<J.Val,J.Fr>,~(x => P.Open{J.FArr{Nil{}}}),P.satisfy.if(_,h,tail,o,n,w))) ==
      P.Err{o,w} : P.Res<P.Step<J.Val,J.Fr>>}
  Driver.equal_error(~P.Step<J.Val,J.Fr>,o,w)

def obj_miss(+h: U32,+tail: String,+o: U32,+n: Nat,+b: {U32.is_eq(h,123) == False{} : Bool}) ->
    {J.obj.open(P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("{")} : P.Res<P.Step<J.Val,J.Fr>>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},tail},o,n}
  +w = P.quote("{")
  %Equal.sym(Bool,U32.is_eq(h,123),False{},b) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(d => P.map(~String,~P.Step<J.Val,J.Fr>,~(k => P.Open{J.FObj{Map.new(&2,J.Val),k}}),
        ~(e => P.right(~U32,~String,~(f => P.char(123,f)),~J.key,e)),d)),c,
      P.map.r(~U32,~P.Step<J.Val,J.Fr>,~(x => P.Leaf{J.Obj{Map.new(&2,J.Val)}}),P.skip.a(~U32,~U32,~(f => J.tok(125,f)),P.satisfy.if(_,h,tail,o,n,w)))) ==
      P.Err{o,w} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(Bool,U32.is_eq(h,123),False{},b) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,w,P.map.r(~String,~P.Step<J.Val,J.Fr>,~(k => P.Open{J.FObj{Map.new(&2,J.Val),k}}),
      P.skip.a(~U32,~String,~J.key,P.satisfy.if(_,h,tail,o,n,w)))) == P.Err{o,w} : P.Res<P.Step<J.Val,J.Fr>>}
  Driver.equal_error(~P.Step<J.Val,J.Fr>,o,w)

def string_miss(+h: U32,+tail: String,+o: U32,+n: Nat,b: {U32.is_eq(h,34) == False{} : Bool}) ->
    {J.str(P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("\"")} : P.Res<String>}:
  %Equal.sym(Bool,U32.is_eq(h,34),False{},b) :
    {P.map.r(~List<&2,U32>,~String,~J.chars,
      P.skip.a(~U32,~List<&2,U32>,~(e => P.left(~List<&2,U32>,~U32,~(f => P.many(~U32,~J.str.char,f)),~(f => P.char(34,f)),e)),
        P.satisfy.if(_,h,tail,o,n,P.quote("\"")))) == P.Err{o,P.quote("\"")} : P.Res<String>}
  {==}

def number_at(+h: U32,+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    not_n: {U32.is_eq(h,110) == False{} : Bool},not_t: {U32.is_eq(h,116) == False{} : Bool},
    not_f: {U32.is_eq(h,102) == False{} : Bool},not_q: {U32.is_eq(h,34) == False{} : Bool},
    number: {J.num(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.leaf(P.Cur{SCon{Chr{h},tail},o,n}) == P.Ok{J.Num{v},end} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{SCon{Chr{h},tail},o,n}
  %Equal.sym(P.Res<String>,P.lit("null",c),P.Err{o,P.quote("null")},miss(110,"ull",h,tail,o,n,not_n)) :
    {P.alt.r(~J.Val,~(d => P.alt(~J.Val,~(e => P.map(~String,~J.Val,~(s => J.Flag{True{}}),~(f => P.lit("true",f)),e)),
      ~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
        ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),d)),c,
      P.map.r(~String,~J.Val,~(s => J.Null{}),_)) == P.Ok{J.Num{v},end} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,P.lit("true",c),P.Err{o,P.quote("true")},miss(116,"rue",h,tail,o,n,not_t)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.r(~J.Val,~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{True{}}),_))) == P.Ok{J.Num{v},end} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,P.lit("false",c),P.Err{o,P.quote("false")},miss(102,"alse",h,tail,o,n,not_f)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.r(~J.Val,
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{False{}}),_)))) == P.Ok{J.Num{v},end} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,J.str(c),P.Err{o,P.quote("\"")},string_miss(h,tail,o,n,not_q)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.r(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),c,P.map.r(~String,~J.Val,~(s => J.Str{s}),_))))) ==
      P.Ok{J.Num{v},end} : P.Res<J.Val>}
  %Equal.sym(P.Res<String>,J.num(c),P.Ok{v,end},number) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),P.alt.e(J.Val,o,P.quote("\""),
      P.map.r(~String,~J.Val,~(s => J.Num{s}),_))))) == P.Ok{J.Num{v},end} : P.Res<J.Val>}
  {==}
