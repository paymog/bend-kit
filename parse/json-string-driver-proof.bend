import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-run-proof.bend as Run
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def leaf(+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    string: {J.str(P.Cur{SCon{Chr{34},tail},o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.leaf(P.Cur{SCon{Chr{34},tail},o,n}) == P.Ok{J.Str{v},end} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{SCon{Chr{34},tail},o,n}
  %Equal.sym(P.Res<String>,J.str(c),P.Ok{v,end},string) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.r(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),c,P.map.r(~String,~J.Val,~(s => J.Str{s}),_))))) ==
      P.Ok{J.Str{v},end} : P.Res<J.Val>}
  {==}

def ws(tail: String,+o: U32,+n: Nat) ->
    {J.ws(P.Cur{SCon{Chr{34},tail},o,n}) == P.Ok{"",P.Cur{SCon{Chr{34},tail},o,n}} : P.Res<String>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{+c},t}: {==}

def equal_error(~A: Data,+o: U32,+m: String) ->
    {P.alt.e(A,o,m,P.Err{o,m}) == P.Err{o,P.alt.join(String.eq(m,m),m,m)} : P.Res<A>}:
  +self = Equal.trans(Cmp,U32.cmp(o,o),Nat.cmp(U32.to_nat(o),U32.to_nat(o)),EQ{},L.u32_cmp_nat(o,o),Run.nat_cmp(U32.to_nat(o)))
  %Equal.sym(Cmp,U32.cmp(o,o),EQ{},self) :
    {P.alt.pick(A,_,o,m,o,m) == P.Err{o,P.alt.join(String.eq(m,m),m,m)} : P.Res<A>}
  {==}

def array_miss(+tail: String,+o: U32,+n: Nat) ->
    {J.arr.open(P.Cur{SCon{Chr{34},tail},o,n}) == P.Err{o,P.quote("[")} : P.Res<P.Step<J.Val,J.Fr>>}:
  equal_error(~P.Step<J.Val,J.Fr>,o,P.quote("["))

def object_miss(+tail: String,+o: U32,+n: Nat) ->
    {J.obj.open(P.Cur{SCon{Chr{34},tail},o,n}) == P.Err{o,P.quote("{")} : P.Res<P.Step<J.Val,J.Fr>>}:
  equal_error(~P.Step<J.Val,J.Fr>,o,P.quote("{"))

def open(+tail: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    string: {J.str(P.Cur{SCon{Chr{34},tail},o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{SCon{Chr{34},tail},o,n}) == P.Ok{P.Leaf{J.Str{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  +c : P.Cur = P.Cur{SCon{Chr{34},tail},o,n}
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{"",c},ws(tail,o,n)) :
    {P.skip.a(~String,~P.Step<J.Val,J.Fr>,~(d => P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
      ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_) ==
      P.Ok{P.Leaf{J.Str{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.arr.open(c),P.Err{o,P.quote("[")},array_miss(tail,o,n)) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),c,_) ==
      P.Ok{P.Leaf{J.Str{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.obj.open(c),P.Err{o,P.quote("{")},object_miss(tail,o,n)) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.r(~P.Step<J.Val,J.Fr>,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),c,_)) ==
      P.Ok{P.Leaf{J.Str{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<J.Val>,J.leaf(c),P.Ok{J.Str{v},end},leaf(tail,o,n,v,end,string)) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),
      P.map.r(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),_))) == P.Ok{P.Leaf{J.Str{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def root_leaf(+c: P.Cur,+v: J.Val,+at: U32,+fuel: Nat,
    leaf: {J.open(c) == P.Ok{P.Leaf{v},P.Cur{SNil{},at,fuel}} : P.Res<P.Step<J.Val,J.Fr>>},
    progress: {U32.is_lt(P.off(c),at) == True{} : Bool}) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,c) == P.Ok{v,P.Cur{SNil{},at,fuel}} : P.Res<J.Val>}:
  +end : P.Cur = P.Cur{SNil{},at,fuel}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(c),P.Ok{P.Leaf{v},end},leaf) :
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,1n+P.fuel(c),P.progress(P.Step<J.Val,J.Fr>,P.off(c),_),Nil{}) ==
      P.Ok{v,end} : P.Res<J.Val>}
  %Equal.sym(Bool,U32.is_lt(P.off(c),at),True{},progress) :
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,1n+P.fuel(c),P.progress.if(P.Step<J.Val,J.Fr>,_,P.Leaf{v},end,at),Nil{}) ==
      P.Ok{v,end} : P.Res<J.Val>}
  {==}

def value_leaf(+c: P.Cur,+v: J.Val,+at: U32,+fuel: Nat,
    leaf: {J.open(c) == P.Ok{P.Leaf{v},P.Cur{SNil{},at,fuel}} : P.Res<P.Step<J.Val,J.Fr>>},
    progress: {U32.is_lt(P.off(c),at) == True{} : Bool}) ->
    {J.value(c) == P.Ok{v,P.Cur{SNil{},at,fuel}} : P.Res<J.Val>}:
  Equal.cong(P.Res<J.Val>,P.Res<J.Val>,r => P.keep.a(~J.Val,~String,~J.ws,r),P.rec(~J.Val,~J.Fr,~J.open,~J.next,c),
    P.Ok{v,P.Cur{SNil{},at,fuel}},root_leaf(c,v,at,fuel,leaf,progress))

def top(+rest: String,+v: String,+at: U32,+fuel: Nat,
    quoted: {J.str(P.Cur{SCon{Chr{34},rest},0,1n+String.length(rest)}) == P.Ok{v,P.Cur{SNil{},at,fuel}} : P.Res<String>},
    progress: {U32.is_lt(0,at) == True{} : Bool}) ->
    {J.parse(SCon{Chr{34},rest}) == Some{J.Str{v}} : Maybe<&2,J.Val>}:
  +c : P.Cur = P.Cur{SCon{Chr{34},rest},0,1n+String.length(rest)}
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,r => J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,r)),J.value(c),
    P.Ok{J.Str{v},P.Cur{SNil{},at,fuel}},value_leaf(c,J.Str{v},at,fuel,open(rest,0,1n+String.length(rest),v,P.Cur{SNil{},at,fuel},quoted),progress))
