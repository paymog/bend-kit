import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-leaf-proof.bend as Leaf
import ./json-number-miss-proof.bend as Miss
import ./json-number-packed-miss-proof.bend as Packed
import ./json-number-string-proof.bend as Text
import ./json-token-proof.bend as Token
import ./json-whitespace-proof.bend as Space
import ./json-valid.bend as Domain
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Failed<-A: Data,-r: P.Res<A>> is Type:
  Failed{offset: U32,want: String,exact: {r == P.Err{offset,want} : P.Res<A>}}

def pick(~A: Data,c: Cmp,+o: U32,+w: String,+i: U32,+v: String) -> Failed<A,P.alt.pick(A,c,o,w,i,v)>:
  match c:
    case LT{}: Failed{i,v,{==}}
    case GT{}: Failed{o,w,{==}}
    case EQ{}: Failed{o,P.alt.join(String.eq(w,v),w,v),{==}}

def nest(~A: Data,+o: U32,+w: String,+r: P.Res<A>,bad: Failed<A,r>) -> Failed<A,P.alt.e(A,o,w,r)>:
  Failed{+i,+v,eq} = bad
  %Equal.sym(P.Res<A>,r,P.Err{i,v},eq) : Failed<A,P.alt.e(A,o,w,_)>
  pick(~A,U32.cmp(o,i),o,w,i,v)

def leaf(+c: P.Cur,+o: U32,+sat: U32,+swhy: String,+at: U32,+why: String,
    nl: {P.lit("null",c) == P.Err{o,P.quote("null")} : P.Res<String>},
    tr: {P.lit("true",c) == P.Err{o,P.quote("true")} : P.Res<String>},
    fl: {P.lit("false",c) == P.Err{o,P.quote("false")} : P.Res<String>},
    st: {J.str(c) == P.Err{sat,swhy} : P.Res<String>},
    nm: {J.num(c) == P.Err{at,why} : P.Res<String>}) ->
    Failed<J.Val,J.leaf(c)>:
  +target : P.Res<J.Val> = P.Err{at,why}
  %Equal.sym(P.Res<String>,P.lit("null",c),P.Err{o,P.quote("null")},nl) :
    Failed<J.Val,P.alt.r(~J.Val,~(d => P.alt(~J.Val,~(e => P.map(~String,~J.Val,~(s => J.Flag{True{}}),~(f => P.lit("true",f)),e)),
      ~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
        ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),d)),c,
      P.map.r(~String,~J.Val,~(s => J.Null{}),_))>
  %Equal.sym(P.Res<String>,P.lit("true",c),P.Err{o,P.quote("true")},tr) :
    Failed<J.Val,P.alt.e(J.Val,o,P.quote("null"),P.alt.r(~J.Val,~(e => P.alt(~J.Val,~(f => P.map(~String,~J.Val,~(s => J.Flag{False{}}),~(g => P.lit("false",g)),f)),
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),e)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{True{}}),_)))>
  %Equal.sym(P.Res<String>,P.lit("false",c),P.Err{o,P.quote("false")},fl) :
    Failed<J.Val,P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.r(~J.Val,
      ~(f => P.alt(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Str{s}),~J.str,g)),~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),f)),c,
      P.map.r(~String,~J.Val,~(s => J.Flag{False{}}),_))))>
  %Equal.sym(P.Res<String>,J.str(c),P.Err{sat,swhy},st) :
    Failed<J.Val,P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.r(~J.Val,~(g => P.map(~String,~J.Val,~(s => J.Num{s}),~J.num,g)),c,P.map.r(~String,~J.Val,~(s => J.Str{s}),_)))))>
  %Equal.sym(P.Res<String>,J.num(c),P.Err{at,why},nm) :
    Failed<J.Val,P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.e(J.Val,sat,swhy,P.map.r(~String,~J.Val,~(s => J.Num{s}),_)))))>
  +q = P.alt.e(J.Val,sat,swhy,target)
  +f = P.alt.e(J.Val,o,P.quote("false"),q)
  +t = P.alt.e(J.Val,o,P.quote("true"),f)
  nest(~J.Val,o,P.quote("null"),t,nest(~J.Val,o,P.quote("true"),f,
    nest(~J.Val,o,P.quote("false"),q,nest(~J.Val,sat,swhy,target,Failed{at,why,{==}}))))

def open_at(+c: P.Cur,+w: String,+mid: P.Cur,+o: U32,
    ws: {J.ws(c) == P.Ok{w,mid} : P.Res<String>},
    arr: {J.arr.open(mid) == P.Err{o,P.quote("[")} : P.Res<P.Step<J.Val,J.Fr>>},
    obj: {J.obj.open(mid) == P.Err{o,P.quote("{")} : P.Res<P.Step<J.Val,J.Fr>>},
    bad: Failed<J.Val,J.leaf(mid)>) -> Failed<P.Step<J.Val,J.Fr>,J.open(c)>:
  Failed{+at,+why,eq} = bad
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{w,mid},ws) :
    Failed<P.Step<J.Val,J.Fr>,P.skip.a(~String,~P.Step<J.Val,J.Fr>,~(d => P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
      ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_)>
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.arr.open(mid),P.Err{o,P.quote("[")},arr) :
    Failed<P.Step<J.Val,J.Fr>,P.alt.r(~P.Step<J.Val,J.Fr>,~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),mid,_)>
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.obj.open(mid),P.Err{o,P.quote("{")},obj) :
    Failed<P.Step<J.Val,J.Fr>,P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.r(~P.Step<J.Val,J.Fr>,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),mid,_))>
  %Equal.sym(P.Res<J.Val>,J.leaf(mid),P.Err{at,why},eq) :
    Failed<P.Step<J.Val,J.Fr>,P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),
      P.map.r(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),_)))>
  +e : P.Res<P.Step<J.Val,J.Fr>> = P.Err{at,why}
  +b = P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),e)
  nest(~P.Step<J.Val,J.Fr>,o,P.quote("["),b,nest(~P.Step<J.Val,J.Fr>,o,P.quote("{"),e,Failed{at,why,{==}}))

def finish(+src: String,bad: Failed<P.Step<J.Val,J.Fr>,J.open(P.start(src))>) -> {J.parse(src) == None{} : Maybe<&2,J.Val>}:
  Failed{at,why,eq} = bad
  Space.rejects_open(src,at,why,eq)

def open_minus(+c: P.Cur,+w: String,+s: String,+o: U32,+left: Nat,stop: Text.no_digit(s),
    ws: {J.ws(c) == P.Ok{w,P.Cur{SCon{Chr{45},s},o,left}} : P.Res<String>}) ->
    Failed<P.Step<J.Val,J.Fr>,J.open(c)>:
  +placed : P.Cur = P.Cur{SCon{Chr{45},s},o,left}
  +at = U32.add(o,1)
  +why = Space.num_want()
  val : Failed<J.Val,J.leaf(placed)> =
    leaf(placed,o,o,P.quote("\""),at,why,Leaf.miss(110,"ull",45,s,o,left,{==}),
      Leaf.miss(116,"rue",45,s,o,left,{==}),Leaf.miss(102,"alse",45,s,o,left,{==}),
      Leaf.string_miss(45,s,o,left,{==}),Miss.no_integer(True{},s,o,left,Unit{},stop))
  open_at(c,w,placed,o,ws,Leaf.arr_miss(45,s,o,left,{==}),Leaf.obj_miss(45,s,o,left,{==}),val)

def missing(+w: String,+s: String,+start: U32,white: Token.All(~J.is_ws,w),stop: Text.no_digit(s)) ->
    Failed<P.Step<J.Val,J.Fr>,J.open(P.Cur{w ++ SCon{Chr{45},s},start,String.length(w ++ SCon{Chr{45},s})})>:
  +raw : String = SCon{Chr{45},s}
  +src = w ++ raw
  +n = String.length(src)
  +c : P.Cur = P.Cur{src,start,n}
  +d = Token.advance(w,raw,start,n)
  +placed = Text.place(raw,d)
  +o = P.off(d)
  +left = P.fuel(d)
  +ws : {J.ws(c) == P.Ok{w,placed} : P.Res<String>} =
    Equal.trans(P.Res<String>,J.ws(c),P.Ok{w,d},P.Ok{w,placed},Token.scan(~J.is_ws,w,raw,start,n,white,{==}),
      Equal.cong(P.Cur,P.Res<String>,p => P.Ok{w,p},d,placed,Text.at_tail(w,raw,start,n)))
  open_minus(c,w,s,o,left,stop,ws)

def string(+w: String,+s: String,white: Token.All(~J.is_ws,w),stop: Text.no_digit(s)) ->
    {J.parse(w ++ SCon{Chr{45},s}) == None{} : Maybe<&2,J.Val>}:
  finish(w ++ SCon{Chr{45},s},missing(w,s,0,white,stop))

def document(+w: String,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +text: Domain.Text(w ++ SCon{Chr{45},s},lim),+stop: Text.no_digit(s)) ->
    {J.parse(w ++ SCon{Chr{45},s}) == None{} : Maybe<&2,J.Val>} &
    {Ref.parse.bytes(Ref.utf8(w ++ SCon{Chr{45},s})) == None{} : Maybe<&1,Ref.Val>}:
  (string(w,s,Space.chars_ok(w,white),stop),
    Packed.packed_document(w,s,lim,cap,white,text,stop))
