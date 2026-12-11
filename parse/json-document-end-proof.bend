import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-whitespace-split-proof.bend as Split
import ./json-number-string-proof.bend as Number
import ./json-whitespace-proof.bend as Space
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Shared
import ../json/hub/scan-proof.bend as Hub
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def at_eof(s: String,+v: J.Val) -> Maybe<&2,J.Val>:
  match s:
    case SNil{}: Some{v}
    case SCon{h,t}: None{}

def string_at(s: String,+o: U32,+n: Nat,+v: J.Val) ->
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.Ok{v,P.Cur{s,o,n}})) == at_eof(s,v) : Maybe<&2,J.Val>}:
  match s:
    case SNil{}: {==}
    case SCon{h,t}: {==}

def string_split(+w: String,+s: String,+o: U32,+n: Nat,+v: J.Val,ws: Token.All(~J.is_ws,w),stop: Token.Stopped(~J.is_ws,s)) ->
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{v,P.Cur{w ++ s,o,n}}))) == at_eof(s,v) : Maybe<&2,J.Val>}:
  +end = Token.advance(w,s,o,n)
  +placed = Number.place(s,end)
  %Equal.sym(P.Res<String>,J.ws(P.Cur{w ++ s,o,n}),P.Ok{w,end},Token.scan(~J.is_ws,w,s,o,n,ws,stop)) :
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.b(J.Val,String,v,_))) == at_eof(s,v) : Maybe<&2,J.Val>}
  %Equal.sym(P.Cur,end,placed,Number.at_tail(w,s,o,n)) :
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.Ok{v,_})) == at_eof(s,v) : Maybe<&2,J.Val>}
  string_at(s,P.off(end),P.fuel(end),v)

def string_result(+source: String,+s: String,+o: U32,+n: Nat,+v: J.Val,
    value: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{v,P.Cur{s,o,n}} : P.Res<J.Val>}) ->
    {J.parse(source) == J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{v,P.Cur{s,o,n}}))) : Maybe<&2,J.Val>}:
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,r => J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,r))),
    P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)),P.Ok{v,P.Cur{s,o,n}},value)

# A valid value reaches the public result if and only if its remaining text is whitespace.
def string_document(+source: String,+s: String,+o: U32,+n: Nat,+v: J.Val,split: Split.Split<s>,
    value: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{v,P.Cur{s,o,n}} : P.Res<J.Val>}) ->
    Sigma<&1,&1,Maybe<&2,J.Val>,result => {J.parse(source) == result : Maybe<&2,J.Val>}>:
  Split.Split{+w,+rest,same,white,stop} = split
  +ans = at_eof(rest,v)
  (ans,Equal.trans(Maybe<&2,J.Val>,J.parse(source),
    J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{v,P.Cur{s,o,n}}))),ans,
    string_result(source,s,o,n,v,value),
    (%Equal.sym(String,s,w ++ rest,same) :
      {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{v,P.Cur{_,o,n}}))) == ans : Maybe<&2,J.Val>}
     string_split(w,rest,o,n,v,white,stop))))

def drained(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+w: List<&2,U32>,+xs: List<&2,U32>,
    -v: Ref.Val,-result: Ref.Sb,+cur: Scan.Cur(List.append(&2,U32,w,xs),t,n,i),ok: Scan.Oks(~Ref.is_ws,w),
    room: N.le(Scan.len(w),g),stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},
    pos: {Nat.add(Scan.len(xs),U32.to_nat(j)) == U32.to_nat(n) : Nat},
    done: {Ref.end.r(v,(Tree.reify(U32,t),j,Scan.first(xs))) == (Tree.reify(U32,t),result) : Array<U32> & Ref.Sb}) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0) == Space.run(f,g,t,n,result,0) : Maybe<&1,Ref.Val>}:
  -r : Array<U32> & U32 & U32 = (Tree.reify(U32,t),j,Scan.first(xs))
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),r,
    Hub.run.walk(~Ref.is_ws,w,g,xs,t,n,i,j,cur,ok,room,stop,pos)) :
    {Ref.runb(f,g,Ref.level.r(0,Ref.end.r(v,_)),n,False{},n) == Space.run(f,g,t,n,result,0) : Maybe<&1,Ref.Val>}
  %Equal.sym(Array<U32> & Ref.Sb,Ref.end.r(v,r),(Tree.reify(U32,t),result),done) :
    {Ref.runb(f,g,Ref.level.r(0,_),n,False{},n) == Space.run(f,g,t,n,result,0) : Maybe<&1,Ref.Val>}
  {==}

def packed_accept(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+w: List<&2,U32>,-v: Ref.Val,
    cur: Scan.Cur(List.append(&2,U32,w,Nil{}),t,n,i),ok: Scan.Oks(~Ref.is_ws,w),room: N.le(Scan.len(w),g)) ->
    {Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0) == Some{v} : Maybe<&1,Ref.Val>}:
  drained(1n+f,g,t,n,i,n,w,Nil{},v,Ref.BOk{v},cur,ok,room,{==},{==},{==})

def impossible_step(+c: U32,+i: U32,+t: Tree.Tree<U32>,-v: Ref.Val,e: {True{} == False{} : Bool}) ->
    {Ref.end.r(v,(Tree.reify(U32,t),i,c)) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  Empty.absurd({Ref.end.r(v,(Tree.reify(U32,t),i,c)) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},
    Shared.false_true(Equal.sym(Bool,True{},False{},e)))

# Split the low-bit prefixes that distinguish the four whitespace bytes and EOF.
def fail_low(+w: Word(32n),+i: U32,+t: Tree.Tree<U32>,-v: Ref.Val,
    ws: {Ref.is_ws(U32{Field.low(32n,8n,w)}) == False{} : Bool}) ->
    {Ref.end.r(v,(Tree.reify(U32,t),i,U32{Field.low(32n,8n,w)})) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},tail}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},tail}}}}}}}}: impossible_step(32,i,t,v,ws)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},tail}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},tail}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},tail}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},tail}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},tail}}}}}}}}: impossible_step(10,i,t,v,ws)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},tail}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},tail}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},tail}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},tail}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},tail}}}}}}}}: impossible_step(9,i,t,v,ws)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},tail}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},tail}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},tail}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},tail}}}}}}}}: impossible_step(13,i,t,v,ws)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},tail}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},tail}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},tail}}}}}: {==}
    case WCon{True{},WCon{True{},tail}}: {==}

def packed_fail(+c: U32,+i: U32,+t: Tree.Tree<U32>,-v: Ref.Val,ws: {Ref.is_ws(c) == False{} : Bool},
    octet: {Bytes.b8(c) == c : U32}) ->
    {Ref.end.r(v,(Tree.reify(U32,t),i,c)) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  +low : U32 = U32{Field.low(32n,8n,Field.word(c))}
  +e : {low == c : U32} = Equal.trans(U32,low,Bytes.b8(c),c,
    Equal.sym(U32,Bytes.b8(c),low,Field.and_mask_word(c,8)),octet)
  %e : {Ref.end.r(v,(Tree.reify(U32,t),i,_)) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
  fail_low(Field.word(c),i,t,v,(%Equal.sym(U32,low,c,e) : {Ref.is_ws(_) == False{} : Bool}; ws))

def packed_reject(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+w: List<&2,U32>,+c: U32,+tail: List<&2,U32>,
    -v: Ref.Val,+cur: Scan.Cur(List.append(&2,U32,w,c <> tail),t,n,i),ok: Scan.Oks(~Ref.is_ws,w),
    room: N.le(Scan.len(w),g),+stop: {Ref.is_ws(c) == False{} : Bool},octet: {Bytes.b8(c) == c : U32},
    pos: {Nat.add(Scan.len(c <> tail),U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
    {Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}:
  drained(1n+f,g,t,n,i,j,w,c <> tail,v,Ref.BFail{},cur,ok,room,stop,pos,packed_fail(c,j,t,v,stop,octet))
