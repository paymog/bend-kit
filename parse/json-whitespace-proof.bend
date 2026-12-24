import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-input-cursor-proof.bend as Input
import ./json-token-proof.bend as Token
import ./json-string-run-proof.bend as Run
import ./json-number-lex-proof.bend as Num
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Hub
import ../json/number-scan-proof.bend as Packed
import ../bytes/append-proof.bend as Word
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def or_assoc(a: Bool,+b: Bool,+c: Bool) -> {Bool.or(Bool.or(a,b),c) == Bool.or(a,Bool.or(b,c)) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def four(+a: Bool,+b: Bool,+c: Bool,+d: Bool) ->
    {Bool.or(a,Bool.or(b,Bool.or(c,d))) == Bool.or(Bool.or(Bool.or(a,b),c),d) : Bool}:
  +lhs = Bool.or(a,Bool.or(b,Bool.or(c,d)))
  +mid = Bool.or(Bool.or(a,b),Bool.or(c,d))
  +rhs = Bool.or(Bool.or(Bool.or(a,b),c),d)
  Equal.sym(Bool,rhs,lhs,Equal.trans(Bool,rhs,mid,lhs,or_assoc(Bool.or(a,b),c,d),or_assoc(a,b,Bool.or(c,d))))

# Both tests recognize exactly the four RFC 8259 whitespace code points.
def classify(+c: U32) -> {J.is_ws(c) == Ref.is_ws(c) : Bool}:
  four(U32.is_eq(c,32),U32.is_eq(c,9),U32.is_eq(c,10),U32.is_eq(c,13))

def ascii_hit(+c: U32,+d: U32,eq: {c == d : U32},small: {U32.is_lt(d,128) == True{} : Bool}) -> {U32.is_lt(c,128) == True{} : Bool}:
  %Equal.sym(U32,c,d,eq) : {U32.is_lt(_,128) == True{} : Bool}
  small

def ascii_at(a: Bool,b: Bool,c: Bool,d: Bool,+x: U32,
    e0: {U32.is_eq(x,32) == a : Bool},e1: {U32.is_eq(x,9) == b : Bool},e2: {U32.is_eq(x,10) == c : Bool},e3: {U32.is_eq(x,13) == d : Bool},
    ok: {Bool.or(a,Bool.or(b,Bool.or(c,d))) == True{} : Bool}) -> {U32.is_lt(x,128) == True{} : Bool}:
  match a b c d:
    case True{} _ _ _: ascii_hit(x,32,Word.u32_eq_true(x,32,e0),{==})
    case False{} True{} _ _: ascii_hit(x,9,Word.u32_eq_true(x,9,e1),{==})
    case False{} False{} True{} _: ascii_hit(x,10,Word.u32_eq_true(x,10,e2),{==})
    case False{} False{} False{} True{}: ascii_hit(x,13,Word.u32_eq_true(x,13,e3),{==})
    case False{} False{} False{} False{}: Empty.absurd({U32.is_lt(x,128) == True{} : Bool},Packed.false_true(ok))

def ascii(+c: U32,ok: {J.is_ws(c) == True{} : Bool}) -> {U32.is_lt(c,128) == True{} : Bool}:
  ascii_at(U32.is_eq(c,32),U32.is_eq(c,9),U32.is_eq(c,10),U32.is_eq(c,13),c,{==},{==},{==},{==},ok)

def codes(p: String,+s: String,ws: Token.All(~J.is_ws,p)) ->
    {Domain.codes(Utf8.encode(p ++ s)) == List.append(&2,U32,Domain.codes(p),Domain.codes(Utf8.encode(s))) : List<&2,U32>}:
  match p:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (ok,rest) = ws
      +u = Utf8.encode(t ++ s)
      +r = List.append(&2,U32,Domain.codes(t),Domain.codes(Utf8.encode(s)))
      %Equal.sym(Bool,U32.is_lt(c,128),True{},ascii(c,ok)) : {Domain.codes(Utf8.point(_,c,u)) == c <> r : List<&2,U32>}
      Equal.cong(List<&2,U32>,List<&2,U32>,xs => c <> xs,Domain.codes(u),r,codes(t,s,rest))

def bytes_ok(p: String,ws: Token.All(~J.is_ws,p)) -> Scan.Oks(~Ref.is_ws,Domain.codes(p)):
  match p:
    case SNil{}: Unit{}
    case SCon{Chr{+c},t}:
      (ok,rest) = ws
      ((%classify(c) : {_ == True{} : Bool}; ok),bytes_ok(t,rest))

def string_body(c: P.Cur) -> P.Res<P.Step<J.Val,J.Fr>>:
  P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
    ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),c)

def string_open(+p: String,+s: String,+o: U32,+left: Nat,ws: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,s)) ->
    {J.open(P.Cur{p ++ s,o,left}) == string_body(Token.advance(p,s,o,left)) : P.Res<P.Step<J.Val,J.Fr>>}:
  +end = Token.advance(p,s,o,left)
  %Equal.sym(P.Res<String>,J.ws(P.Cur{p ++ s,o,left}),P.Ok{p,end},Token.scan(~J.is_ws,p,s,o,left,ws,stop)) :
    {P.skip.a(~String,~P.Step<J.Val,J.Fr>,~(d => P.alt(~P.Step<J.Val,J.Fr>,~J.arr.open,
      ~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_) ==
      string_body(end) : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def run(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,st: Ref.Sb,+depth: U32) -> Maybe<&1,Ref.Val>:
  Ref.runb(f,g,(Tree.reify(U32,t),st,depth),n,False{},n)

def packed_value(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+f: Nat,+i: U32,+j: U32,
    -stack: List<&1,Ref.Open>,+depth: U32,+cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),
    ok: Scan.Oks(~Ref.is_ws,p),room: N.le(Scan.len(p),g),+stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},
    +pos: {Nat.add(Scan.len(xs),U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
    {run(1n+f,g,t,n,Ref.BValue{i,stack},depth) == run(1n+f,g,t,n,Ref.BValue{j,stack},depth) : Maybe<&1,Ref.Val>}:
  -r : Array<U32> & U32 & U32 = (Tree.reify(U32,t),j,Scan.first(xs))
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),r,
    Hub.run.walk(~Ref.is_ws,p,g,xs,t,n,i,j,cur,ok,room,stop,pos)) :
    {Ref.runb(f,g,Ref.level.r(depth,Ref.value.r(n,stack,_)),n,False{},n) == run(1n+f,g,t,n,Ref.BValue{j,stack},depth) : Maybe<&1,Ref.Val>}
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,j),r,
    Hub.run.stop(~Ref.is_ws,g,xs,t,n,j,Scan.cur.drop(p,xs,t,n,i,j,cur,pos),stop)) :
    {Ref.runb(f,g,Ref.level.r(depth,Ref.value.r(n,stack,r)),n,False{},n) == Ref.runb(f,g,Ref.level.r(depth,Ref.value.r(n,stack,_)),n,False{},n) : Maybe<&1,Ref.Val>}
  {==}

def joined(+a: String,+b: String) -> String:
  P.alt.join(String.eq(a,b),a,b)

def merge(~A: Data,+o: U32,+a: String,+b: String) -> {P.alt.e(A,o,a,P.Err{o,b}) == P.Err{o,joined(a,b)} : P.Res<A>}:
  +same = Equal.trans(Cmp,U32.cmp(o,o),Nat.cmp(U32.to_nat(o),U32.to_nat(o)),EQ{},L.u32_cmp_nat(o,o),Run.nat_cmp(U32.to_nat(o)))
  %Equal.sym(Cmp,U32.cmp(o,o),EQ{},same) : {P.alt.pick(A,_,o,a,o,b) == P.Err{o,joined(a,b)} : P.Res<A>}
  {==}

def prepend(~A: Data,+o: U32,+a: String,+b: String,+r: P.Res<A>,e: {r == P.Err{o,b} : P.Res<A>}) ->
    {P.alt.e(A,o,a,r) == P.Err{o,joined(a,b)} : P.Res<A>}:
  %Equal.sym(P.Res<A>,r,P.Err{o,b},e) : {P.alt.e(A,o,a,_) == P.Err{o,joined(a,b)} : P.Res<A>}
  merge(~A,o,a,b)

def num_want() -> String:
  joined(P.quote("0"),"digit")

def seq_error(~A: Data,~B: Data,~p: P.Cur -> P.Res<A>,~q: P.Cur -> P.Res<B>,+c: P.Cur,+o: U32,+why: String,
    h: {p(c) == P.Err{o,why} : P.Res<A>}) -> {P.seq(~A,~B,~p,~q,c) == P.Err{o,why} : P.Res<P.Both(A,B)>}:
  %Equal.sym(P.Res<A>,p(c),P.Err{o,why},h) : {P.seq.a(~A,~B,~q,_) == P.Err{o,why} : P.Res<P.Both(A,B)>}
  {==}

def num_body_eof(+o: U32,+n: Nat) -> {J.num.body(P.Cur{SNil{},o,n}) == P.Err{o,num_want()} : P.Res<Num.Parts()>}:
  +c : P.Cur = P.Cur{SNil{},o,n}
  seq_error(~String,~P.Both(Maybe<&2,String>,Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>),~J.int,
    ~(d => P.seq(~Maybe<&2,String>,~Maybe<&2,P.Both(U32,P.Both(Maybe<&2,U32>,String))>,~J.frac,~J.exp,d)),
    c,o,num_want(),merge(~String,o,P.quote("0"),"digit"))

def number_eof(+o: U32,+n: Nat) -> {J.num(P.Cur{SNil{},o,n}) == P.Err{o,num_want()} : P.Res<String>}:
  +c : P.Cur = P.Cur{SNil{},o,n}
  %Equal.sym(P.Res<Num.Parts()>,J.num.body(c),P.Err{o,num_want()},num_body_eof(o,n)) :
    {P.text.r(P.Both(Maybe<&2,U32>,Num.Parts()),SNil{},o,P.seq.b(Maybe<&2,U32>,Num.Parts(),None{},_)) ==
       P.Err{o,num_want()} : P.Res<String>}
  {==}

def leaf_want() -> String:
  joined(P.quote("null"),joined(P.quote("true"),joined(P.quote("false"),joined(P.quote("\""),num_want()))))

def leaf_eof(+o: U32,+n: Nat) -> {J.leaf(P.Cur{SNil{},o,n}) == P.Err{o,leaf_want()} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{SNil{},o,n}
  %Equal.sym(P.Res<String>,J.num(c),P.Err{o,num_want()},number_eof(o,n)) :
    {P.alt.e(J.Val,o,P.quote("null"),P.alt.e(J.Val,o,P.quote("true"),P.alt.e(J.Val,o,P.quote("false"),
      P.alt.e(J.Val,o,P.quote("\""),P.map.r(~String,~J.Val,~(s => J.Num{s}),_))))) == P.Err{o,leaf_want()} : P.Res<J.Val>}
  +q = joined(P.quote("\""),num_want())
  +f = joined(P.quote("false"),q)
  +t = joined(P.quote("true"),f)
  +rq = P.alt.e(J.Val,o,P.quote("\""),P.Err{o,num_want()})
  +rf = P.alt.e(J.Val,o,P.quote("false"),rq)
  +rt = P.alt.e(J.Val,o,P.quote("true"),rf)
  prepend(~J.Val,o,P.quote("null"),t,rt,prepend(~J.Val,o,P.quote("true"),f,rf,
    prepend(~J.Val,o,P.quote("false"),q,rq,merge(~J.Val,o,P.quote("\""),num_want()))))

def eof_want() -> String:
  joined(P.quote("["),joined(P.quote("{"),leaf_want()))

def body_eof(+o: U32,+n: Nat) -> {string_body(P.Cur{SNil{},o,n}) == P.Err{o,eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}:
  +c : P.Cur = P.Cur{SNil{},o,n}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.arr.open(c),P.Err{o,P.quote("[")},merge(~P.Step<J.Val,J.Fr>,o,P.quote("["),P.quote("["))) :
    {P.alt.r(~P.Step<J.Val,J.Fr>,~(e => P.alt(~P.Step<J.Val,J.Fr>,~J.obj.open,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),e)),c,_) == P.Err{o,eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.obj.open(c),P.Err{o,P.quote("{")},merge(~P.Step<J.Val,J.Fr>,o,P.quote("{"),P.quote("{"))) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.r(~P.Step<J.Val,J.Fr>,
      ~(f => P.map(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),~J.leaf,f)),c,_)) == P.Err{o,eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(P.Res<J.Val>,J.leaf(c),P.Err{o,leaf_want()},leaf_eof(o,n)) :
    {P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("["),P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),
      P.map.r(~J.Val,~P.Step<J.Val,J.Fr>,~(v => P.Leaf{v}),_))) == P.Err{o,eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
  prepend(~P.Step<J.Val,J.Fr>,o,P.quote("["),joined(P.quote("{"),leaf_want()),
    P.alt.e(P.Step<J.Val,J.Fr>,o,P.quote("{"),P.Err{o,leaf_want()}),merge(~P.Step<J.Val,J.Fr>,o,P.quote("{"),leaf_want()))

def advance_eof(p: String,+o: U32,+left: Nat) ->
    {string_body(Token.advance(p,SNil{},o,left)) == P.Err{P.off(Token.advance(p,SNil{},o,left)),eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}:
  match p:
    case SNil{}: body_eof(o,left)
    case SCon{h,t}: advance_eof(t,U32.add(o,1),P.dec(left))

def rejects_open(+s: String,+o: U32,+why: String,
    fail: {J.open(P.start(s)) == P.Err{o,why} : P.Res<P.Step<J.Val,J.Fr>>}) -> {J.parse(s) == None{} : Maybe<&2,J.Val>}:
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.start(s)),P.Err{o,why},fail) :
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,
       P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,1n+String.length(s),P.progress(P.Step<J.Val,J.Fr>,0,_),Nil{})))) ==
       None{} : Maybe<&2,J.Val>}
  {==}

def string_empty(+s: String,ws: Token.All(~J.is_ws,s)) -> {J.parse(s) == None{} : Maybe<&2,J.Val>}:
  +d = Token.advance(s,SNil{},0,String.length(s))
  +end = P.off(d)
  rejects_open(s,end,eof_want(),%Token.append_empty(s) :
    {J.open(P.Cur{_,0,String.length(s)}) == P.Err{end,eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{s ++ SNil{},0,String.length(s)}),string_body(d),P.Err{end,eof_want()},
      string_open(s,SNil{},0,String.length(s),ws,Unit{}),advance_eof(s,0,String.length(s))))

def chars_ok(p: String,ws: Scan.Oks(~J.is_ws,Domain.codes(p))) -> Token.All(~J.is_ws,p):
  match p:
    case SNil{}: Unit{}
    case SCon{Chr{c},t}:
      (ok,rest) = ws
      (ok,chars_ok(t,rest))

def empty_codes(+p: String,ws: Token.All(~J.is_ws,p)) ->
    {Domain.codes(Utf8.encode(p)) == List.append(&2,U32,Domain.codes(p),Nil{}) : List<&2,U32>}:
  %Token.append_empty(p) : {Domain.codes(Utf8.encode(_)) == List.append(&2,U32,Domain.codes(p),Nil{}) : List<&2,U32>}
  codes(p,SNil{},ws)

def packed_fail(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+depth: U32) ->
    {run(f,g,t,n,Ref.BFail{},depth) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+k: {==}

def packed_number_eof(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32) ->
    {run(f,g,t,n,Ref.BNum{n,n,0,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+k:
      %Hub.pk.end(t,n,n,{==}) :
        {Ref.runb(k,g,Ref.level.r(0,Ref.num.r(n,0,Nil{},Ref.pos.of(n,_))),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
      packed_fail(k,g,t,n,0)

def packed_eof(+t: Tree.Tree<U32>,+n: U32,+g: Nat,+f: Nat,cur: Scan.Cur(Nil{},t,n,n)) ->
    {run(1n+f,g,t,n,Ref.BValue{n,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}:
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,n),(Tree.reify(U32,t),n,256),
    Hub.run.stop(~Ref.is_ws,g,Nil{},t,n,n,cur,{==})) :
    {Ref.runb(f,g,Ref.level.r(0,Ref.value.r(n,Nil{},_)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
  packed_number_eof(f,g,t,n)

def fuel(+n: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(n),4n),4n)

def enough(+n: Nat) -> N.le(n,Nat.add(Nat.mul(n,4n),4n)):
  +m = Nat.mul(n,4n)
  +h : N.le(n,m) = (%N.mul_one(n) : N.le(_,m); N.mul_le_mul_left(1n,4n,n,{==}))
  N.le_trans(n,m,Nat.add(m,4n),h,N.le_add_right(m,4n))

def run_room(+p: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,cur: Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0)) ->
    N.le(Scan.len(p),fuel(n)):
  +whole = List.append(&2,U32,p,Nil{})
  +k = Scan.len(whole)
  +m = Scan.len(p)
  +e = Equal.trans(Nat,k,Nat.add(m,0n),m,Scan.len.append(p,Nil{}),N.add_zero(m))
  +total : {m == U32.to_nat(n) : Nat} =
    (%e : {_ == U32.to_nat(n) : Nat}
     %N.add_zero(k) : {_ == U32.to_nat(n) : Nat}
     Scan.cur.len(whole,t,n,0,cur))
  %Equal.sym(Nat,m,U32.to_nat(n),total) : N.le(_,fuel(n))
  enough(U32.to_nat(n))

def packed_empty_at(+p: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+cur: Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0),
    ws: Scan.Oks(~Ref.is_ws,p)) -> {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == None{} : Maybe<&1,Ref.Val>}:
  +m = Nat.mul(U32.to_nat(n),4n)
  +g = fuel(n)
  +f : Nat = 3n+m
  %Equal.sym(Nat,g,1n+f,N.add_comm(m,4n)) : {run(_,g,t,n,Ref.BValue{0,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}
  Equal.trans(Maybe<&1,Ref.Val>,run(1n+f,g,t,n,Ref.BValue{0,Nil{}},0),run(1n+f,g,t,n,Ref.BValue{n,Nil{}},0),None{},
    packed_value(p,Nil{},t,n,g,f,0,n,Nil{},0,cur,ws,run_room(p,t,n,cur),{==},{==}),
    packed_eof(t,n,g,f,Scan.cur.drop(p,Nil{},t,n,0,n,cur,{==})))

def packed_empty(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+txt: Domain.Text(s,lim),+ws: Scan.Oks(~J.is_ws,Domain.codes(s))) ->
    {Ref.parse.bytes(Ref.utf8(s)) == None{} : Maybe<&1,Ref.Val>}:
  +p = Domain.codes(s)
  +t = Input.tree(s)
  +n = Input.count(s)
  %Equal.sym(Bytes.Bytes,Ref.utf8(s),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(s,lim,cap,txt)) :
    {Ref.parse.bytes(_) == None{} : Maybe<&1,Ref.Val>}
  cur : Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0) =
    (%empty_codes(s,chars_ok(s,ws)) : Scan.Cur(_,t,n,0); Input.cursor(s,lim,cap,txt))
  packed_empty_at(p,t,n,cur,bytes_ok(s,chars_ok(s,ws)))

def rejects(+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),txt: Domain.Text(s,lim),+ws: Scan.Oks(~J.is_ws,Domain.codes(s))) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}:
  %Equal.sym(Maybe<&1,Ref.Val>,Ref.parse.bytes(Ref.utf8(s)),None{},packed_empty(s,lim,cap,txt,ws)) :
    {Project.result(_) == J.parse(s) : Maybe<&2,J.Val>}
  Equal.sym(Maybe<&2,J.Val>,J.parse(s),None{},string_empty(s,chars_ok(s,ws)))
