import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-leaf-proof.bend as Leaf
import ./json-value-miss-proof.bend as Miss
import ./json-keyword-match-proof.bend as Match
import ./json-whitespace-proof.bend as Space
import ./json-token-proof.bend as Token
import ./json-number-string-proof.bend as Number
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-input-cursor-proof.bend as Input
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ../encoding/utf8-spec.bend as Utf8
import ../json/parser-proof.bend as K
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def headed(+lit: K.Literal,+tail: String) -> String:
  SCon{Chr{K.literal.first(lit)},tail}

def string_fails(+c: P.Cur,+w: String,+h: U32,+tail: String,+o: U32,+n: Nat,
    ws: {J.ws(c) == P.Ok{w,P.Cur{SCon{Chr{h},tail},o,n}} : P.Res<String>},
    a: {U32.is_eq(h,91) == False{} : Bool},b: {U32.is_eq(h,123) == False{} : Bool},q: {U32.is_eq(h,34) == False{} : Bool},
    minus: {U32.is_eq(h,45) == False{} : Bool},zero: {U32.is_eq(h,48) == False{} : Bool},digit: {J.is_digit1(h) == False{} : Bool},
    nl: {P.lit("null",P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("null")} : P.Res<String>},
    tr: {P.lit("true",P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("true")} : P.Res<String>},
    fl: {P.lit("false",P.Cur{SCon{Chr{h},tail},o,n}) == P.Err{o,P.quote("false")} : P.Res<String>}) ->
    {J.open(c) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}:
  +mid : P.Cur = P.Cur{SCon{Chr{h},tail},o,n}
  Miss.open_miss(c,mid,w,o,ws,Leaf.arr_miss(h,tail,o,n,a),Leaf.obj_miss(h,tail,o,n,b),
    Miss.leaf_miss(mid,o,nl,tr,fl,Leaf.string_miss(h,tail,o,n,q),Miss.number_miss(h,tail,o,n,minus,zero,digit)))

def string_dispatch(lit: K.Literal,+c: P.Cur,+w: String,+tail: String,+o: U32,+n: Nat,
    ws: {J.ws(c) == P.Ok{w,P.Cur{headed(lit,tail),o,n}} : P.Res<String>},
    miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {J.open(c) == P.Err{o,Space.eof_want()} : P.Res<P.Step<J.Val,J.Fr>>}:
  match lit:
    case K.NullWord{}:
      string_fails(c,w,110,tail,o,n,ws,{==},{==},{==},{==},{==},{==},Miss.lit_miss("null",SCon{Chr{110},tail},o,n,miss),
        Leaf.miss(116,"rue",110,tail,o,n,{==}),Leaf.miss(102,"alse",110,tail,o,n,{==}))
    case K.TrueWord{}:
      string_fails(c,w,116,tail,o,n,ws,{==},{==},{==},{==},{==},{==},Leaf.miss(110,"ull",116,tail,o,n,{==}),
        Miss.lit_miss("true",SCon{Chr{116},tail},o,n,miss),Leaf.miss(102,"alse",116,tail,o,n,{==}))
    case K.FalseWord{}:
      string_fails(c,w,102,tail,o,n,ws,{==},{==},{==},{==},{==},{==},Leaf.miss(110,"ull",102,tail,o,n,{==}),
        Leaf.miss(116,"rue",102,tail,o,n,{==}),Miss.lit_miss("false",SCon{Chr{102},tail},o,n,miss))

def white_stop(lit: K.Literal,+tail: String) -> Token.Stopped(~J.is_ws,headed(lit,tail)):
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def string_reject(+w: String,+lit: K.Literal,+tail: String,white: Token.All(~J.is_ws,w),
    miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {J.parse(w ++ headed(lit,tail)) == None{} : Maybe<&2,J.Val>}:
  +s = headed(lit,tail)
  +src = w ++ s
  +n = String.length(src)
  +c = P.start(src)
  +d = Token.advance(w,s,0,n)
  +placed = Number.place(s,d)
  +o = P.off(d)
  +left = P.fuel(d)
  +ws = Equal.trans(P.Res<String>,J.ws(c),P.Ok{w,d},P.Ok{w,placed},Token.scan(~J.is_ws,w,s,0,n,white,white_stop(lit,tail)),
    Equal.cong(P.Cur,P.Res<String>,p => P.Ok{w,p},d,placed,Number.at_tail(w,s,0,n)))
  Space.rejects_open(src,o,Space.eof_want(),string_dispatch(lit,c,w,tail,o,left,ws,miss))

def word_ascii(lit: K.Literal) -> Match.ascii(K.literal.text(lit)):
  match lit:
    case K.NullWord{}: ({==},({==},({==},({==},Unit{}))))
    case K.TrueWord{}: ({==},({==},({==},({==},Unit{}))))
    case K.FalseWord{}: ({==},({==},({==},({==},({==},Unit{})))))

def first(lit: K.Literal,+tail: String) ->
    {Scan.first(Domain.codes(Utf8.encode(headed(lit,tail)))) == K.literal.first(lit) : U32}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def packed_stop(lit: K.Literal) -> {Ref.is_ws(K.literal.first(lit)) == False{} : Bool}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def step_fail(lit: K.Literal,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>,
    found: {Ref.word(Tree.reify(U32,t),n,K.literal.text(lit),i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}) ->
    {Ref.value.b((Tree.reify(U32,t),K.literal.first(lit)),n,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  match lit:
    case K.NullWord{}:
      %Equal.sym(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,"null",i),(Tree.reify(U32,t),False{}),found) :
        {Ref.lit.b(i,4,Ref.Null{},stack,_) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
      {==}
    case K.TrueWord{}:
      %Equal.sym(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,"true",i),(Tree.reify(U32,t),False{}),found) :
        {Ref.lit.b(i,4,Ref.Flag{True{}},stack,_) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
      {==}
    case K.FalseWord{}:
      %Equal.sym(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,"false",i),(Tree.reify(U32,t),False{}),found) :
        {Ref.lit.b(i,5,Ref.Flag{False{}},stack,_) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
      {==}

def packed_fail(+lit: K.Literal,+tail: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+f: Nat,+g: Nat,-stack: List<&1,Ref.Open>,+depth: U32,
    +valid: Utf8.scalars(headed(lit,tail)),
    +cur: Scan.Cur(Domain.codes(Utf8.encode(headed(lit,tail))),t,n,i),miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,stack},depth) == None{} : Maybe<&1,Ref.Val>}:
  +s = headed(lit,tail)
  +xs = Domain.codes(Utf8.encode(s))
  +e = first(lit,tail)
  +stop : {Ref.is_ws(Scan.first(xs)) == False{} : Bool} = (%Equal.sym(U32,Scan.first(xs),K.literal.first(lit),e) : {Ref.is_ws(_) == False{} : Bool}; packed_stop(lit))
  +found = Match.agreement(K.literal.text(lit),s,t,n,i,word_ascii(lit),valid,cur)
  +step : {Ref.value.b((Tree.reify(U32,t),Scan.first(xs)),n,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb} =
    (%Equal.sym(U32,Scan.first(xs),K.literal.first(lit),e) : {Ref.value.b((Tree.reify(U32,t),_),n,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb};
     step_fail(lit,t,n,i,stack,(%miss : {Ref.word(Tree.reify(U32,t),n,K.literal.text(lit),i) == (Tree.reify(U32,t),_) : Array<U32> & Bool}; found)))
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BValue{i,stack},depth),Space.run(f,g,t,n,Ref.BFail{},depth),None{},
    Lead.value.step(Config.Loose{},f,g,t,n,i,xs,stack,depth,Ref.BFail{},cur,stop,step),Space.packed_fail(f,g,t,n,depth))

def packed_reject(+w: String,+lit: K.Literal,+tail: String,+t: Tree.Tree<U32>,+n: U32,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),valid: Utf8.scalars(headed(lit,tail)),
    cur: Scan.Cur(Domain.codes(Utf8.encode(w ++ headed(lit,tail))),t,n,0),
    miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == None{} : Maybe<&1,Ref.Val>}:
  +s = headed(lit,tail)
  +p = Domain.codes(w)
  +xs = Domain.codes(Utf8.encode(s))
  +g = Space.fuel(n)
  +f = Nat.mul(U32.to_nat(n),4n)
  +i = Offset.advance(Scan.len(p),0)
  +whole : Scan.Cur(List.append(&2,U32,p,xs),t,n,0) = (%Space.codes(w,s,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,0); cur)
  +rest = Suffix.cursor_after(p,xs,t,n,0,whole)
  +stop : {Ref.is_ws(Scan.first(xs)) == False{} : Bool} =
    (%Equal.sym(U32,Scan.first(xs),K.literal.first(lit),first(lit,tail)) : {Ref.is_ws(_) == False{} : Bool}; packed_stop(lit))
  %Equal.sym(Nat,g,4n+f,N.add_comm(f,4n)) : {Space.run(_,g,t,n,Ref.BValue{0,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(4n+f,g,t,n,Ref.BValue{0,Nil{}},0),Space.run(4n+f,g,t,n,Ref.BValue{i,Nil{}},0),None{},
    Space.packed_value(p,xs,t,n,g,3n+f,0,i,Nil{},0,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
      Suffix.run_room(p,xs,t,n,0,g,whole,Space.enough(U32.to_nat(n))),stop,Scan.cur.len(xs,t,n,i,rest)),
    packed_fail(lit,tail,t,n,i,3n+f,g,Nil{},0,valid,rest,miss))

def packed_document(+w: String,+lit: K.Literal,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ headed(lit,tail),lim),
    miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {Ref.parse.bytes(Ref.utf8(w ++ headed(lit,tail))) == None{} : Maybe<&1,Ref.Val>}:
  (valid,size) = text
  +s = headed(lit,tail)
  +src = w ++ s
  +t = Input.tree(src)
  +n = Input.count(src)
  %Equal.sym(Bytes.Bytes,Ref.utf8(src),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,text)) :
    {Ref.parse.bytes(_) == None{} : Maybe<&1,Ref.Val>}
  packed_reject(w,lit,tail,t,n,white,Suffix.valid_tail(w,s,valid),Input.cursor(src,lim,cap,text),miss)

def document(+w: String,+lit: K.Literal,+tail: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ headed(lit,tail),lim),
    +miss: {String.starts_with(headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ headed(lit,tail)))) == J.parse(w ++ headed(lit,tail)) : Maybe<&2,J.Val>}:
  +src = w ++ headed(lit,tail)
  Equal.trans(Maybe<&2,J.Val>,Project.result(Ref.parse.bytes(Ref.utf8(src))),None{},J.parse(src),
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,Ref.parse.bytes(Ref.utf8(src)),None{},packed_document(w,lit,tail,lim,cap,white,text,miss)),
    Equal.sym(Maybe<&2,J.Val>,J.parse(src),None{},string_reject(w,lit,tail,Space.chars_ok(w,white),miss)))
