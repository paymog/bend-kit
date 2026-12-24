import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-leaf-proof.bend as Leaf
import ./json-reference.bend as Project
import ./json-root-proof.bend as Root
import ./json-whitespace-proof.bend as Space
import ./json-token-proof.bend as Token
import ./json-number-string-proof.bend as Number
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-input-cursor-proof.bend as Input
import ./json-valid.bend as Domain
import ../encoding/utf8-spec.bend as Utf8
import ../json/parser-proof.bend as K
import ../json/hub/parser-proof.bend as HK
import ../json/value-scan-proof.bend as Model
import ../json/hub/value-scan-proof.bend as Packed
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def string_leaf(lit: K.Literal,+s: String,+o: U32,+n: Nat) ->
    {J.leaf(P.Cur{K.literal.text(lit) ++ s,o,n}) ==
      P.Ok{Project.value(HK.literal.value(lit)),P.Cur{s,U32.add(o,K.literal.size(lit)),Nat.sub(n,String.length(K.literal.text(lit)))}} : P.Res<J.Val>}:
  match lit:
    case K.NullWord{}: Leaf.null_at(s,o,n)
    case K.TrueWord{}: Leaf.true_at(s,o,n)
    case K.FalseWord{}: Leaf.false_at(s,o,n)

def string_open(lit: K.Literal,+initial: P.Cur,+w: String,+s: String,+o: U32,+n: Nat,
    ws: {J.ws(initial) == P.Ok{w,P.Cur{K.literal.text(lit) ++ s,o,n}} : P.Res<String>}) ->
    {J.open(initial) ==
      P.Ok{P.Leaf{Project.value(HK.literal.value(lit))},P.Cur{s,U32.add(o,K.literal.size(lit)),Nat.sub(n,String.length(K.literal.text(lit)))}} :
      P.Res<P.Step<J.Val,J.Fr>>}:
  match lit:
    case K.NullWord{}:
      Leaf.open_leaf(initial,P.Cur{"null" ++ s,o,n},P.Cur{s,U32.add(o,4),Nat.sub(n,4n)},w,J.Null{},o,P.quote("["),o,P.quote("{"),ws,
        Leaf.arr_miss(110,"ull" ++ s,o,n,{==}),Leaf.obj_miss(110,"ull" ++ s,o,n,{==}),string_leaf(K.NullWord{},s,o,n))
    case K.TrueWord{}:
      Leaf.open_leaf(initial,P.Cur{"true" ++ s,o,n},P.Cur{s,U32.add(o,4),Nat.sub(n,4n)},w,J.Flag{True{}},o,P.quote("["),o,P.quote("{"),ws,
        Leaf.arr_miss(116,"rue" ++ s,o,n,{==}),Leaf.obj_miss(116,"rue" ++ s,o,n,{==}),string_leaf(K.TrueWord{},s,o,n))
    case K.FalseWord{}:
      Leaf.open_leaf(initial,P.Cur{"false" ++ s,o,n},P.Cur{s,U32.add(o,5),Nat.sub(n,5n)},w,J.Flag{False{}},o,P.quote("["),o,P.quote("{"),ws,
        Leaf.arr_miss(102,"alse" ++ s,o,n,{==}),Leaf.obj_miss(102,"alse" ++ s,o,n,{==}),string_leaf(K.FalseWord{},s,o,n))

def keyword_stop(lit: K.Literal,+s: String) -> Token.Stopped(~J.is_ws,K.literal.text(lit) ++ s):
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def size(lit: K.Literal) -> {U32.to_nat(K.literal.size(lit)) == String.length(K.literal.text(lit)) : Nat}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def positive(lit: K.Literal) -> N.lt(0n,U32.to_nat(K.literal.size(lit))):
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def progress(+k: U32,+i: U32,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(Nat.add(U32.to_nat(i),U32.to_nat(k)),lim),
    pos: N.lt(0n,U32.to_nat(k))) -> {U32.is_lt(0,U32.add(i,k)) == True{} : Bool}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(k)
  +j = U32.add(i,k)
  +e = L.u32_add_nat(i,k,N.lt_of_lt_of_le(Nat.add(a,b),lim,L.pow2(32n),fit,cap))
  %Equal.sym(Bool,U32.is_lt(0,j),Nat.is_lt(0n,U32.to_nat(j)),L.u32_is_lt_nat(0,j)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(j),Nat.add(a,b),e) : {Nat.is_lt(0n,_) == True{} : Bool}
  N.lt_of_lt_of_le(0n,b,Nat.add(a,b),pos,N.le_add_left(b,a))

def source(+w: String,+lit: K.Literal,+s: String) -> String:
  w ++ (K.literal.text(lit) ++ s)

def string_mid(+w: String,+lit: K.Literal,+s: String) -> P.Cur:
  Token.advance(w,K.literal.text(lit) ++ s,0,String.length(source(w,lit,s)))

def string_replay(+w: String,+lit: K.Literal,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    ws: Token.All(~J.is_ws,w),fit: N.lt(String.length(source(w,lit,s)),lim)) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source(w,lit,s))) ==
      P.Ok{Project.value(HK.literal.value(lit)),P.Cur{s,U32.add(P.off(string_mid(w,lit,s)),K.literal.size(lit)),
        Nat.sub(P.fuel(string_mid(w,lit,s)),String.length(K.literal.text(lit)))}} : P.Res<J.Val>}:
  +text = K.literal.text(lit)
  +src = source(w,lit,s)
  +m = string_mid(w,lit,s)
  +i = P.off(m)
  +left = P.fuel(m)
  +v = Project.value(HK.literal.value(lit))
  +j = U32.add(i,K.literal.size(lit))
  +end = Nat.sub(left,String.length(text))
  +hole : N.lt(Nat.add(U32.to_nat(i),String.length(text ++ s)),lim) = Number.fit_after(w,text ++ s,0,String.length(src),lim,cap,fit)
  +room : N.lt(Nat.add(U32.to_nat(i),U32.to_nat(K.literal.size(lit))),lim) =
    (%Equal.sym(Nat,U32.to_nat(K.literal.size(lit)),String.length(text),size(lit)) : N.lt(Nat.add(U32.to_nat(i),_),lim);
     Number.prefix_room(text,s,i,lim,hole))
  +c = P.start(src)
  +r = text ++ s
  +skip = Equal.trans(P.Res<String>,J.ws(c),P.Ok{w,m},P.Ok{w,Number.place(r,m)},
    Token.scan(~J.is_ws,w,r,0,String.length(src),ws,keyword_stop(lit,s)),
    Equal.cong(P.Cur,P.Res<String>,at => P.Ok{w,at},m,Number.place(r,m),Number.at_tail(w,r,0,String.length(src))))
  Root.replay(c,v,s,j,end,string_open(lit,c,w,s,i,left,skip),
    progress(K.literal.size(lit),i,lim,cap,room,positive(lit)))

def wire_literal(lit: K.Literal,+s: String) ->
    {Domain.codes(Utf8.encode(K.literal.text(lit) ++ s)) == List.append(&2,U32,Model.lit.bytes(lit),Domain.codes(Utf8.encode(s))) : List<&2,U32>}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def packed_stop(lit: K.Literal,+xs: List<&2,U32>) -> {Ref.is_ws(Scan.first(List.append(&2,U32,Model.lit.bytes(lit),xs))) == False{} : Bool}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def wire_source(+w: String,+lit: K.Literal,+s: String,ws: Token.All(~J.is_ws,w)) ->
    {Domain.codes(Utf8.encode(source(w,lit,s))) ==
      List.append(&2,U32,Domain.codes(w),List.append(&2,U32,Model.lit.bytes(lit),Domain.codes(Utf8.encode(s)))) : List<&2,U32>}:
  +r = K.literal.text(lit) ++ s
  +one = List.append(&2,U32,Domain.codes(w),Domain.codes(Utf8.encode(r)))
  +two = List.append(&2,U32,Model.lit.bytes(lit),Domain.codes(Utf8.encode(s)))
  Equal.trans(List<&2,U32>,Domain.codes(Utf8.encode(source(w,lit,s))),one,List.append(&2,U32,Domain.codes(w),two),
    Space.codes(w,r,ws),Equal.cong(List<&2,U32>,List<&2,U32>,xs => List.append(&2,U32,Domain.codes(w),xs),Domain.codes(Utf8.encode(r)),two,
      wire_literal(lit,s)))

def packed_replay(+w: List<&2,U32>,+lit: K.Literal,+s: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+f: Nat,+start_at: U32,+i: U32,+j: U32,
    -stack: List<&1,Ref.Open>,+depth: U32,+cur: Scan.Cur(List.append(&2,U32,w,List.append(&2,U32,Model.lit.bytes(lit),s)),t,n,start_at),
    ws: Scan.Oks(~Ref.is_ws,w),room: N.le(Scan.len(w),g),
    +e1: {Nat.add(Scan.len(List.append(&2,U32,Model.lit.bytes(lit),s)),U32.to_nat(i)) == U32.to_nat(n) : Nat},
    e2: {Nat.add(Scan.len(s),U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{start_at,stack},depth) == Space.run(f,g,t,n,Ref.BAfter{HK.literal.value(lit),j,stack},depth) : Maybe<&1,Ref.Val>}:
  +r = List.append(&2,U32,Model.lit.bytes(lit),s)
  -start = Space.run(1n+f,g,t,n,Ref.BValue{start_at,stack},depth)
  -mid = Space.run(1n+f,g,t,n,Ref.BValue{i,stack},depth)
  -end = Space.run(f,g,t,n,Ref.BAfter{HK.literal.value(lit),j,stack},depth)
  Equal.trans(Maybe<&1,Ref.Val>,start,mid,end,
    Space.packed_value(w,r,t,n,g,f,start_at,i,stack,depth,cur,ws,room,packed_stop(lit,s),e1),
    Packed.lit.scan(Config.Loose{},lit,s,f,g,t,n,i,j,stack,depth,Scan.cur.drop(w,r,t,n,start_at,i,cur,e1),e2))

def at_cursor(+w: String,+lit: K.Literal,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+t: Tree.Tree<U32>,+n: U32,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+valid: Utf8.scalars(s),fit: N.lt(String.length(source(w,lit,s)),lim),
    cur: Scan.Cur(Domain.codes(Utf8.encode(source(w,lit,s))),t,n,0)) ->
    {Project.result(Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)})) == J.parse(source(w,lit,s)) : Maybe<&2,J.Val>}:
  +p = Domain.codes(w)
  +r = Domain.codes(Utf8.encode(s))
  +k = Model.lit.bytes(lit)
  +q = List.append(&2,U32,k,r)
  +g = Space.fuel(n)
  +f = Nat.mul(U32.to_nat(n),4n)
  +i = Offset.advance(Scan.len(p),0)
  +j = Offset.advance(Scan.len(k),i)
  +m = string_mid(w,lit,s)
  +bounded : N.le(U32.to_nat(n),g) = Space.enough(U32.to_nat(n))
  +whole : Scan.Cur(List.append(&2,U32,p,q),t,n,0) = (%wire_source(w,lit,s,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,0); cur)
  +word = Suffix.cursor_after(p,q,t,n,0,whole)
  +tail = Suffix.cursor_after(k,r,t,n,i,word)
  -got = Space.run(4n+f,g,t,n,Ref.BValue{0,Nil{}},0)
  -end = Space.run(3n+f,g,t,n,Ref.BAfter{HK.literal.value(lit),j,Nil{}},0)
  +run = packed_replay(p,lit,r,t,n,g,3n+f,0,i,j,Nil{},0,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
    Suffix.run_room(p,q,t,n,0,g,whole,bounded),Scan.cur.len(q,t,n,i,word),Scan.cur.len(r,t,n,j,tail))
  %Equal.sym(Nat,g,4n+f,N.add_comm(f,4n)) :
    {Project.result(Space.run(_,g,t,n,Ref.BValue{0,Nil{}},0)) == J.parse(source(w,lit,s)) : Maybe<&2,J.Val>}
  Equal.trans(Maybe<&2,J.Val>,Project.result(got),Project.result(end),J.parse(source(w,lit,s)),
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,got,end,run),
    Suffix.after_value(source(w,lit,s),s,U32.add(P.off(m),K.literal.size(lit)),Nat.sub(P.fuel(m),String.length(K.literal.text(lit))),f,g,t,n,j,
      HK.literal.value(lit),tail,bounded,valid,string_replay(w,lit,s,lim,cap,Space.chars_ok(w,white),fit)))

def document(+w: String,+lit: K.Literal,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(source(w,lit,s),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(source(w,lit,s)))) == J.parse(source(w,lit,s)) : Maybe<&2,J.Val>}:
  (+valid,+capacity) = text
  +src = source(w,lit,s)
  +t = Input.tree(src)
  +n = Input.count(src)
  +rest = Suffix.valid_tail(w,K.literal.text(lit) ++ s,valid)
  %Equal.sym(Bytes.Bytes,Ref.utf8(src),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,text)) :
    {Project.result(Ref.parse.bytes(_)) == J.parse(src) : Maybe<&2,J.Val>}
  at_cursor(w,lit,s,lim,cap,t,n,white,Suffix.valid_tail(K.literal.text(lit),s,rest),Root.char_fits(src,lim,capacity),
    Input.cursor(src,lim,cap,text))
