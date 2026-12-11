import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./parse.bend as P
import ./json-whitespace-proof.bend as Space
import ./json-number-grammar-proof.bend as Grammar
import ./json-number-string-proof.bend as Number
import ./json-valid.bend as Domain
import ./json-document-end-proof.bend as End
import ./json-payload-proof.bend as Payload
import ./json-reference.bend as Project
import ./json-whitespace-split-proof.bend as Split
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as Arith
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../bytes/append-proof.bend as Offset
import ../json/value-model.bend as Model
import ../lemmas/array.bend as Tree
import ../json/scan-proof.bend as Scan
import ../json/value-step-proof.bend as Seg
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def not_ascii_space(+h: U32,+lo: N.le(48n,U32.to_nat(h))) -> {Ref.is_ws(h) == False{} : Bool}:
  %Space.classify(h) : {_ == False{} : Bool}
  Number.no_whitespace(h,Grammar.digit_not(h,32,{==},lo),Grammar.digit_not(h,9,{==},lo),
    Grammar.digit_not(h,10,{==},lo),Grammar.digit_not(h,13,{==},lo))

def tag_stop(+tag: U32,+q: U32,+hi: U32,ok: {U32.is_le(q,hi) == True{} : Bool},
    fit: N.le(Nat.add(U32.to_nat(tag),U32.to_nat(hi)),L.pow2(8n)),lo: N.le(48n,U32.to_nat(tag))) ->
    {Ref.is_ws(U32.add(tag,q)) == False{} : Bool}:
  +b = U32.add(tag,q)
  +k = U32.to_nat(tag)
  +u = U32.to_nat(q)
  +j = U32.to_nat(b)
  +e = Arith.tag.nat(tag,q,hi,ok,fit)
  not_ascii_space(b,(%Equal.sym(Nat,j,Nat.add(k,u),e) : N.le(48n,_);
    N.le_trans(48n,k,Nat.add(k,u),lo,N.le_add_right(k,u))))

def stop_three(b: Bool,+c: U32,+tail: String,eq: {U32.is_lt(c,65536) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {Ref.is_ws(Scan.first(Domain.codes(Utf8.point.three(b,c,tail)))) == False{} : Bool}:
  match b:
    case True{}:
      tag_stop(224,U32.shrn(c,12n),15,Arith.shift12.le(c,65535,Arith.lt.prev(c,65536,65535,{==},{==},eq)),{==},{==})
    case False{}:
      tag_stop(240,U32.shrn(c,18n),4,Arith.shift18.le(c,1114111,bound),{==},{==})

def stop_two(b: Bool,+c: U32,+tail: String,eq: {U32.is_lt(c,2048) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {Ref.is_ws(Scan.first(Domain.codes(Utf8.point.two(b,c,tail)))) == False{} : Bool}:
  match b:
    case True{}:
      tag_stop(192,U32.shrn(c,6n),31,Arith.shift6.le(c,2047,Arith.lt.prev(c,2048,2047,{==},{==},eq)),{==},{==})
    case False{}: stop_three(U32.is_lt(c,65536),c,tail,{==},bound)

def stop_point(b: Bool,+c: U32,+tail: String,h: {J.is_ws(c) == False{} : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {Ref.is_ws(Scan.first(Domain.codes(Utf8.point(b,c,tail)))) == False{} : Bool}:
  match b:
    case True{}: (%Space.classify(c) : {_ == False{} : Bool}; h)
    case False{}: stop_two(U32.is_lt(c,2048),c,tail,{==},bound)

def wire_stop(rest: String,stop: Token.Stopped(~J.is_ws,rest),valid: Utf8.scalars(rest)) ->
    {Ref.is_ws(Scan.first(Domain.codes(Utf8.encode(rest)))) == False{} : Bool}:
  match rest:
    case SNil{}: {==}
    case SCon{Chr{+c},tail}:
      ((bound,nosurrogate),more) = valid
      stop_point(U32.is_lt(c,128),c,Utf8.encode(tail),stop,bound)

def cursor_after(p: List<&2,U32>,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    cur: Scan.Cur(List.append(&2,U32,p,r),t,n,i)) -> Scan.Cur(r,t,n,Offset.advance(Scan.len(p),i)):
  match p:
    case Nil{}: cur
    case Con{+h,+xs}:
      cursor_after(xs,r,t,n,U32.add(i,1),Scan.cur.next(h,List.append(&2,U32,xs,r),t,n,i,cur))

def run_room(+w: List<&2,U32>,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,
    cur: Scan.Cur(List.append(&2,U32,w,r),t,n,i),enough: N.le(U32.to_nat(n),g)) ->
    N.le(Scan.len(w),g):
  +p = Scan.len(w)
  +all = List.append(&2,U32,w,r)
  +size = Scan.len(all)
  N.le_trans(p,size,g,Seg.grow.pre(w,r),N.le_trans(size,U32.to_nat(n),g,Seg.rem.le(all,t,n,i,cur),enough))

def packed_eof(xs: List<&2,U32>,v: Ref.Val) -> Maybe<&1,Ref.Val>:
  match xs:
    case Nil{}: Some{v}
    case Con{h,t}: None{}

def packed_at(xs: List<&2,U32>,+w: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-v: Ref.Val,
    +cur: Scan.Cur(List.append(&2,U32,w,xs),t,n,i),room: N.le(U32.to_nat(n),g),ws: Scan.Oks(~Ref.is_ws,w),
    stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},octs: Model.octets(xs)) ->
    {Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0) == packed_eof(xs,v) : Maybe<&1,Ref.Val>}:
  match xs:
    case Nil{}:
      End.packed_accept(f,g,t,n,i,w,v,cur,ws,run_room(w,Nil{},t,n,i,g,cur,room))
    case Con{+h,+r}:
      (first,more) = octs
      +xs : List<&2,U32> = h <> r
      +j = Offset.advance(Scan.len(w),i)
      End.packed_reject(f,g,t,n,i,j,w,h,r,v,cur,ws,run_room(w,xs,t,n,i,g,cur,room),stop,first,
        Scan.cur.len(xs,t,n,j,cursor_after(w,xs,t,n,i,cur)))

def empty_three(b: Bool,+h: U32,+t: String,-v: Ref.Val) ->
    {packed_eof(Domain.codes(Utf8.point.three(b,h,t)),v) == None{} : Maybe<&1,Ref.Val>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def empty_two(b: Bool,+h: U32,+t: String,-v: Ref.Val) ->
    {packed_eof(Domain.codes(Utf8.point.two(b,h,t)),v) == None{} : Maybe<&1,Ref.Val>}:
  match b:
    case True{}: {==}
    case False{}: empty_three(U32.is_lt(h,65536),h,t,v)

def empty_point(b: Bool,+h: U32,+t: String,-v: Ref.Val) ->
    {packed_eof(Domain.codes(Utf8.point(b,h,t)),v) == None{} : Maybe<&1,Ref.Val>}:
  match b:
    case True{}: {==}
    case False{}: empty_two(U32.is_lt(h,2048),h,t,v)

def empty_agrees(r: String,-v: Ref.Val) ->
    {Project.result(packed_eof(Domain.codes(Utf8.encode(r)),v)) == End.at_eof(r,Project.value(v)) : Maybe<&2,J.Val>}:
  match r:
    case SNil{}: {==}
    case SCon{Chr{+h},+t}:
      Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,packed_eof(Domain.codes(Utf8.encode(SCon{Chr{h},t})),v),None{},
        empty_point(U32.is_lt(h,128),h,Utf8.encode(t),v))

def nonspace(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{h},t}: {J.is_ws(h) == False{} : Bool}

def string_stop(s: String,h: nonspace(s)) -> Token.Stopped(~J.is_ws,s):
  match s:
    case SNil{}: h
    case SCon{Chr{c},t}: h

def packed_suffix(+w: String,+r: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-v: Ref.Val,
    cur: Scan.Cur(Domain.codes(Utf8.encode(w ++ r)),t,n,i),room: N.le(U32.to_nat(n),g),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),stop: nonspace(r),+valid: Utf8.scalars(r)) ->
    {Project.result(Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)) == End.at_eof(r,Project.value(v)) : Maybe<&2,J.Val>}:
  +pre = Domain.codes(w)
  +rest = Domain.codes(Utf8.encode(r))
  -got = Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)
  -ans = packed_eof(rest,v)
  +wire = Space.codes(w,r,Space.chars_ok(w,white))
  +packed = packed_at(rest,pre,f,g,t,n,i,v,
    (%wire : Scan.Cur(_,t,n,i); cur),
    room,Space.bytes_ok(w,Space.chars_ok(w,white)),wire_stop(r,string_stop(r,stop),valid),
    Payload.mask_octets(Utf8.encode(r),Round.mask(r,valid)))
  Equal.trans(Maybe<&2,J.Val>,Project.result(got),Project.result(ans),End.at_eof(r,Project.value(v)),
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,got,ans,packed),empty_agrees(r,v))

def agreement(+source: String,+w: String,+r: String,+o: U32,+left: Nat,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,v: Ref.Val,
    cur: Scan.Cur(Domain.codes(Utf8.encode(w ++ r)),t,n,i),room: N.le(U32.to_nat(n),g),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+stop: nonspace(r),valid: Utf8.scalars(r),
    string: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{Project.value(v),P.Cur{w ++ r,o,left}} : P.Res<J.Val>}) ->
    {Project.result(Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)) == J.parse(source) : Maybe<&2,J.Val>}:
  +s = w ++ r
  +p = Project.value(v)
  -final = End.at_eof(r,p)
  -mid = J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{p,P.Cur{s,o,left}})))
  +string_end = Equal.trans(Maybe<&2,J.Val>,J.parse(source),mid,final,End.string_result(source,s,o,left,p,string),
    End.string_split(w,r,o,left,p,Space.chars_ok(w,white),string_stop(r,stop)))
  Equal.trans(Maybe<&2,J.Val>,Project.result(Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)),final,J.parse(source),
    packed_suffix(w,r,f,g,t,n,i,v,cur,room,white,stop,valid),Equal.sym(Maybe<&2,J.Val>,J.parse(source),final,string_end))

def white_data(w: String,h: Token.All(~J.is_ws,w)) -> Scan.Oks(~J.is_ws,Domain.codes(w)):
  match w:
    case SNil{}: h
    case SCon{Chr{c},t}:
      (first,more) = h
      (first,white_data(t,more))

def stop_data(s: String,h: Token.Stopped(~J.is_ws,s)) -> nonspace(s):
  match s:
    case SNil{}: h
    case SCon{Chr{c},t}: h

def valid_tail(w: String,+s: String,valid: Utf8.scalars(w ++ s)) -> Utf8.scalars(s):
  match w:
    case SNil{}: valid
    case SCon{Chr{c},t}:
      (head,more) = valid
      valid_tail(t,s,more)

def split_tail(+source: String,+s: String,+o: U32,+left: Nat,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,v: Ref.Val,
    split: Split.Split<s>,cur: Scan.Cur(Domain.codes(Utf8.encode(s)),t,n,i),room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),
    string: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{Project.value(v),P.Cur{s,o,left}} : P.Res<J.Val>}) ->
    {Project.result(Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)) == J.parse(source) : Maybe<&2,J.Val>}:
  Split.Split{+w,+r,+same,white,stop} = split
  +all = w ++ r
  agreement(source,w,r,o,left,f,g,t,n,i,v,
    (%same : Scan.Cur(Domain.codes(Utf8.encode(_)),t,n,i); cur),room,white_data(w,white),stop_data(r,stop),
    valid_tail(w,r,(%same : Utf8.scalars(_); valid)),
    (%same :
      {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{Project.value(v),P.Cur{_,o,left}} : P.Res<J.Val>}; string))

def after_value(+source: String,+s: String,+o: U32,+left: Nat,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,v: Ref.Val,
    cur: Scan.Cur(Domain.codes(Utf8.encode(s)),t,n,i),room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),
    string: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{Project.value(v),P.Cur{s,o,left}} : P.Res<J.Val>}) ->
    {Project.result(Space.run(3n+f,g,t,n,Ref.BAfter{v,i,Nil{}},0)) == J.parse(source) : Maybe<&2,J.Val>}:
  split_tail(source,s,o,left,f,g,t,n,i,v,Split.split(s),cur,room,valid,string)
