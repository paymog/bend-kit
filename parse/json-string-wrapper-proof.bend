import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-string-run-proof.bend as Run

def inner(c: P.Cur) -> P.Res<List<&2,U32>>:
  P.left(~List<&2,U32>,~U32,~(f => P.many(~U32,~J.str.char,f)),~(f => P.char(34,f)),c)

def keep(x: P.Res<List<&2,U32>>) -> P.Res<List<&2,U32>>:
  P.keep.a(~List<&2,U32>,~U32,~(f => P.char(34,f)),x)

def skip(x: P.Res<U32>) -> P.Res<List<&2,U32>>:
  P.skip.a(~U32,~List<&2,U32>,~(e => P.left(~List<&2,U32>,~U32,~(f => P.many(~U32,~J.str.char,f)),~(f => P.char(34,f)),e)),x)

def chars(x: P.Res<List<&2,U32>>) -> P.Res<String>:
  P.map.r(~List<&2,U32>,~String,~J.chars,x)

def expose(+c: P.Cur) -> {J.str(c) == chars(skip(P.char(34,c))) : P.Res<String>}:
  {==}

def close(+inside: P.Cur,+mid: P.Cur,+end: P.Cur,+cs: List<&2,U32>,
    many: {P.many(~U32,~J.str.char,inside) == P.Ok{cs,mid} : P.Res<List<&2,U32>>},
    quote: {P.char(34,mid) == P.Ok{34,end} : P.Res<U32>}) ->
    {inner(inside) == P.Ok{cs,end} : P.Res<List<&2,U32>>}:
  %Equal.sym(P.Res<List<&2,U32>>,P.many(~U32,~J.str.char,inside),P.Ok{cs,mid},many) :
    {keep(_) == P.Ok{cs,end} : P.Res<List<&2,U32>>}
  Equal.cong(P.Res<U32>,P.Res<List<&2,U32>>,r => P.keep.b(List<&2,U32>,U32,cs,r),P.char(34,mid),P.Ok{34,end},quote)

def opened(+c: P.Cur,+inside: P.Cur,+end: P.Cur,+cs: List<&2,U32>,
    opening: {P.char(34,c) == P.Ok{34,inside} : P.Res<U32>},
    body: {inner(inside) == P.Ok{cs,end} : P.Res<List<&2,U32>>}) ->
    {J.str(c) == P.Ok{J.chars(cs),end} : P.Res<String>}:
  %Equal.sym(P.Res<String>,J.str(c),chars(skip(P.char(34,c))),expose(c)) : {_ == P.Ok{J.chars(cs),end} : P.Res<String>}
  %Equal.sym(P.Res<U32>,P.char(34,c),P.Ok{34,inside},opening) : {chars(skip(_)) == P.Ok{J.chars(cs),end} : P.Res<String>}
  Equal.cong(P.Res<List<&2,U32>>,P.Res<String>,chars,inner(inside),P.Ok{cs,end},body)

def plain(+p: String,+tail: String,+o: U32,+extra: Nat,
    ready: Token.All(~J.is_plain,p),bounds: Run.steps(p,U32.add(o,1))) ->
    {J.str(P.Cur{SCon{Chr{34},p ++ SCon{Chr{34},tail}},o,1n+Nat.add(String.length(p),extra)}) ==
      P.Ok{p,Token.advance(p ++ "\"",tail,U32.add(o,1),Nat.add(String.length(p),extra))} : P.Res<String>}:
  +n = Nat.add(String.length(p),extra)
  +rest : String = SCon{Chr{34},tail}
  +inside : P.Cur = P.Cur{p ++ rest,U32.add(o,1),n}
  +raw : P.Cur = P.Cur{SCon{Chr{34},p ++ rest},o,1n+n}
  +mid = Token.advance(p,rest,U32.add(o,1),n)
  +end = Token.advance(p ++ "\"",tail,U32.add(o,1),n)
  %Run.codes_text(p) : {J.str(raw) == P.Ok{_,end} : P.Res<String>}
  opened(raw,inside,end,Run.codes(p),{==},close(inside,mid,end,Run.codes(p),Run.raw_plain(p,tail,U32.add(o,1),extra,ready,bounds),
    Run.close_at(p,tail,U32.add(o,1),n)))
