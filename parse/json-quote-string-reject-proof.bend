import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-quote-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-string-failure-proof.bend as Fail
import ./json-quote-hex-failure-proof.bend as HexBad
import ./json-hex-agreement-proof.bend as Hex
import ./json-quote-lookahead-proof.bend as Look
import ./json-string-run-proof.bend as Run
import ./json-string-wrapper-proof.bend as Wrap
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span
import ./json-mixed-string-proof.bend as Mixed
import ./json-unicode-unit-proof.bend as U
import ./json-unicode-span-proof.bend as Unicode
import ./json-unicode-cursor-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def run(+f: Nat,+c: P.Cur,+acc: List<&2,U32>) -> P.Res<List<&2,U32>>:
  P.many.go(~U32,~J.str.char,f,c,acc,P.progress(U32,P.off(c),J.str.char(c)))

def body(+f: Nat,+c: P.Cur,+acc: List<&2,U32>) -> P.Res<List<&2,U32>>:
  Wrap.keep(run(f,c,acc))

def fence(+c: P.Cur,err: Fail.Failure<U32,J.str.char(c)>) -> Run.Fence(c):
  Fail.Failed{+i,+msg,eq} = err
  (i,msg,%Equal.sym(P.Res<U32>,J.str.char(c),P.Err{i,msg},eq) : {P.progress(U32,P.off(c),_) == P.Err{i,msg} : P.Res<U32>}; {==})

def stop_with(+f: Nat,+c: P.Cur,+acc: List<&2,U32>,many_ok: {P.many.go(~U32,~J.str.char,f,c,acc,P.progress(U32,P.off(c),J.str.char(c))) ==
    P.Ok{List.reverse(&2,U32,acc),c} : P.Res<List<&2,U32>>},close: Fail.Failure<U32,P.char(34,c)>) -> Fail.Failure<List<&2,U32>,body(f,c,acc)>:
  Fail.Failed{+at,+why,form} = close
  +res = P.many.go(~U32,~J.str.char,f,c,acc,P.progress(U32,P.off(c),J.str.char(c)))
  +out = List.reverse(&2,U32,acc)
  %Equal.sym(P.Res<List<&2,U32>>,res,P.Ok{out,c},many_ok) : Fail.Failure<List<&2,U32>,Wrap.keep(_)>
  %Equal.sym(P.Res<U32>,P.char(34,c),P.Err{at,why},form) : Fail.Failure<List<&2,U32>,P.keep.b(List<&2,U32>,U32,out,_)>
  Fail.Failed{at,why,{==}}

def stopped(+f: Nat,+c: P.Cur,+acc: List<&2,U32>,bad: Fail.Failure<U32,J.str.char(c)>,close: Fail.Failure<U32,P.char(34,c)>) ->
    Fail.Failure<List<&2,U32>,body(f,c,acc)>:
  stop_with(f,c,acc,Run.stop(f,c,acc,fence(c,bad)),close)

def short_miss(+e: U32,+s: String,+o: U32,+n: Nat,not_valid: {J.is_simple(e) == False{} : Bool}) ->
    Fail.Failure<U32,J.esc.one(P.Cur{SCon{Chr{92},SCon{Chr{e},s}},o,n})>:
  +j = U32.add(o,1)
  +k = P.dec(n)
  %Equal.sym(Bool,J.is_simple(e),False{},not_valid) :
    Fail.Failure<U32,P.map.r(~U32,~U32,~(x => J.esc.simple(x)),P.satisfy.if(_,e,s,j,k,"escape"))>
  Fail.Failed{j,"escape",{==}}

def short_prefix(+e: U32,+s: String,not_u: {U32.is_eq(e,117) == False{} : Bool}) ->
    {String.starts_with(SCon{Chr{92},SCon{Chr{e},s}},"\\u") == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(e,117),False{},not_u) : {String.starts_with.go.if(SNil{},s,_) == False{} : Bool}
  {==}

def bad_short(+e: U32,+s: String,+o: U32,+n: Nat,not_u: {U32.is_eq(e,117) == False{} : Bool},bad: {J.is_simple(e) == False{} : Bool}) ->
    Fail.Failure<U32,J.str.char(P.Cur{SCon{Chr{92},SCon{Chr{e},s}},o,n})>:
  +t : String = SCon{Chr{e},s}
  +p : String = SCon{Chr{92},t}
  +c : P.Cur = P.Cur{p,o,n}
  Fail.char_fail(c,Fail.raw_plain(92,t,o,n,{==}),Fail.syntax_u(c,Fail.prefix_miss(p,o,n,short_prefix(e,s,not_u))),short_miss(e,s,o,n,bad))

def no_escape(+o: U32,+n: Nat) -> Fail.Failure<U32,J.str.char(P.Cur{"\\",o,n})>:
  +c : P.Cur = P.Cur{"\\",o,n}
  Fail.char_fail(c,Fail.raw_plain(92,SNil{},o,n,{==}),Fail.syntax_u(c,Fail.prefix_miss("\\",o,n,{==})),Fail.Failed{U32.add(o,1),"escape",{==}})

def bad_unit(+s: String,+o: U32,+n: Nat,bad: Look.BadHex<s>) -> Fail.Failure<U32,J.str.char(P.Cur{"\\u" ++ s,o,n})>:
  +t : String = SCon{Chr{117},s}
  +c : P.Cur = P.Cur{"\\u" ++ s,o,n}
  Fail.char_fail(c,Fail.raw_plain(92,t,o,n,{==}),Fail.syntax_u(c,HexBad.unit(s,o,n,bad)),short_miss(117,s,o,n,{==}))

def no_quote_bit(b: Bool,+c: U32,test: {U32.is_eq(c,34) == b : Bool},yes: {Bool.not(b) == True{} : Bool}) -> {U32.is_eq(c,34) == False{} : Bool}:
  match b:
    case False{}: test
    case True{}: Empty.absurd({U32.is_eq(c,34) == False{} : Bool},Hex.false_true(yes))

def plain_no_quote(+c: U32,good: {J.is_plain(c) == True{} : Bool}) -> {U32.is_eq(c,34) == False{} : Bool}:
  +a = U32.is_le(32,c)
  +b = Bool.not(U32.is_eq(c,34))
  +d = Bool.not(U32.is_eq(c,92))
  no_quote_bit(U32.is_eq(c,34),c,{==},Look.and_left(b,d,Look.and_right(a,Bool.and(b,d),good)))

def close_piece(p: G.ScalarPiece,+rest: String,+o: U32,+n: Nat,good: G.allowed(p,rest)) ->
    Fail.Failure<U32,P.char(34,P.Cur{Token.Write(p,rest),o,n})>:
  match p:
    case G.Direct{+c}: Fail.no_char(c,rest,o,n,34,plain_no_quote(c,good))
    case G.ShortForm{+e}: Fail.no_char(92,SCon{Chr{e},rest},o,n,34,{==})
    case G.HexScalar{+q}: Fail.no_char(92,SCon{Chr{117},U.text(q) ++ rest},o,n,34,{==})
    case G.LoneLow{+q}: Fail.no_char(92,SCon{Chr{117},U.text(q) ++ rest},o,n,34,{==})
    case G.LoneHigh{+q}: Fail.no_char(92,SCon{Chr{117},U.text(q) ++ rest},o,n,34,{==})
    case G.SurrogatePair{+q,+r}: Fail.no_char(92,SCon{Chr{117},U.text(q) ++ U.spell(r,rest)},o,n,34,{==})

def run_step(+f: Nat,+c: P.Cur,+d: P.Cur,+v: U32,+acc: List<&2,U32>,hit: {P.progress(U32,P.off(c),J.str.char(c)) == P.Ok{v,d} : P.Res<U32>}) ->
    {run(1n+f,c,acc) == run(f,d,v <> acc) : P.Res<List<&2,U32>>}:
  %Equal.sym(P.Res<U32>,P.progress(U32,P.off(c),J.str.char(c)),P.Ok{v,d},hit) :
    {P.many.go(~U32,~J.str.char,1n+f,c,acc,_) == run(f,d,v <> acc) : P.Res<List<&2,U32>>}
  {==}

def carry(+a: P.Res<List<&2,U32>>,+b: P.Res<List<&2,U32>>,eq: {a == b : P.Res<List<&2,U32>>},
    rest: Fail.Failure<List<&2,U32>,b>) -> Fail.Failure<List<&2,U32>,a>:
  %Equal.sym(P.Res<List<&2,U32>>,a,b,eq) : Fail.Failure<List<&2,U32>,_>
  rest

def advance(+f: Nat,+c: P.Cur,+d: P.Cur,+v: U32,+acc: List<&2,U32>,
    tick: {J.str.char(c) == P.Ok{v,d} : P.Res<U32>},inc: {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool},
    rest: Fail.Failure<List<&2,U32>,body(f,d,v <> acc)>) -> Fail.Failure<List<&2,U32>,body(1n+f,c,acc)>:
  carry(body(1n+f,c,acc),body(f,d,v <> acc),
    Equal.cong(P.Res<List<&2,U32>>,P.Res<List<&2,U32>>,Wrap.keep,run(1n+f,c,acc),run(f,d,v <> acc),
      run_step(f,c,d,v,acc,Mixed.progress(c,d,v,inc,tick))),rest)

def extent(g: Span.Glyph,+s: String,+o: U32) -> {G.extent(g,s,o) == Nat.add(String.length(Token.write_glyph(g,s)),U32.to_nat(o)) : Nat}:
  match g:
    case Span.Glyph{c,w,v}: {==}

def continue(g: Span.Glyph,+s: String,+f: Nat,+o: U32,+n: Nat,+acc: List<&2,U32>,+lim: Nat,
    tick: G.take_piece(g,s,o,n),room: {U32.is_lt(o,P.off(G.next(g,o,n))) == True{} : Bool} &
      N.lt(Nat.add(String.length(s),U32.to_nat(P.off(G.next(g,o,n)))),lim),
    recur: @+off: U32 -> @+fuel: Nat -> @+ch: U32 -> N.lt(Nat.add(String.length(s),U32.to_nat(off)),lim) ->
      Fail.Failure<List<&2,U32>,body(f,P.Cur{s,off,fuel},ch <> acc)>) -> Fail.Failure<List<&2,U32>,body(1n+f,P.Cur{Token.write_glyph(g,s),o,n},acc)>:
  match g:
    case Span.Glyph{+c,+w,+v}:
      (inc,bound) = room
      +j = P.off(Span.skip(c,w,o,n))
      +k = P.fuel(Span.skip(c,w,o,n))
      advance(f,P.Cur{SCon{Chr{c},w ++ s},o,n},P.Cur{s,j,k},v,acc,tick,inc,recur(j,k,v,bound))

def stopped_unit(+f: Nat,+s: String,+o: U32,+n: Nat,+acc: List<&2,U32>,bad: Look.BadHex<s>) ->
    Fail.Failure<List<&2,U32>,body(f,P.Cur{"\\u" ++ s,o,n},acc)>:
  stopped(f,P.Cur{"\\u" ++ s,o,n},acc,bad_unit(s,o,n,bad),Fail.no_char(92,SCon{Chr{117},s},o,n,34,{==}))

def high_hit(+q: U.Quad,+s: String,+o: U32,+n: Nat,hi: {J.is_hi(U.value(q)) == True{} : Bool},digits: U.digits(q),
    safe: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)),
    failed: Fail.Failure<U32,J.u.lo(U.end_at(q,s,o,n))>) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) == P.Ok{65533,U.end_at(q,s,o,n)} : P.Res<U32>}:
  Fail.Failed{at,msg,eq} = failed
  U.high_lone(q,s,o,n,at,msg,digits,safe,hi,eq)

def low_malformed(+q: U.Quad,+s: String,+o: U32,+n: Nat,bad: Look.BadHex<s>) ->
    Fail.Failure<U32,J.u.lo(U.end_at(q,"\\u" ++ s,o,n))>:
  +w = U.text(q)
  +x = U32.add(o,2)
  +y = Nat.sub(n,2n)
  +mid = U.end_at(q,"\\u" ++ s,o,n)
  +j = P.off(U.end_at(q,SNil{},o,n))
  +k = P.fuel(U.end_at(q,SNil{},o,n))
  +at : P.Cur = P.Cur{"\\u" ++ s,j,k}
  %Equal.sym(P.Cur,mid,at,Unicode.cursor_suffix(w,"\\u" ++ s,x,y)) : Fail.Failure<U32,J.u.lo(_)>
  Fail.bound(~U32,~U32,~(v => d => J.lo.k(v,d)),J.esc.u(at),HexBad.unit(s,j,k,bad))

def follower_step(+q: U.Quad,+s: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(G.extent(G.glyph(G.LoneHigh{q}),"\\u" ++ s,o),lim),digits: U.digits(q),hi: {J.is_hi(U.value(q)) == True{} : Bool},
    bad: Look.BadHex<s>) -> G.take_piece(G.glyph(G.LoneHigh{q}),"\\u" ++ s,o,n):
  +rest = "\\u" ++ s
  +room = G.unicode_room(q,rest,o,lim,fit)
  Unicode.aligned_hit(q,rest,o,n,65533,lim,cap,room,Cursor.post_prefix(o,String.length(U.text(q)),lim,cap,room),
    safe => high_hit(q,rest,o,n,hi,digits,safe,low_malformed(q,s,o,n,bad)))

def nonhex_copy(+s: String,+a: U32,+b: U32,+c: U32,+d: U32,+t: String,
    +eq: {s == U.text(U.Quad{a,b,c,d}) ++ t : String},+bad: {Look.hexes(a,b,c,d) == False{} : Bool}) ->
    Look.BadHex<s> & Look.BadHex<s>:
  (Look.NonHex{a,b,c,d,t,eq,bad},Look.NonHex{a,b,c,d,t,eq,bad})

def copy_bad(+s: String,why: Look.BadHex<s>) -> Look.BadHex<s> & Look.BadHex<s>:
  match why:
    case Look.Incomplete{+size}: (Look.Incomplete{size},Look.Incomplete{size})
    case Look.NonHex{+a,+b,+c,+d,+tail,form,bad}: nonhex_copy(s,a,b,c,d,tail,form,bad)

def follow_more(+f: Nat,+q: U.Quad,+s: String,+o: U32,+n: Nat,+acc: List<&2,U32>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(Nat.add(String.length(U.spell(q,"\\u" ++ s)),U32.to_nat(o)),lim),hi: {J.is_hi(U.value(q)) == True{} : Bool},
    digits: U.digits(q),faults: Look.BadHex<s> & Look.BadHex<s>) -> Fail.Failure<List<&2,U32>,body(1n+f,P.Cur{U.spell(q,"\\u" ++ s),o,n},acc)>:
  (first,last) = faults
  +g = G.glyph(G.LoneHigh{q})
  +rest = "\\u" ++ s
  continue(g,rest,f,o,n,acc,lim,follower_step(q,s,o,n,lim,cap,fit,digits,hi,first),G.consume(g,rest,o,n,lim,cap,fit),
    +j => +k => +v => _ => stopped_unit(f,s,j,k,v <> acc,last))

def follower(f: Nat,+q: U.Quad,+s: String,+o: U32,+n: Nat,+acc: List<&2,U32>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(U.spell(q,"\\u" ++ s)),U32.to_nat(o)),lim),hi: {J.is_hi(U.value(q)) == True{} : Bool},
    digits: U.digits(q),bad: Look.BadHex<s>) -> Fail.Failure<List<&2,U32>,body(f,P.Cur{U.spell(q,"\\u" ++ s),o,n},acc)>:
  match f:
    case 0n:
      stop_with(0n,P.Cur{U.spell(q,"\\u" ++ s),o,n},acc,{==},Fail.no_char(92,SCon{Chr{117},U.text(q) ++ ("\\u" ++ s)},o,n,34,{==}))
    case 1n+ +p: follow_more(p,q,s,o,n,acc,lim,cap,fit,hi,digits,copy_bad(s,bad))

def here(+f: Nat,+s: String,+o: U32,+n: Nat,+acc: List<&2,U32>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(s),U32.to_nat(o)),lim),reason: Token.Reject<s>) -> Fail.Failure<List<&2,U32>,body(f,P.Cur{s,o,n},acc)>:
  match reason:
    case Token.MissingClose{eq}:
      %Equal.sym(String,s,SNil{},eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      stopped(f,P.Cur{SNil{},o,n},acc,Fail.ended(o,n),Fail.Failed{o,P.quote("\""),{==}})
    case Token.BadRaw{+c,+tail,eq,close,slash,raw}:
      %Equal.sym(String,s,SCon{Chr{c},tail},eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      stopped(f,P.Cur{SCon{Chr{c},tail},o,n},acc,Fail.raw(c,tail,o,n,slash,raw),Fail.no_char(c,tail,o,n,34,close))
    case Token.MissingEscape{eq}:
      %Equal.sym(String,s,"\\",eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      stopped(f,P.Cur{"\\",o,n},acc,no_escape(o,n),Fail.no_char(92,SNil{},o,n,34,{==}))
    case Token.BadShort{+e,+tail,eq,not_u,bad}:
      %Equal.sym(String,s,SCon{Chr{92},SCon{Chr{e},tail}},eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      stopped(f,P.Cur{SCon{Chr{92},SCon{Chr{e},tail}},o,n},acc,bad_short(e,tail,o,n,not_u,bad),Fail.no_char(92,SCon{Chr{e},tail},o,n,34,{==}))
    case Token.BadUnit{+tail,eq,bad}:
      %Equal.sym(String,s,"\\u" ++ tail,eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      stopped_unit(f,tail,o,n,acc,bad)
    case Token.BadFollower{+q,+tail,+eq,hi,digits,bad}:
      +whole = U.spell(q,"\\u" ++ tail)
      %Equal.sym(String,s,whole,eq) : Fail.Failure<List<&2,U32>,body(f,P.Cur{_,o,n},acc)>
      follower(f,q,tail,o,n,acc,lim,cap,(%eq : N.lt(Nat.add(String.length(_),U32.to_nat(o)),lim); fit),hi,digits,bad)

def replay(f: Nat,+s: String,+o: U32,+n: Nat,+acc: List<&2,U32>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(s),U32.to_nat(o)),lim),path: Read.BadPath<s>) -> Fail.Failure<List<&2,U32>,body(f,P.Cur{s,o,n},acc)>:
  match f path:
    case _ Read.Here{reason}: here(f,s,o,n,acc,lim,cap,fit,reason)
    case 0n Read.Later{+p,+rest,form,allowed,bad}:
      +whole = Token.Write(p,rest)
      %Equal.sym(String,s,whole,form) : Fail.Failure<List<&2,U32>,body(0n,P.Cur{_,o,n},acc)>
      stop_with(0n,P.Cur{whole,o,n},acc,{==},close_piece(p,rest,o,n,allowed))
    case 1n+ +k Read.Later{+p,+rest,form,allowed,bad}:
      +g = G.glyph(p)
      +whole = Token.write(p,rest)
      +same : {s == whole : String} = Equal.trans(String,s,Token.Write(p,rest),whole,form,Token.write_exact(p,rest))
      +room : N.lt(G.extent(g,rest,o),lim) =
        (%Equal.sym(Nat,G.extent(g,rest,o),Nat.add(String.length(whole),U32.to_nat(o)),extent(g,rest,o)) : N.lt(_,lim);
         %same : N.lt(Nat.add(String.length(_),U32.to_nat(o)),lim); fit)
      %Equal.sym(String,s,whole,same) : Fail.Failure<List<&2,U32>,body(1n+k,P.Cur{_,o,n},acc)>
      continue(g,rest,k,o,n,acc,lim,G.decide(p,rest,o,n,lim,cap,allowed,room),G.consume(g,rest,o,n,lim,cap,room),
        +j => +left => +v => bound => replay(k,rest,j,left,v <> acc,lim,cap,bound,bad))

def many_entry(+c: P.Cur) ->
    {P.many(~U32,~J.str.char,c) == run(P.fuel(c),c,Nil{}) : P.Res<List<&2,U32>>}:
  {==}

def body_entry(+c: P.Cur) -> {Wrap.inner(c) == body(P.fuel(c),c,Nil{}) : P.Res<List<&2,U32>>}:
  +m = P.many(~U32,~J.str.char,c)
  +r = run(P.fuel(c),c,Nil{})
  Equal.trans(P.Res<List<&2,U32>>,Wrap.inner(c),Wrap.keep(m),body(P.fuel(c),c,Nil{}),{==},
    Equal.cong(P.Res<List<&2,U32>>,P.Res<List<&2,U32>>,Wrap.keep,m,r,many_entry(c)))

def quoted_form(+s: String,+o: U32,+n: Nat,
    failure: Fail.Failure<List<&2,U32>,body(P.dec(n),P.Cur{s,U32.add(o,1),P.dec(n)},Nil{})>) ->
    Fail.Failure<String,J.str(P.Cur{SCon{Chr{34},s},o,n})>:
  Fail.Failed{+at,+why,eq} = failure
  +start : P.Cur = P.Cur{SCon{Chr{34},s},o,n}
  +inside : P.Cur = P.Cur{s,U32.add(o,1),P.dec(n)}
  +opening : {P.char(34,start) == P.Ok{34,inside} : P.Res<U32>} = {==}
  +out = Equal.trans(P.Res<List<&2,U32>>,Wrap.inner(inside),body(P.fuel(inside),inside,Nil{}),P.Err{at,why},body_entry(inside),eq)
  %Equal.sym(P.Res<String>,J.str(start),Wrap.chars(Wrap.skip(P.char(34,start))),Wrap.expose(start)) : Fail.Failure<String,_>
  %Equal.sym(P.Res<U32>,P.char(34,start),P.Ok{34,inside},opening) : Fail.Failure<String,Wrap.chars(Wrap.skip(_))>
  Fail.Failed{at,why,Equal.cong(P.Res<List<&2,U32>>,P.Res<String>,Wrap.chars,Wrap.inner(inside),P.Err{at,why},out)}

def quoted(+s: String,+o: U32,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(s),U32.to_nat(U32.add(o,1))),lim),path: Read.BadPath<s>) ->
    Fail.Failure<String,J.str(P.Cur{SCon{Chr{34},s},o,n})>:
  quoted_form(s,o,n,replay(P.dec(n),s,U32.add(o,1),P.dec(n),Nil{},lim,cap,fit,path))
