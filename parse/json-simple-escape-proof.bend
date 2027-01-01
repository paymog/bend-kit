import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-run-proof.bend as Run

def tail_escape(+e: U32,+tail: String,+o: U32,+n: Nat,h: {J.is_simple(e) == True{} : Bool}) ->
    {P.map(~U32,~U32,~(x => J.esc.simple(x)),~(c => P.satisfy(~J.is_simple,"escape",c)),P.Cur{SCon{Chr{e},tail},o,n}) ==
      P.Ok{J.esc.simple(e),P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}:
  %Equal.sym(Bool,J.is_simple(e),True{},h) :
    {P.map.r(~U32,~U32,~(x => J.esc.simple(x)),P.satisfy.if(_,e,tail,o,n,"escape")) ==
      P.Ok{J.esc.simple(e),P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}
  {==}

def literal_miss(+e: U32,+tail: String,+o: U32,+n: Nat,h: {U32.is_eq(e,117) == False{} : Bool}) ->
    {P.lit("\\u",P.Cur{SCon{Chr{92},SCon{Chr{e},tail}},o,n}) == P.Err{o,P.quote("\\u")} : P.Res<String>}:
  %Equal.sym(Bool,U32.is_eq(e,117),False{},h) :
    {P.lit.if(String.starts_with.go.if("",tail,_),"\\u",SCon{Chr{92},SCon{Chr{e},tail}},o,n) == P.Err{o,P.quote("\\u")} : P.Res<String>}
  {==}

def pair_miss(+c: P.Cur,+o: U32,+m: String,h: {J.u.hi(c) == P.Err{o,m} : P.Res<U32>}) ->
    {P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),c) == P.Err{o,m} : P.Res<U32>}:
  Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.a(~U32,~U32,~J.u.lo,r)),
    J.u.hi(c),P.Err{o,m},h)

def alt_miss(~p: P.Cur -> P.Res<U32>,~q: P.Cur -> P.Res<U32>,+c: P.Cur,+o: U32,
    first: {p(c) == P.Err{o,P.quote("\\u")} : P.Res<U32>},second: {q(c) == P.Err{o,P.quote("\\u")} : P.Res<U32>}) ->
    {P.alt(~U32,~p,~q,c) == P.Err{o,P.quote("\\u")} : P.Res<U32>}:
  +m = P.quote("\\u")
  %Equal.sym(P.Res<U32>,p(c),P.Err{o,m},first) : {P.alt.r(~U32,~q,c,_) == P.Err{o,m} : P.Res<U32>}
  %Equal.sym(P.Res<U32>,q(c),P.Err{o,m},second) : {P.alt.e(U32,o,m,_) == P.Err{o,m} : P.Res<U32>}
  Run.merge_errors(o,m,m)

def unicode_miss(+c: P.Cur,+o: U32,literal: {P.lit("\\u",c) == P.Err{o,P.quote("\\u")} : P.Res<String>}) ->
    {J.uchar(c) == P.Err{o,P.quote("\\u")} : P.Res<U32>}:
  +message = P.quote("\\u")
  +no_u : {J.esc.u(c) == P.Err{o,message} : P.Res<U32>} =
    Equal.cong(P.Res<String>,P.Res<U32>,r => P.skip.a(~String,~U32,~J.hex4,r),P.lit("\\u",c),P.Err{o,message},literal)
  +no_lo : {J.u.lo(c) == P.Err{o,message} : P.Res<U32>} =
    Equal.cong(P.Res<U32>,P.Res<U32>,r => P.bind.r(~U32,~U32,~(v => d => J.lo.k(v,d)),r),J.esc.u(c),P.Err{o,message},no_u)
  +no_hi : {J.u.hi(c) == P.Err{o,message} : P.Res<U32>} =
    Equal.cong(P.Res<U32>,P.Res<U32>,r => P.bind.r(~U32,~U32,~(v => d => J.hi.k(v,d)),r),J.esc.u(c),P.Err{o,message},no_u)
  +replace_lo = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.lo(c),P.Err{o,message},no_lo)
  +replace_hi = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.hi(c),P.Err{o,message},no_hi)
  +low = alt_miss(~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,c,o,replace_lo,no_u)
  +either = alt_miss(~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
    ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),c,o,replace_hi,low)
  alt_miss(~(d => P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),d)),
    ~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),
    c,o,pair_miss(c,o,message,no_hi),either)

def simple(+e: U32,+tail: String,+o: U32,+n: Nat,
    ordinary: {U32.is_eq(e,117) == False{} : Bool},known: {J.is_simple(e) == True{} : Bool}) ->
    {J.str.char(P.Cur{SCon{Chr{92},SCon{Chr{e},tail}},o,n}) ==
      P.Ok{J.esc.simple(e),P.Cur{tail,U32.add(U32.add(o,1),1),P.dec(P.dec(n))}} : P.Res<U32>}:
  +c : P.Cur = P.Cur{SCon{Chr{92},SCon{Chr{e},tail}},o,n}
  +end : P.Cur = P.Cur{tail,U32.add(U32.add(o,1),1),P.dec(P.dec(n))}
  +fail = unicode_miss(c,o,literal_miss(e,tail,o,n,ordinary))
  %Equal.sym(P.Res<U32>,J.uchar(c),P.Err{o,P.quote("\\u")},fail) :
    {P.alt.e(U32,o,"char",P.alt.r(~U32,~J.esc.one,c,_)) == P.Ok{J.esc.simple(e),end} : P.Res<U32>}
  +ok : {J.esc.one(c) == P.Ok{J.esc.simple(e),end} : P.Res<U32>} = tail_escape(e,tail,U32.add(o,1),P.dec(n),known)
  %Equal.sym(P.Res<U32>,J.esc.one(c),P.Ok{J.esc.simple(e),end},ok) :
    {P.alt.e(U32,o,"char",P.alt.e(U32,o,P.quote("\\u"),_)) == P.Ok{J.esc.simple(e),end} : P.Res<U32>}
  {==}

def low_prefix_miss(+s: String,+o: U32,+n: Nat,miss: {String.starts_with(s,"\\u") == False{} : Bool}) ->
    {J.u.lo(P.Cur{s,o,n}) == P.Err{o,P.quote("\\u")} : P.Res<U32>}:
  +c : P.Cur = P.Cur{s,o,n}
  +why = P.quote("\\u")
  +absent : {P.lit("\\u",c) == P.Err{o,why} : P.Res<String>} = (
    %Equal.sym(Bool,String.starts_with(s,"\\u"),False{},miss) :
      {P.lit.if(_,"\\u",s,o,n) == P.Err{o,why} : P.Res<String>}
    {==})
  +unit = Equal.cong(P.Res<String>,P.Res<U32>,r => P.skip.a(~String,~U32,~J.hex4,r),P.lit("\\u",c),P.Err{o,why},absent)
  Equal.cong(P.Res<U32>,P.Res<U32>,r => P.bind.r(~U32,~U32,~(v => d => J.lo.k(v,d)),r),J.esc.u(c),P.Err{o,why},unit)
