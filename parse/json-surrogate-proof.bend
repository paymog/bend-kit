import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-simple-escape-proof.bend as Escape

def guard(~next: U32 -> P.Cur -> P.Res<U32>,+c: P.Cur,+end: P.Cur,+v: U32,
    h: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {P.bind(~U32,~U32,~J.esc.u,~next,c) == next(v,end) : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,J.esc.u(c),P.Ok{v,end},h) : {P.bind.r(~U32,~U32,~next,_) == next(v,end) : P.Res<U32>}
  {==}

def hi(+c: P.Cur,+end: P.Cur,+v: U32,h: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.u.hi(c) == J.when.if(J.is_hi(v),v,end) : P.Res<U32>}:
  guard(~(v => d => J.hi.k(v,d)),c,end,v,h)

def lo(+c: P.Cur,+end: P.Cur,+v: U32,h: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.u.lo(c) == J.when.if(J.is_lo(v),v,end) : P.Res<U32>}:
  guard(~(v => d => J.lo.k(v,d)),c,end,v,h)

def paired(c: P.Cur) -> P.Res<U32>:
  P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),c)

def pair_high_ok(+c: P.Cur,+mid: P.Cur,+a: U32,h: {J.u.hi(c) == P.Ok{a,mid} : P.Res<U32>}) ->
    {paired(c) == P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.b(U32,U32,a,J.u.lo(mid))) : P.Res<U32>}:
  Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.a(~U32,~U32,~J.u.lo,r)),
    J.u.hi(c),P.Ok{a,mid},h)

def pair(+c: P.Cur,+mid: P.Cur,+end: P.Cur,+a: U32,+b: U32,
    first: {J.u.hi(c) == P.Ok{a,mid} : P.Res<U32>},second: {J.u.lo(mid) == P.Ok{b,end} : P.Res<U32>}) ->
    {J.uchar(c) == P.Ok{J.join((a,b)),end} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,paired(c),P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.b(U32,U32,a,J.u.lo(mid))),pair_high_ok(c,mid,a,first)) :
    {P.alt.r(~U32,~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),c,_) == P.Ok{J.join((a,b)),end} : P.Res<U32>}
  %Equal.sym(P.Res<U32>,J.u.lo(mid),P.Ok{b,end},second) :
    {P.alt.r(~U32,~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),c,
      P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.b(U32,U32,a,_))) == P.Ok{J.join((a,b)),end} : P.Res<U32>}
  {==}

def char_hit(+tail: String,+o: U32,+n: Nat,+v: U32,+end: P.Cur,
    h: {J.uchar(P.Cur{SCon{Chr{92},tail},o,n}) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.str.char(P.Cur{SCon{Chr{92},tail},o,n}) == P.Ok{v,end} : P.Res<U32>}:
  +c : P.Cur = P.Cur{SCon{Chr{92},tail},o,n}
  %Equal.sym(P.Res<U32>,J.uchar(c),P.Ok{v,end},h) : {P.alt.e(U32,o,"char",P.alt.r(~U32,~J.esc.one,c,_)) == P.Ok{v,end} : P.Res<U32>}
  {==}

def retry(~p: P.Cur -> P.Res<U32>,~q: P.Cur -> P.Res<U32>,+c: P.Cur,+end: P.Cur,+v: U32,+at: U32,+why: String,
    miss: {p(c) == P.Err{at,why} : P.Res<U32>},hit: {q(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {P.alt(~U32,~p,~q,c) == P.Ok{v,end} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,p(c),P.Err{at,why},miss) : {P.alt.r(~U32,~q,c,_) == P.Ok{v,end} : P.Res<U32>}
  %Equal.sym(P.Res<U32>,q(c),P.Ok{v,end},hit) : {P.alt.e(U32,at,why,_) == P.Ok{v,end} : P.Res<U32>}
  {==}

def first(~p: P.Cur -> P.Res<U32>,~q: P.Cur -> P.Res<U32>,+c: P.Cur,+end: P.Cur,+v: U32,
    hit: {p(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {P.alt(~U32,~p,~q,c) == P.Ok{v,end} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,p(c),P.Ok{v,end},hit) : {P.alt.r(~U32,~q,c,_) == P.Ok{v,end} : P.Res<U32>}
  {==}

def high_lone(+c: P.Cur,+mid: P.Cur,+v: U32,+at: U32,+why: String,
    +high: {J.u.hi(c) == P.Ok{v,mid} : P.Res<U32>},miss: {J.u.lo(mid) == P.Err{at,why} : P.Res<U32>}) ->
    {J.uchar(c) == P.Ok{65533,mid} : P.Res<U32>}:
  +failed : {paired(c) == P.Err{at,why} : P.Res<U32>} = (
    %Equal.sym(P.Res<U32>,paired(c),P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.b(U32,U32,v,J.u.lo(mid))),pair_high_ok(c,mid,v,high)) :
      {_ == P.Err{at,why} : P.Res<U32>}
    Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~P.Both(U32,U32),~U32,~J.join,P.seq.b(U32,U32,v,r)),J.u.lo(mid),P.Err{at,why},miss))
  +mapped = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.hi(c),P.Ok{v,mid},high)
  +fallback = first(~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
    ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),c,mid,65533,mapped)
  retry(~(d => P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),d)),
    ~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),c,mid,65533,at,why,failed,fallback)

def no_high(+c: P.Cur,+end: P.Cur,+v: U32,+at: U32,+why: String,
    +miss: {J.u.hi(c) == P.Err{at,why} : P.Res<U32>},
    hit: {P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,c) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.uchar(c) == P.Ok{v,end} : P.Res<U32>}:
  +mapped = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.hi(c),P.Err{at,why},miss)
  +fallback = retry(~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
    ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),c,end,v,at,why,mapped,hit)
  retry(~(d => P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),d)),
    ~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),
    c,end,v,at,why,Escape.pair_miss(c,at,why,miss),fallback)

def low_lone(+c: P.Cur,+end: P.Cur,+v: U32,+at: U32,+why: String,
    miss: {J.u.hi(c) == P.Err{at,why} : P.Res<U32>},hit: {J.u.lo(c) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.uchar(c) == P.Ok{65533,end} : P.Res<U32>}:
  +mapped = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.lo(c),P.Ok{v,end},hit)
  no_high(c,end,65533,at,why,miss,first(~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,c,end,65533,mapped))

def ordinary(+c: P.Cur,+end: P.Cur,+v: U32,+at: U32,+why: String,
    high: {J.u.hi(c) == P.Err{at,why} : P.Res<U32>},low: {J.u.lo(c) == P.Err{at,why} : P.Res<U32>},
    hit: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) -> {J.uchar(c) == P.Ok{v,end} : P.Res<U32>}:
  +mapped = Equal.cong(P.Res<U32>,P.Res<U32>,r => P.map.r(~U32,~U32,~(v => 65533),r),J.u.lo(c),P.Err{at,why},low)
  no_high(c,end,v,at,why,high,retry(~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,c,end,v,at,why,mapped,hit))
