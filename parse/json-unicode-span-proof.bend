import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-hex-proof.bend as Hex
import ./json-unicode-unit-proof.bend as U
import ./json-token-proof.bend as Token
import ./json-simple-escape-proof.bend as Short
import ./json-unicode-cursor-proof.bend as Position
import ./json-container-proof.bend as Cur
import ./json-string-spans-proof.bend as Spans
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cursor_suffix(p: String,+s: String,+o: U32,+n: Nat) ->
    {Cur.at(p,s,o,n) == P.Cur{s,P.off(Cur.at(p,SNil{},o,n)),P.fuel(Cur.at(p,SNil{},o,n))} : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{x,t}: cursor_suffix(t,s,U32.add(o,1),P.dec(n))

def sub_zero(p: Nat) -> {Nat.sub(p,0n) == p : Nat}:
  match p:
    case 0n: {==}
    case 1n+k: {==}

def two_fuel(n: Nat) -> {Nat.sub(n,2n) == P.dec(P.dec(n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+0n: {==}
    case 2n+p: sub_zero(p)

def two_off(+o: U32,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),h: N.lt(Nat.add(U32.to_nat(o),2n),limit),
    exact: {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat}) ->
    {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32}:
  +x = U32.to_nat(o)
  +j = U32.add(o,2)
  +k = U32.add(U32.add(o,1),1)
  +left : N.lt(Nat.add(2n,x),limit) = (%N.add_comm(x,2n) : N.lt(_,limit); h)
  +right = Hex.advance_nat("\\u",SNil{},o,0n,limit,fit,left)
  L.u32_to_nat_inj(j,k,(
    %Equal.sym(Nat,U32.to_nat(k),Nat.add(2n,x),right) : {U32.to_nat(j) == _ : Nat}
    %N.add_comm(x,2n) : {U32.to_nat(j) == _ : Nat}
    exact))

def alignment(+q: U.Quad,+s: String,+o: U32,+n: Nat,
    offset: {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32}) ->
    {U.end_at(q,s,o,n) == P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))} : P.Cur}:
  +w = U.text(q)
  +j = U32.add(o,2)
  +k = Nat.sub(n,2n)
  %offset : {U.end_at(q,s,o,n) == P.Cur{s,P.off(Cur.at(w,SNil{},_,P.dec(P.dec(n)))),P.fuel(Cur.at(w,SNil{},_,P.dec(P.dec(n))))} : P.Cur}
  %two_fuel(n) : {U.end_at(q,s,o,n) == P.Cur{s,P.off(Cur.at(w,SNil{},j,_)),P.fuel(Cur.at(w,SNil{},j,_))} : P.Cur}
  cursor_suffix(w,s,j,k)

def aligned_hit(+q: U.Quad,+s: String,+o: U32,+n: Nat,+v: U32,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    bundle: {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat} & N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),limit),
    hit: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)) ->
      {J.str.char(P.Cur{U.spell(q,s),o,n}) == P.Ok{v,U.end_at(q,s,o,n)} : P.Res<U32>}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{v,P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  (exact,room) = bundle
  +x = U32.to_nat(o)
  +w = String.length(U.text(q))
  +start = Nat.add(x,2n)
  +span = Nat.add(x,Nat.add(2n,w))
  +first = N.lt_of_le_of_lt(start,span,limit,N.add_le_add_left(2n,Nat.add(2n,w),x,N.le_add_right(2n,w)),bound)
  +same = alignment(q,s,o,n,two_off(o,limit,fit,first,exact))
  %same : {J.str.char(P.Cur{U.spell(q,s),o,n}) == P.Ok{v,_} : P.Res<U32>}
  hit(N.lt_of_lt_of_le(Nat.add(U32.to_nat(U32.add(o,2)),w),limit,L.pow2(32n),room,fit))

def ordinary(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == False{} : Bool},low: {J.is_lo(U.value(q)) == False{} : Bool}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{U.value(q),P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  aligned_hit(q,s,o,n,U.value(q),limit,fit,bound,Position.post_prefix(o,String.length(U.text(q)),limit,fit,bound),
    room => U.ordinary(q,s,o,n,digits,room,high,low))

def low_lone(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == False{} : Bool},low: {J.is_lo(U.value(q)) == True{} : Bool}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{65533,P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  aligned_hit(q,s,o,n,65533,limit,fit,bound,Position.post_prefix(o,String.length(U.text(q)),limit,fit,bound),
    room => U.low_lone(q,s,o,n,digits,room,high,low))

def at_append(p: String,+q: String,+s: String,+o: U32,+n: Nat) ->
    {Cur.at(p ++ q,s,o,n) == Cur.at(q,s,P.off(Cur.at(p,SNil{},o,n)),P.fuel(Cur.at(p,SNil{},o,n))) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{x,t}: at_append(t,q,s,U32.add(o,1),P.dec(n))

def escape_text(+q: U.Quad) -> String:
  SCon{Chr{92},SCon{Chr{117},U.text(q)}}

def pair_tail(+q: U.Quad,+r: U.Quad) -> String:
  SCon{Chr{117},U.text(q)} ++ escape_text(r)

def pair_spelling(+q: U.Quad,+r: U.Quad,+s: String) ->
    {U.spell(q,U.spell(r,s)) == SCon{Chr{92},pair_tail(q,r) ++ s} : String}:
  +w = U.text(q)
  +v = escape_text(r)
  %Equal.sym(String,(w ++ v) ++ s,w ++ (v ++ s),Token.append_assoc(w,v,s)) :
    {SCon{Chr{92},SCon{Chr{117},w ++ U.spell(r,s)}} == SCon{Chr{92},SCon{Chr{117},_}} : String}
  {==}

def pair_end(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,
    first: {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32},
    second: {U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2) ==
      U32.add(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),1),1) : U32}) ->
    {U.end_at(r,s,P.off(U.end_at(q,U.spell(r,s),o,n)),P.fuel(U.end_at(q,U.spell(r,s),o,n))) ==
      P.Cur{s,P.off(Spans.skip(92,pair_tail(q,r),o,n)),P.fuel(Spans.skip(92,pair_tail(q,r),o,n))} : P.Cur}:
  +w : String = SCon{Chr{117},U.text(q)}
  +v = escape_text(r)
  +u = Spans.skip(92,w,o,n)
  +j = P.off(u)
  +k = P.fuel(u)
  +p = U.end_at(q,U.spell(r,s),o,n)
  %Equal.sym(P.Cur,p,P.Cur{U.spell(r,s),j,k},alignment(q,U.spell(r,s),o,n,first)) :
    {U.end_at(r,s,P.off(_),P.fuel(_)) ==
      P.Cur{s,P.off(Spans.skip(92,pair_tail(q,r),o,n)),P.fuel(Spans.skip(92,pair_tail(q,r),o,n))} : P.Cur}
  %Equal.sym(P.Cur,Spans.skip(92,pair_tail(q,r),o,n),Cur.at(v,SNil{},j,k),at_append(w,v,SNil{},U32.add(o,1),P.dec(n))) :
    {U.end_at(r,s,j,k) == P.Cur{s,P.off(_),P.fuel(_)} : P.Cur}
  alignment(r,s,j,k,second)

def prefix_room_at(+q: U.Quad,+o: U32,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    post: {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat} & N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),limit)) ->
    {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)):
  (exact,room) = post
  +x = U32.to_nat(o)
  +w = String.length(U.text(q))
  +a = Nat.add(x,2n)
  +first = N.lt_of_le_of_lt(a,Nat.add(x,Nat.add(2n,w)),limit,N.add_le_add_left(2n,Nat.add(2n,w),x,N.le_add_right(2n,w)),bound)
  (two_off(o,limit,fit,first,exact),N.lt_of_lt_of_le(Nat.add(U32.to_nat(U32.add(o,2)),w),limit,L.pow2(32n),room,fit))

def prefix_room(+q: U.Quad,+o: U32,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit)) ->
    {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)):
  prefix_room_at(q,o,limit,fit,bound,Position.post_prefix(o,String.length(U.text(q)),limit,fit,bound))

def move_room(+j: U32,+k: U32,+w: Nat,eq: {j == k : U32},
    room: N.lt(Nat.add(U32.to_nat(U32.add(k,2)),w),L.pow2(32n))) ->
    N.lt(Nat.add(U32.to_nat(U32.add(j,2)),w),L.pow2(32n)):
  %Equal.sym(U32,j,k,eq) : N.lt(Nat.add(U32.to_nat(U32.add(_,2)),w),L.pow2(32n))
  room

def pair_with(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,qa: U.digits(q),qb: U.digits(r),
    high: {J.is_hi(U.value(q)) == True{} : Bool},low: {J.is_lo(U.value(r)) == True{} : Bool},
    first: {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)),
    second: {U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2) ==
      U32.add(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2)),String.length(U.text(r))),L.pow2(32n))) ->
    {J.str.char(P.Cur{SCon{Chr{92},pair_tail(q,r) ++ s},o,n}) ==
      P.Ok{J.join((U.value(q),U.value(r))),P.Cur{s,P.off(Spans.skip(92,pair_tail(q,r),o,n)),P.fuel(Spans.skip(92,pair_tail(q,r),o,n))}} : P.Res<U32>}:
  (+first_off,ra) = first
  (second_off,rb) = second
  +w = U.spell(r,s)
  +mid = U.end_at(q,w,o,n)
  +short = Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)
  +v = J.join((U.value(q),U.value(r)))
  +next : P.Cur = P.Cur{w,P.off(short),P.fuel(short)}
  +safe = move_room(P.off(mid),P.off(short),String.length(U.text(r)),
    Equal.cong(P.Cur,U32,c => P.off(c),mid,next,alignment(q,w,o,n,first_off)),rb)
  %pair_spelling(q,r,s) : {J.str.char(P.Cur{_,o,n}) ==
    P.Ok{v,P.Cur{s,P.off(Spans.skip(92,pair_tail(q,r),o,n)),P.fuel(Spans.skip(92,pair_tail(q,r),o,n))}} : P.Res<U32>}
  %pair_end(q,r,s,o,n,first_off,second_off) : {J.str.char(P.Cur{U.spell(q,w),o,n}) == P.Ok{v,_} : P.Res<U32>}
  U.pair(q,r,s,o,n,qa,qb,ra,safe,high,low)

def high_before_non_unicode(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == True{} : Bool},miss: {String.starts_with(s,"\\u") == False{} : Bool}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{65533,P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  +p = U.end_at(q,s,o,n)
  +w = U.text(q)
  +j = U32.add(o,2)
  +k = Nat.sub(n,2n)
  +f = P.fuel(Cur.at(w,SNil{},j,k))
  +a = P.off(Cur.at(w,SNil{},j,k))
  +why = P.quote("\\u")
  +reject : {J.u.lo(p) == P.Err{a,why} : P.Res<U32>} = (
    %Equal.sym(P.Cur,p,P.Cur{s,a,f},cursor_suffix(w,s,j,k)) : {J.u.lo(_) == P.Err{a,why} : P.Res<U32>}
    Short.low_prefix_miss(s,a,f,miss))
  aligned_hit(q,s,o,n,65533,limit,fit,bound,Position.post_prefix(o,String.length(w),limit,fit,bound),
    room => U.high_lone(q,s,o,n,a,why,digits,room,high,reject))

def high_before_non_low(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == True{} : Bool},
    next_digits: U.digits(r),not_low: {J.is_lo(U.value(r)) == False{} : Bool},
    first: {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32},
    next_room: N.lt(Nat.add(U32.to_nat(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2)),String.length(U.text(r))),L.pow2(32n))) ->
    {J.str.char(P.Cur{U.spell(q,U.spell(r,s)),o,n}) ==
      P.Ok{65533,P.Cur{U.spell(r,s),P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  +w = U.spell(r,s)
  +mid = U.end_at(q,w,o,n)
  +p = Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)
  +j = P.off(p)
  +k = P.fuel(p)
  +end = U.end_at(r,s,j,k)
  +expected : P.Cur = P.Cur{w,j,k}
  +exact = alignment(q,w,o,n,first)
  +reject : {J.u.lo(mid) == P.Err{P.off(end),"surrogate"} : P.Res<U32>} = (
    %Equal.sym(P.Cur,mid,expected,exact) : {J.u.lo(_) == P.Err{P.off(end),"surrogate"} : P.Res<U32>}
    U.not_lo(expected,end,U.value(r),not_low,U.unit(r,s,j,k,next_digits,next_room)))
  aligned_hit(q,w,o,n,65533,limit,fit,bound,Position.post_prefix(o,String.length(U.text(q)),limit,fit,bound),
    room => U.high_lone(q,w,o,n,P.off(end),"surrogate",digits,room,high,reject))
