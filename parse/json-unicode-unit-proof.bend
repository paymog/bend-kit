import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-hex-proof.bend as Hex
import ./json-token-proof.bend as Token
import ./json-surrogate-proof.bend as Surrogate
import ./json-container-proof.bend as Cur
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Quad is Data:
  Quad{a: U32,b: U32,c: U32,d: U32}

def text(q: Quad) -> String:
  match q:
    case Quad{a,b,c,d}: Hex.four(a,b,c,d)

def digits(q: Quad) -> Type:
  match q:
    case Quad{a,b,c,d}: {J.is_hex(a) == True{} : Bool} & {J.is_hex(b) == True{} : Bool} &
      {J.is_hex(c) == True{} : Bool} & {J.is_hex(d) == True{} : Bool}

def value(q: Quad) -> U32:
  J.hex.val(text(q),0)

def spell(q: Quad,tail: String) -> String:
  "\\u" ++ (text(q) ++ tail)

def end_at(+q: Quad,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  Cur.at(text(q),tail,U32.add(o,2),Nat.sub(n,2n))

def capture(+w: String,+s: String,+o: U32,+n: Nat,+j: U32,+k: Nat,
    parsed: {J.esc.u(P.Cur{"\\u" ++ (w ++ s),o,n}) == P.Ok{J.hex.val(w,0),Token.advance(w,s,j,k)} : P.Res<U32>}) ->
    {J.esc.u(P.Cur{"\\u" ++ (w ++ s),o,n}) == P.Ok{J.hex.val(w,0),Cur.at(w,s,j,k)} : P.Res<U32>}:
  %Cur.at_exact(w,s,j,k) : {J.esc.u(P.Cur{"\\u" ++ (w ++ s),o,n}) == P.Ok{J.hex.val(w,0),_} : P.Res<U32>}
  parsed

def unit_at(q: Quad,+s: String,+o: U32,+n: Nat,valid: digits(q),
    width: {U32.to_nat(U32.sub(P.off(Token.advance(text(q),s,U32.add(o,2),Nat.sub(n,2n))),U32.add(o,2))) == String.length(text(q)) : Nat}) ->
    {J.esc.u(P.Cur{spell(q,s),o,n}) == P.Ok{value(q),end_at(q,s,o,n)} : P.Res<U32>}:
  Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = valid
  +w = Hex.four(a,b,c,d)
  +j = U32.add(o,2)
  +k = Nat.sub(n,2n)
  +mid : P.Cur = P.Cur{w ++ s,j,k}
  +raw : P.Cur = P.Cur{"\\u" ++ (w ++ s),o,n}
  capture(w,s,o,n,j,k,Hex.literal_hex(raw,mid,Token.advance(w,s,j,k),J.hex.val(w,0),
    Token.literal("\\u",w ++ s,o,n),Hex.lex(a,b,c,d,s,j,k,ha,hb,hc,hd,width)))

def unit(+q: Quad,+s: String,+o: U32,+n: Nat,valid: digits(q),
    room: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(text(q))),L.pow2(32n))) ->
    {J.esc.u(P.Cur{spell(q,s),o,n}) == P.Ok{value(q),end_at(q,s,o,n)} : P.Res<U32>}:
  unit_at(q,s,o,n,valid,Hex.distance(text(q),s,U32.add(o,2),Nat.sub(n,2n),room))

def not_hi(+c: P.Cur,+end: P.Cur,+v: U32,no: {J.is_hi(v) == False{} : Bool},
    ok: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) -> {J.u.hi(c) == P.Err{P.off(end),"surrogate"} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,J.u.hi(c),J.when.if(J.is_hi(v),v,end),Surrogate.hi(c,end,v,ok)) : {_ == P.Err{P.off(end),"surrogate"} : P.Res<U32>}
  %Equal.sym(Bool,J.is_hi(v),False{},no) : {J.when.if(_,v,end) == P.Err{P.off(end),"surrogate"} : P.Res<U32>}
  {==}

def not_lo(+c: P.Cur,+end: P.Cur,+v: U32,no: {J.is_lo(v) == False{} : Bool},
    ok: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) -> {J.u.lo(c) == P.Err{P.off(end),"surrogate"} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,J.u.lo(c),J.when.if(J.is_lo(v),v,end),Surrogate.lo(c,end,v,ok)) : {_ == P.Err{P.off(end),"surrogate"} : P.Res<U32>}
  %Equal.sym(Bool,J.is_lo(v),False{},no) : {J.when.if(_,v,end) == P.Err{P.off(end),"surrogate"} : P.Res<U32>}
  {==}

def is_hi(+c: P.Cur,+end: P.Cur,+v: U32,yes: {J.is_hi(v) == True{} : Bool},
    ok: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) -> {J.u.hi(c) == P.Ok{v,end} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,J.u.hi(c),J.when.if(J.is_hi(v),v,end),Surrogate.hi(c,end,v,ok)) : {_ == P.Ok{v,end} : P.Res<U32>}
  %Equal.sym(Bool,J.is_hi(v),True{},yes) : {J.when.if(_,v,end) == P.Ok{v,end} : P.Res<U32>}
  {==}

def is_lo(+c: P.Cur,+end: P.Cur,+v: U32,yes: {J.is_lo(v) == True{} : Bool},
    ok: {J.esc.u(c) == P.Ok{v,end} : P.Res<U32>}) -> {J.u.lo(c) == P.Ok{v,end} : P.Res<U32>}:
  %Equal.sym(P.Res<U32>,J.u.lo(c),J.when.if(J.is_lo(v),v,end),Surrogate.lo(c,end,v,ok)) : {_ == P.Ok{v,end} : P.Res<U32>}
  %Equal.sym(Bool,J.is_lo(v),True{},yes) : {J.when.if(_,v,end) == P.Ok{v,end} : P.Res<U32>}
  {==}

def ordinary(+q: Quad,+s: String,+o: U32,+n: Nat,valid: digits(q),
    room: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(text(q))),L.pow2(32n)),
    high: {J.is_hi(value(q)) == False{} : Bool},low: {J.is_lo(value(q)) == False{} : Bool}) ->
    {J.str.char(P.Cur{spell(q,s),o,n}) == P.Ok{value(q),end_at(q,s,o,n)} : P.Res<U32>}:
  +tail : String = SCon{Chr{117},text(q) ++ s}
  +c : P.Cur = P.Cur{SCon{Chr{92},tail},o,n}
  +end = end_at(q,s,o,n)
  +v = value(q)
  +parsed = unit(q,s,o,n,valid,room)
  Surrogate.char_hit(tail,o,n,v,end,Surrogate.ordinary(c,end,v,P.off(end),"surrogate",not_hi(c,end,v,high,parsed),not_lo(c,end,v,low,parsed),parsed))

def low_lone(+q: Quad,+s: String,+o: U32,+n: Nat,valid: digits(q),
    room: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(text(q))),L.pow2(32n)),
    high: {J.is_hi(value(q)) == False{} : Bool},low: {J.is_lo(value(q)) == True{} : Bool}) ->
    {J.str.char(P.Cur{spell(q,s),o,n}) == P.Ok{65533,end_at(q,s,o,n)} : P.Res<U32>}:
  +tail : String = SCon{Chr{117},text(q) ++ s}
  +c : P.Cur = P.Cur{SCon{Chr{92},tail},o,n}
  +end = end_at(q,s,o,n)
  +v = value(q)
  +parsed = unit(q,s,o,n,valid,room)
  Surrogate.char_hit(tail,o,n,65533,end,Surrogate.low_lone(c,end,v,P.off(end),"surrogate",not_hi(c,end,v,high,parsed),is_lo(c,end,v,low,parsed)))

def pair(+q: Quad,+r: Quad,+s: String,+o: U32,+n: Nat,
    qa: digits(q),qb: digits(r),
    ra: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(text(q))),L.pow2(32n)),
    rb: N.lt(Nat.add(U32.to_nat(U32.add(P.off(end_at(q,spell(r,s),o,n)),2)),String.length(text(r))),L.pow2(32n)),
    high: {J.is_hi(value(q)) == True{} : Bool},low: {J.is_lo(value(r)) == True{} : Bool}) ->
    {J.str.char(P.Cur{spell(q,spell(r,s)),o,n}) ==
      P.Ok{J.join((value(q),value(r))),end_at(r,s,P.off(end_at(q,spell(r,s),o,n)),P.fuel(end_at(q,spell(r,s),o,n)))} : P.Res<U32>}:
  +rest = spell(r,s)
  +tail : String = SCon{Chr{117},text(q) ++ rest}
  +c : P.Cur = P.Cur{SCon{Chr{92},tail},o,n}
  +mid = end_at(q,rest,o,n)
  +j = P.off(mid)
  +k = P.fuel(mid)
  +end = end_at(r,s,j,k)
  +u = value(q)
  +v = value(r)
  +first = is_hi(c,mid,u,high,unit(q,rest,o,n,qa,ra))
  +second = is_lo(mid,end,v,low,unit(r,s,j,k,qb,rb))
  Surrogate.char_hit(tail,o,n,J.join((u,v)),end,Surrogate.pair(c,mid,end,u,v,first,second))

def high_lone(+q: Quad,+s: String,+o: U32,+n: Nat,+at: U32,+why: String,
    valid: digits(q),room: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(text(q))),L.pow2(32n)),
    high: {J.is_hi(value(q)) == True{} : Bool},
    next: {J.u.lo(end_at(q,s,o,n)) == P.Err{at,why} : P.Res<U32>}) ->
    {J.str.char(P.Cur{spell(q,s),o,n}) == P.Ok{65533,end_at(q,s,o,n)} : P.Res<U32>}:
  +tail : String = SCon{Chr{117},text(q) ++ s}
  +c : P.Cur = P.Cur{SCon{Chr{92},tail},o,n}
  +end = end_at(q,s,o,n)
  +v = value(q)
  +ok = is_hi(c,end,v,high,unit(q,s,o,n,valid,room))
  Surrogate.char_hit(tail,o,n,65533,end,Surrogate.high_lone(c,end,v,at,why,ok,next))
