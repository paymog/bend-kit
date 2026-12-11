import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-hex-proof.bend as Hex
import ./json-unicode-unit-proof.bend as U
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

def ordinary_at(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    bundle: {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat} & N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == False{} : Bool},low: {J.is_lo(U.value(q)) == False{} : Bool}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{U.value(q),P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  (exact,room) = bundle
  +x = U32.to_nat(o)
  +w = String.length(U.text(q))
  +start = Nat.add(x,2n)
  +span = Nat.add(x,Nat.add(2n,w))
  +first = N.lt_of_le_of_lt(start,span,limit,N.add_le_add_left(2n,Nat.add(2n,w),x,N.le_add_right(2n,w)),bound)
  +same = alignment(q,s,o,n,two_off(o,limit,fit,first,exact))
  %same : {J.str.char(P.Cur{U.spell(q,s),o,n}) == P.Ok{U.value(q),_} : P.Res<U32>}
  U.ordinary(q,s,o,n,digits,N.lt_of_lt_of_le(Nat.add(U32.to_nat(U32.add(o,2)),w),limit,L.pow2(32n),room,fit),high,low)

def ordinary(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == False{} : Bool},low: {J.is_lo(U.value(q)) == False{} : Bool}) ->
    {J.str.char(P.Cur{U.spell(q,s),o,n}) ==
      P.Ok{U.value(q),P.Cur{s,P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),P.fuel(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n))}} : P.Res<U32>}:
  ordinary_at(q,s,o,n,limit,fit,bound,Position.post_prefix(o,String.length(U.text(q)),limit,fit,bound),digits,high,low)
