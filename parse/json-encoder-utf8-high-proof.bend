import Base
import ./json-valid.bend as Domain
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../json/hub/string-proof.bend as Quote
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def High(xs: List<&2,U32>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h,+t}: +Sigma<{U32.is_le(128,h) == True{} : Bool},_ => High(t)>

def raw(+b: U32,+tail: List<&2,U32>,+high: {U32.is_le(128,b) == True{} : Bool}) -> {Quote.emit(b,tail) == b <> tail : List<&2,U32>}:
  %Equal.sym(Bool,U32.is_eq(b,34),False{},A.ne.gt(b,34,A.le.over(34,128,b,{==},high))) :
    {Quote.emit.of(Json.escape.role.of(_,U32.is_eq(b,92),U32.is_lt(b,32)),b,tail) == b <> tail : List<&2,U32>}
  %Equal.sym(Bool,U32.is_eq(b,92),False{},A.ne.gt(b,92,A.le.over(92,128,b,{==},high))) :
    {Quote.emit.of(Json.escape.role.of(False{},_,U32.is_lt(b,32)),b,tail) == b <> tail : List<&2,U32>}
  +bound = A.le.trans(32,128,b,{==},high)
  %Equal.sym(Bool,U32.is_lt(b,32),False{},A.not.lt(b,32,bound)) :
    {Quote.emit.of(Json.escape.role.of(False{},False{},_),b,tail) == b <> tail : List<&2,U32>}
  {==}

def preserve(xs: List<&2,U32>,+rest: List<&2,U32>,+tail: List<&2,U32>,high: High(xs)) ->
    {Quote.quoted.body(List.append(&2,U32,xs,rest),tail) == List.append(&2,U32,xs,Quote.quoted.body(rest,tail)) : List<&2,U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+b,+more}:
      (h,t) = high
      +r = Quote.quoted.body(List.append(&2,U32,more,rest),tail)
      +out = List.append(&2,U32,more,Quote.quoted.body(rest,tail))
      Equal.trans(List<&2,U32>,Quote.emit(b,r),b <> r,b <> out,raw(b,r,h),
        Equal.cong(List<&2,U32>,List<&2,U32>,x => b <> x,r,out,preserve(more,rest,tail,t)))

def digit(+c: U32,+s: Nat) -> {U32.is_le(128,Utf8.digit(c,s)) == True{} : Bool}:
  +q = U32.shrn(c,s)
  +b = Utf8.digit(c,s)
  A.u32.le(128,b,(%Equal.sym(Nat,U32.to_nat(b),128n+U32.to_nat(A.payload(q)),A.digit.nat(q)) : N.le(128n,_); N.le_add_right(128n,U32.to_nat(A.payload(q)))))

def lead(+tag: U32,+n: U32,+upper: U32,high: {U32.is_le(128,tag) == True{} : Bool},bound: {U32.is_le(n,upper) == True{} : Bool},
    fit: N.le(Nat.add(U32.to_nat(tag),U32.to_nat(upper)),L.pow2(8n))) -> {U32.is_le(128,U32.add(tag,n)) == True{} : Bool}:
  +x = U32.add(tag,n)
  A.u32.le(128,x,(%Equal.sym(Nat,U32.to_nat(x),Nat.add(U32.to_nat(tag),U32.to_nat(n)),A.tag.nat(tag,n,upper,bound,fit)) : N.le(128n,_);
    N.le_trans(128n,U32.to_nat(tag),Nat.add(U32.to_nat(tag),U32.to_nat(n)),A.le.nat(128,tag,high),N.le_add_right(U32.to_nat(tag),U32.to_nat(n)))))

def three(small: Bool,+c: U32,eq: {U32.is_lt(c,65536) == small : Bool},cap: {U32.is_le(c,1114111) == True{} : Bool}) ->
    High(Domain.codes(Utf8.point.three(small,c,SNil{}))):
  match small:
    case True{}:
      (lead(224,U32.shrn(c,12n),16,{==},A.shift12.le(c,65536,A.lt.le(c,65536,eq)),{==}),
        (digit(c,6n),(digit(c,0n),Unit{})))
    case False{}:
      (lead(240,U32.shrn(c,18n),4,{==},A.shift18.le(c,1114111,cap),{==}),
        (digit(c,12n),(digit(c,6n),(digit(c,0n),Unit{}))))

def two(small: Bool,+c: U32,eq: {U32.is_lt(c,2048) == small : Bool},cap: {U32.is_le(c,1114111) == True{} : Bool}) ->
    High(Domain.codes(Utf8.point.two(small,c,SNil{}))):
  match small:
    case True{}:
      (lead(192,U32.shrn(c,6n),32,{==},A.shift6.le(c,2048,A.lt.le(c,2048,eq)),{==}),(digit(c,0n),Unit{}))
    case False{}: three(U32.is_lt(c,65536),c,{==},cap)

def codepoint(+c: U32,wide: {U32.is_lt(c,128) == False{} : Bool},valid: Utf8.scalar(c)) -> High(Wire.bytes(SCon{Chr{c},SNil{}})):
  (cap,_) = valid
  %Equal.sym(Bool,U32.is_lt(c,128),False{},wide) : High(Domain.codes(Utf8.point(_,c,SNil{})))
  two(U32.is_lt(c,2048),c,{==},cap)
