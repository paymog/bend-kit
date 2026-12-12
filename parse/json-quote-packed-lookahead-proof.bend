import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-ascii-dispatch-proof.bend as Ascii
import ./json-string-grammar-proof.bend as Text
import ./json-packed-escape-grammar-proof.bend as Packed
import ./json-unicode-unit-proof.bend as U
import ./json-quoted-agreement-proof.bend as Quote
import ./json-hex-agreement-proof.bend as Hex
import ./json-keyword-match-proof.bend as Match
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Input
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bytes(+s: String) -> List<&2,U32>:
  Domain.codes(Utf8.encode(s))

def is_slash(+c: U32) -> Bool:
  U32.is_eq(c,92)

def is_u(+c: U32) -> Bool:
  U32.is_eq(c,117)

def high_slash(+c: U32,+hi: N.le(128n,U32.to_nat(c))) -> {is_slash(c) == False{} : Bool}:
  Ascii.u32_ascii_ne(c,92,hi,{==})

def high_u(+c: U32,+hi: N.le(128n,U32.to_nat(c))) -> {is_u(c) == False{} : Bool}:
  Ascii.u32_ascii_ne(c,117,hi,{==})

def prefix_tail(b: Bool,+s: String) -> {String.starts_with.go.if(SNil{},s,b) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def following_u(s: String) -> {String.starts_with(SCon{Chr{92},s},"\\u") == is_u(Ascii.first(s)) : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},tail}: prefix_tail(is_u(c),tail)

type WireHead<-s: String> is Type:
  WireHead{head: U32,tail: String,form: {s == SCon{Chr{head},tail} : String}}

def direct(+c: U32,+s: String) -> WireHead<SCon{Chr{c},s}>:
  WireHead{c,s,{==}}

def three(small: Bool,+c: U32,+t: String) -> WireHead<Utf8.point.three(small,c,t)>:
  match small:
    case True{}: direct(U32.add(224,U32.shrn(c,12n)),Utf8.emit(Utf8.digit(c,6n),Utf8.emit(Utf8.digit(c,0n),t)))
    case False{}: direct(U32.add(240,U32.shrn(c,18n)),Utf8.emit(Utf8.digit(c,12n),Utf8.emit(Utf8.digit(c,6n),Utf8.emit(Utf8.digit(c,0n),t))))

def two(small: Bool,+c: U32,+t: String) -> WireHead<Utf8.point.two(small,c,t)>:
  match small:
    case True{}: direct(U32.add(192,U32.shrn(c,6n)),Utf8.emit(Utf8.digit(c,0n),t))
    case False{}: three(U32.is_lt(c,65536),c,t)

def point(small: Bool,+c: U32,+t: String) -> WireHead<Utf8.point(small,c,t)>:
  match small:
    case True{}: direct(c,t)
    case False{}: two(U32.is_lt(c,2048),c,t)

def without_slash(+s: String,view: WireHead<Utf8.encode(s)>,miss: {is_slash(Ascii.wire_head(s)) == False{} : Bool}) -> Packed.NotLow<bytes(s)>:
  WireHead{+h,+t,+shape} = view
  +wire = Utf8.encode(s)
  +rest = Domain.codes(t)
  +head_eq = Equal.cong(String,Bool,w => is_slash(Ascii.first(w)),wire,SCon{Chr{h},t},shape)
  +left = Equal.trans(Bool,is_slash(h),is_slash(Ascii.first(wire)),False{},
    Equal.sym(Bool,is_slash(Ascii.first(wire)),is_slash(h),head_eq),miss)
  +no : {Bool.and(is_slash(h),is_u(Scan.first(rest))) == False{} : Bool} =
    (%Equal.sym(Bool,is_slash(h),False{},left) : {Bool.and(_,is_u(Scan.first(rest))) == False{} : Bool}; {==})
  Packed.NoPrefix{h,rest,Equal.cong(String,List<&2,U32>,Domain.codes,wire,SCon{Chr{h},t},shape),no}

def slash_miss(+t: String,valid: Utf8.scalars(t),no: {String.starts_with(SCon{Chr{92},t},"\\u") == False{} : Bool}) ->
    Packed.NotLow<bytes(SCon{Chr{92},t})>:
  +orig = is_u(Ascii.first(t))
  +enc = is_u(Ascii.wire_head(t))
  +proof = Equal.trans(Bool,enc,orig,False{},Ascii.transport(~is_u,~high_u,t,valid),
    Equal.trans(Bool,orig,String.starts_with(SCon{Chr{92},t},"\\u"),False{},
      Equal.sym(Bool,String.starts_with(SCon{Chr{92},t},"\\u"),orig,following_u(t)),no))
  Packed.NoPrefix{92,bytes(t),{==},proof}

def scalar_tail(+c: U32,+t: String,valid: Utf8.scalars(SCon{Chr{c},t})) -> Utf8.scalars(t):
  (head,tail) = valid
  tail

def not_prefix(slash: Bool,+c: U32,+t: String,test: {is_slash(c) == slash : Bool},valid: Utf8.scalars(SCon{Chr{c},t}),
    miss: {String.starts_with(SCon{Chr{c},t},"\\u") == False{} : Bool}) -> Packed.NotLow<bytes(SCon{Chr{c},t})>:
  match slash:
    case False{}:
      +s : String = SCon{Chr{c},t}
      without_slash(s,point(U32.is_lt(c,128),c,Utf8.encode(t)),
        Equal.trans(Bool,is_slash(Ascii.wire_head(s)),is_slash(c),False{},Ascii.transport(~is_slash,~high_slash,s,valid),test))
    case True{}:
      +eq = Word.u32_eq_true(c,92,test)
      %Equal.sym(U32,c,92,eq) : Packed.NotLow<bytes(SCon{Chr{_},t})>
      slash_miss(t,scalar_tail(c,t,valid),(%eq : {String.starts_with(SCon{Chr{_},t},"\\u") == False{} : Bool}; miss))

def over_ascii(+c: U32,+k: U32,small: N.lt(U32.to_nat(k),128n),hi: N.le(128n,U32.to_nat(c))) -> {U32.is_le(c,k) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_le(c,k),Nat.is_le(U32.to_nat(c),U32.to_nat(k)),L.u32_is_le_nat(c,k)) : {_ == False{} : Bool}
  N.not_le_of_lt(U32.to_nat(k),U32.to_nat(c),N.lt_of_lt_of_le(U32.to_nat(k),128n,U32.to_nat(c),small,hi))

def and_no(+a: Bool,+b: Bool,no: {b == False{} : Bool}) -> {Bool.and(a,b) == False{} : Bool}:
  %Equal.sym(Bool,b,False{},no) : {Bool.and(a,_) == False{} : Bool}
  Match.and_false(a)

def nonhex(+c: U32,+hi: N.le(128n,U32.to_nat(c))) -> {J.is_hex(c) == False{} : Bool}:
  +d = J.is_digit(c)
  +lo = Bool.and(U32.is_le(97,c),U32.is_le(c,102))
  +up = Bool.and(U32.is_le(65,c),U32.is_le(c,70))
  %Equal.sym(Bool,d,False{},and_no(U32.is_le(48,c),U32.is_le(c,57),over_ascii(c,57,{==},hi))) :
    {Bool.or(_,Bool.or(lo,up)) == False{} : Bool}
  %Equal.sym(Bool,lo,False{},and_no(U32.is_le(97,c),U32.is_le(c,102),over_ascii(c,102,{==},hi))) :
    {Bool.or(False{},Bool.or(_,up)) == False{} : Bool}
  and_no(U32.is_le(65,c),U32.is_le(c,70),over_ascii(c,70,{==},hi))

def hex_case(ascii: Bool,+c: U32,test: {U32.is_lt(c,128) == ascii : Bool},ok: {J.is_hex(c) == True{} : Bool}) ->
    {U32.is_lt(c,128) == True{} : Bool}:
  match ascii:
    case True{}: test
    case False{}: Empty.absurd({U32.is_lt(c,128) == True{} : Bool},Hex.false_true(
      Equal.trans(Bool,False{},J.is_hex(c),True{},Equal.sym(Bool,J.is_hex(c),False{},nonhex(c,Ascii.ge_ascii(c,test))),ok)))

def hex_ascii(+c: U32,ok: {J.is_hex(c) == True{} : Bool}) -> {U32.is_lt(c,128) == True{} : Bool}:
  hex_case(U32.is_lt(c,128),c,{==},ok)

def unit_source(q: U.Quad) -> String:
  "\\u" ++ U.text(q)

def unit_ascii(q: U.Quad,ds: U.digits(q)) -> Quote.Ascii(unit_source(q)):
  U.Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = ds
  ({==},({==},(hex_ascii(a,ha),(hex_ascii(b,hb),(hex_ascii(c,hc),(hex_ascii(d,hd),Unit{}))))))

def encoded_append(+p: String,+s: String,ascii: Quote.Ascii(p)) ->
    {bytes(p ++ s) == List.append(&2,U32,Domain.codes(p),bytes(s)) : List<&2,U32>}:
  +out = Utf8.encode(s)
  %Equal.sym(String,Utf8.encode(p ++ s),Utf8.encode(p) ++ out,Input.encode.append(p,s)) :
    {Domain.codes(_) == List.append(&2,U32,Domain.codes(p),bytes(s)) : List<&2,U32>}
  %Equal.sym(String,Utf8.encode(p),p,Quote.ascii_encode(p,ascii)) :
    {Domain.codes(_ ++ out) == List.append(&2,U32,Domain.codes(p),bytes(s)) : List<&2,U32>}
  Quote.code_append(p,out)

def other_four(+s: String,+a: U32,+b: U32,+c: U32,+d: U32,+tail: String,form: {s == U.spell(U.Quad{a,b,c,d},tail) : String},
    +ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},+hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool},
    not_low: {J.is_lo(U.value(U.Quad{a,b,c,d})) == False{} : Bool}) -> Packed.NotLow<bytes(s)>:
  +unit : U.Quad = U.Quad{a,b,c,d}
  +p = unit_source(unit)
  +xs : List<&2,U32> = 92 <> 117 <> a <> b <> c <> d <> bytes(tail)
  Packed.OtherUnit{a,b,c,d,bytes(tail),Equal.trans(List<&2,U32>,bytes(s),bytes(p ++ tail),xs,
    Equal.cong(String,List<&2,U32>,x => bytes(x),s,p ++ tail,form),encoded_append(p,tail,unit_ascii(unit,(ha,hb,hc,hd)))),
    (ha,hb,hc,hd),not_low}

def other_unit(+s: String,q: U.Quad,+tail: String,form: {s == U.spell(q,tail) : String},digits: U.digits(q),
    not_low: {J.is_lo(U.value(q)) == False{} : Bool}) -> Packed.NotLow<bytes(s)>:
  U.Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = digits
  other_four(s,a,b,c,d,tail,form,ha,hb,hc,hd,not_low)

def translate(+c: U32,+tail: String,valid: Utf8.scalars(SCon{Chr{c},tail}),proof: Text.NotLow<SCon{Chr{c},tail}>) ->
    Packed.NotLow<bytes(SCon{Chr{c},tail})>:
  match proof:
    case Text.NonUnicode{miss}: not_prefix(is_slash(c),c,tail,{==},valid,miss)
    case Text.NonLowUnit{+q,+rest,form,digits,not_low}:
      other_unit(SCon{Chr{c},tail},q,rest,form,digits,not_low)
