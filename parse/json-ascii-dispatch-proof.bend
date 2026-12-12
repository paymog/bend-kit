import Base
import ./json-valid.bend as Domain
import ./json-keyword-match-proof.bend as Word
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as Arith
import ../json/scan-proof.bend as Scan
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def first(+s: String) -> U32:
  Scan.first(Domain.codes(s))

def wire_head(+s: String) -> U32:
  first(Utf8.encode(s))

def tag_three(b: Bool,+c: U32,+tail: String,eq: {U32.is_lt(c,65536) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    N.le(128n,U32.to_nat(first(Utf8.point.three(b,c,tail)))):
  match b:
    case True{}:
      Word.tag_bound(224,U32.shrn(c,12n),15,Arith.shift12.le(c,65535,Arith.lt.prev(c,65536,65535,{==},{==},eq)),{==},{==})
    case False{}:
      Word.tag_bound(240,U32.shrn(c,18n),4,Arith.shift18.le(c,1114111,bound),{==},{==})

def tag_two(b: Bool,+c: U32,+tail: String,eq: {U32.is_lt(c,2048) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    N.le(128n,U32.to_nat(first(Utf8.point.two(b,c,tail)))):
  match b:
    case True{}:
      Word.tag_bound(192,U32.shrn(c,6n),31,Arith.shift6.le(c,2047,Arith.lt.prev(c,2048,2047,{==},{==},eq)),{==},{==})
    case False{}: tag_three(U32.is_lt(c,65536),c,tail,{==},bound)

def ge_ascii(+h: U32,e: {U32.is_lt(h,128) == False{} : Bool}) -> N.le(128n,U32.to_nat(h)):
  N.le_of_not_lt(U32.to_nat(h),128n,(%L.u32_is_lt_nat(h,128) : {_ == False{} : Bool}; e))

def u32_ascii_ne(+h: U32,+k: U32,hi: N.le(128n,U32.to_nat(h)),low: N.lt(U32.to_nat(k),128n)) ->
    {U32.is_eq(h,k) == False{} : Bool}:
  Word.unequal_at(U32.is_eq(h,k),h,k,{==},N.lt_of_lt_of_le(U32.to_nat(k),128n,U32.to_nat(h),low,hi))

def at_point(~test: @+c: U32 -> Bool,~high: @+h:U32 -> @+ge: N.le(128n,U32.to_nat(h)) -> {test(h) == False{} : Bool},
    b: Bool,+c: U32,+tail: String,eq: {U32.is_lt(c,128) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {test(first(Utf8.point(b,c,tail))) == test(c) : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      +p = first(Utf8.point.two(U32.is_lt(c,2048),c,tail))
      Equal.trans(Bool,test(p),False{},test(c),high(p,tag_two(U32.is_lt(c,2048),c,tail,{==},bound)),
        Equal.sym(Bool,test(c),False{},high(c,ge_ascii(c,eq))))

def transport(~test: @+c: U32 -> Bool,~high: @+h:U32 -> @+ge: N.le(128n,U32.to_nat(h)) -> {test(h) == False{} : Bool},
    s: String,valid: Utf8.scalars(s)) ->
    {test(wire_head(s)) == test(first(s)) : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},tail}:
      ((bound,not_surrogate),rest) = valid
      at_point(~test,~high,U32.is_lt(c,128),c,Utf8.encode(tail),{==},bound)

def is_dot(+h: U32) -> Bool:
  U32.is_eq(h,46)

def no_high_dot(+h: U32,+hi: N.le(128n,U32.to_nat(h))) -> {is_dot(h) == False{} : Bool}:
  u32_ascii_ne(h,46,hi,{==})

def dot(+s: String,valid: Utf8.scalars(s)) ->
    {U32.is_eq(wire_head(s),46) == U32.is_eq(first(s),46) : Bool}:
  transport(~is_dot,~no_high_dot,s,valid)
