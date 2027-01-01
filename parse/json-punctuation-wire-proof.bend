import Base
import ./json-valid.bend as Domain
import ./json-container-punctuation-proof.bend as Punct
import ./json-keyword-match-proof.bend as Match
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def eof(+w: U32,small: {U32.is_lt(w,128) == True{} : Bool}) -> {U32.is_eq(256,w) == False{} : Bool}:
  +a : N.lt(U32.to_nat(w),128n) = (%L.u32_is_lt_nat(w,128) : {_ == True{} : Bool}; small)
  Word.u32_eq_false_gt(w,256,N.lt_trans(U32.to_nat(w),128n,256n,a,{==}))

def first(xs: List<&2,U32>,+w: U32,small: {U32.is_lt(w,128) == True{} : Bool}) ->
    {Match.scan(SCon{Chr{w},SNil{}},xs,True{}) == U32.is_eq(Scan.first(xs),w) : Bool}:
  match xs:
    case Nil{}: Equal.sym(Bool,U32.is_eq(256,w),False{},eof(w,small))
    case Con{c,t}: {==}

def absent_at(+s: String,+w: U32,+small: {U32.is_lt(w,128) == True{} : Bool},valid: Utf8.scalars(s),
    mismatch: {U32.is_eq(Scan.first(Domain.codes(s)),w) == False{} : Bool}) -> {U32.is_eq(Scan.first(Wire.bytes(s)),w) == False{} : Bool}:
  +p : String = SCon{Chr{w},SNil{}}
  +wire = Wire.bytes(s)
  +raw = Domain.codes(s)
  Equal.trans(Bool,U32.is_eq(Scan.first(wire),w),Match.scan(p,wire,True{}),False{},
    Equal.sym(Bool,Match.scan(p,wire,True{}),U32.is_eq(Scan.first(wire),w),first(wire,w,small)),
    Equal.trans(Bool,Match.scan(p,wire,True{}),Match.scan(p,raw,True{}),False{},
      Match.wire_scan(p,s,Match.ascii_head(s),True{},{==},(small,Unit{}),valid),
      Equal.trans(Bool,Match.scan(p,raw,True{}),U32.is_eq(Scan.first(raw),w),False{},first(raw,w,small),mismatch)))

def absent(+s: String,+w: U32,+small: {U32.is_lt(w,128) == True{} : Bool},valid: Utf8.scalars(s),fault: Punct.Missing<w,s>) ->
    {U32.is_eq(Scan.first(Wire.bytes(s)),w) == False{} : Bool}:
  match fault:
    case Punct.End{eq}:
      %Equal.sym(String,s,SNil{},eq) : {U32.is_eq(Scan.first(Wire.bytes(_)),w) == False{} : Bool}
      eof(w,small)
    case Punct.Wrong{+c,+t,+eq,wrong}:
      absent_at(s,w,small,valid,(%Equal.sym(String,s,SCon{Chr{c},t},eq) : {U32.is_eq(Scan.first(Domain.codes(_)),w) == False{} : Bool}; wrong))
