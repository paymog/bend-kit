import Base
import ./json.bend as J
import ./json-unicode-unit-proof.bend as U
import ./json-string-grammar-proof.bend as Grammar
import ./json-prefix-proof.bend as Prefix
import ./json-hex-agreement-proof.bend as Hex
import bend-mathlib@0.8.0.0/nat.bend as N

def hexes(+a: U32,+b: U32,+c: U32,+d: U32) -> Bool:
  Bool.and(J.is_hex(a),Bool.and(J.is_hex(b),Bool.and(J.is_hex(c),J.is_hex(d))))

def and_left(a: Bool,b: Bool,h: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: h
    case True{}: {==}

def and_right(a: Bool,+b: Bool,h: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Empty.absurd({b == True{} : Bool},Hex.false_true(h))
    case True{}: h

def hex_digits(+a: U32,+b: U32,+c: U32,+d: U32,+h: {hexes(a,b,c,d) == True{} : Bool}) -> U.digits(U.Quad{a,b,c,d}):
  +z = Bool.and(J.is_hex(c),J.is_hex(d))
  +y = Bool.and(J.is_hex(b),z)
  +hy = and_right(J.is_hex(a),y,h)
  +hz = and_right(J.is_hex(b),z,hy)
  (and_left(J.is_hex(a),y,h),and_left(J.is_hex(b),z,hy),and_left(J.is_hex(c),J.is_hex(d),hz),and_right(J.is_hex(c),J.is_hex(d),hz))

type HexPrefix<-s: String> is Type:
  Short{size: N.lt(String.length(s),4n)}
  Bad{a: U32,b: U32,c: U32,d: U32,tail: String,form: {s == U.text(U.Quad{a,b,c,d}) ++ tail : String},
    bad: {hexes(a,b,c,d) == False{} : Bool}}
  Unit4{q: U.Quad,tail: String,form: {s == U.text(q) ++ tail : String},digits: U.digits(q)}

def hex_case(ok: Bool,+a: U32,+b: U32,+c: U32,+d: U32,+tail: String,test: {hexes(a,b,c,d) == ok : Bool}) ->
    HexPrefix<U.text(U.Quad{a,b,c,d}) ++ tail>:
  match ok:
    case False{}: Bad{a,b,c,d,tail,{==},test}
    case True{}: Unit4{U.Quad{a,b,c,d},tail,{==},hex_digits(a,b,c,d,test)}

def quad(s: String) -> HexPrefix<s>:
  match s:
    case SNil{}: Short{{==}}
    case SCon{a,SNil{}}: Short{{==}}
    case SCon{a,SCon{b,SNil{}}}: Short{{==}}
    case SCon{a,SCon{b,SCon{c,SNil{}}}}: Short{{==}}
    case SCon{Chr{+a},SCon{Chr{+b},SCon{Chr{+c},SCon{Chr{+d},+tail}}}}:
      hex_case(hexes(a,b,c,d),a,b,c,d,tail,{==})

type BadHex<-s: String> is Type:
  Incomplete{size: N.lt(String.length(s),4n)}
  NonHex{a: U32,b: U32,c: U32,d: U32,tail: String,form: {s == U.text(U.Quad{a,b,c,d}) ++ tail : String},
    bad: {hexes(a,b,c,d) == False{} : Bool}}

type UnicodePrefix<-s: String> is Type:
  NoPrefix{miss: {String.starts_with(s,"\\u") == False{} : Bool}}
  Invalid{body: String,form: {s == "\\u" ++ body : String},why: BadHex<body>}
  HasUnit{q: U.Quad,tail: String,form: {s == U.spell(q,tail) : String},digits: U.digits(q)}

def after_prefix(+body: String,r: HexPrefix<body>) -> UnicodePrefix<"\\u" ++ body>:
  match r:
    case Short{size}: Invalid{body,{==},Incomplete{size}}
    case Bad{a,b,c,d,tail,form,bad}: Invalid{body,{==},NonHex{a,b,c,d,tail,form,bad}}
    case Unit4{+q,+tail,form,digits}:
      HasUnit{q,tail,Equal.cong(String,String,s => "\\u" ++ s,body,U.text(q) ++ tail,form),digits}

def unicode_case(+s: String,p: Prefix.Prefix<"\\u",s>) -> UnicodePrefix<s>:
  match p:
    case Prefix.Missing{absent}: NoPrefix{absent}
    case Prefix.Found{+body,spelled}:
      %Equal.sym(String,s,"\\u" ++ body,spelled) : UnicodePrefix<_>
      after_prefix(body,quad(body))

def unicode(+s: String) -> UnicodePrefix<s>:
  unicode_case(s,Prefix.prefix("\\u",s))

type HighAfter<-s: String> is Type:
  Lone{proof: Grammar.NotLow<s>}
  PairLow{q: U.Quad,tail: String,form: {s == U.spell(q,tail) : String},digits: U.digits(q),low: {J.is_lo(U.value(q)) == True{} : Bool}}
  MalformedNext{body: String,form: {s == "\\u" ++ body : String},why: BadHex<body>}

def low_case(b: Bool,+s: String,+q: U.Quad,+tail: String,form: {s == U.spell(q,tail) : String},digits: U.digits(q),
    low: {J.is_lo(U.value(q)) == b : Bool}) -> HighAfter<s>:
  match b:
    case False{}: Lone{Grammar.NonLowUnit{q,tail,form,digits,low}}
    case True{}: PairLow{q,tail,form,digits,low}

def classify_high(+s: String,view: UnicodePrefix<s>) -> HighAfter<s>:
  match view:
    case NoPrefix{miss}: Lone{Grammar.NonUnicode{miss}}
    case Invalid{body,form,why}: MalformedNext{body,form,why}
    case HasUnit{+q,+tail,form,digits}: low_case(J.is_lo(U.value(q)),s,q,tail,form,digits,{==})

def after_high(+s: String) -> HighAfter<s>:
  classify_high(s,unicode(s))
