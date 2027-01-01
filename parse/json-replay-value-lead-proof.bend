import Base
import ./json.bend as J
import ./json-number-string-proof.bend as Digit
import ./json-number-malformed-proof.bend as Number
import ./json-keyword-rejection-proof.bend as Keyword
import ./json-packed-value-dispatch-proof.bend as Dispatch
import ./json-ascii-dispatch-proof.bend as Ascii
import ../json/parser-proof.bend as K
import ../bytes/append-proof.bend as Word

type Leader<-s: String> is Type:
  Quote{tail: String,shape: {s == SCon{Chr{34},tail} : String}}
  Array{tail: String,shape: {s == SCon{Chr{91},tail} : String}}
  Object{tail: String,shape: {s == SCon{Chr{123},tail} : String}}
  Word{lit: K.Literal,tail: String,shape: {s == Keyword.headed(lit,tail) : String}}
  Numeric{lead: Number.leading(s)}
  Invalid{kind: Dispatch.NonValue<Ascii.first(s)>,minus: {U32.is_eq(Ascii.first(s),45) == False{} : Bool},digit: Digit.no_digit(s)}

def shape(+c: U32,+k: U32,+tail: String,hi: {U32.is_eq(c,k) == True{} : Bool}) -> {SCon{Chr{c},tail} == SCon{Chr{k},tail} : String}:
  Equal.cong(U32,String,x => SCon{Chr{x},tail},c,k,Word.u32_eq_true(c,k,hi))

def signed(minus: Bool,digit: Bool,+c: U32,+tail: String,kind: Dispatch.NonValue<c>,
    e1: {U32.is_eq(c,45) == minus : Bool},e2: {J.is_digit(c) == digit : Bool}) -> Leader<SCon{Chr{c},tail}>:
  match minus digit:
    case True{} _:
      Numeric{(%Equal.sym(Bool,U32.is_eq(c,45),True{},e1) : {Bool.or(_,J.is_digit(c)) == True{} : Bool}; {==})}
    case False{} True{}:
      Numeric{(%Equal.sym(Bool,U32.is_eq(c,45),False{},e1) : {Bool.or(_,J.is_digit(c)) == True{} : Bool}; e2)}
    case False{} False{}: Invalid{kind,e1,e2}

def classify(q: Bool,a: Bool,o: Bool,t: Bool,f: Bool,n: Bool,+c: U32,+tail: String,
    qb: {U32.is_eq(c,34) == q : Bool},ab: {U32.is_eq(c,91) == a : Bool},ob: {U32.is_eq(c,123) == o : Bool},
    tb: {U32.is_eq(c,116) == t : Bool},fb: {U32.is_eq(c,102) == f : Bool},nb: {U32.is_eq(c,110) == n : Bool}) -> Leader<SCon{Chr{c},tail}>:
  match q a o t f n:
    case True{} _ _ _ _ _: Quote{tail,shape(c,34,tail,qb)}
    case False{} True{} _ _ _ _: Array{tail,shape(c,91,tail,ab)}
    case False{} False{} True{} _ _ _: Object{tail,shape(c,123,tail,ob)}
    case False{} False{} False{} True{} _ _: Word{K.TrueWord{},tail,shape(c,116,tail,tb)}
    case False{} False{} False{} False{} True{} _: Word{K.FalseWord{},tail,shape(c,102,tail,fb)}
    case False{} False{} False{} False{} False{} True{}: Word{K.NullWord{},tail,shape(c,110,tail,nb)}
    case False{} False{} False{} False{} False{} False{}:
      signed(U32.is_eq(c,45),J.is_digit(c),c,tail,Dispatch.NonValue{qb,ab,fb,nb,tb,ob},{==},{==})

def read(s: String) -> Leader<s>:
  match s:
    case SNil{}: Invalid{Dispatch.NonValue{{==},{==},{==},{==},{==},{==}},{==},Unit{}}
    case SCon{Chr{+c},+t}:
      classify(U32.is_eq(c,34),U32.is_eq(c,91),U32.is_eq(c,123),U32.is_eq(c,116),U32.is_eq(c,102),U32.is_eq(c,110),c,t,{==},{==},{==},{==},{==},{==})
