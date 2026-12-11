import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-ascii-proof.bend as Ascii

def Clear(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{+h,t}: +Sigma<{Char.is_eq(h,'/') == False{} : Bool},_ => Clear(t)>

def digit(+c: U32,d: Ascii.Digit<c>) -> {Char.is_eq(Chr{c},'/') == False{} : Bool}:
  Ascii.Digit{+w,h,e} = d
  %Equal.sym(U32,c,U32.add(48,w),e) : {Char.is_eq(Chr{_},'/') == False{} : Bool}
  Ascii.digit.elim(v => {Char.is_eq(B.Mag.dig(v),'/') == False{} : Bool},w,h,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def from.digits(+s: String,h: Ascii.All(s)) -> Clear(s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{c},+t}:
      (hd,td) = h
      (digit(c,hd),from.digits(t,td))

def magnitude(+a: U32,+b: M.Limbs,h: M.Canon(10000,a <> b)) -> Clear(B.Mag.show(a <> b,"")):
  (d,_) = h
  +text = B.Mag.show(a <> b,"")
  from.digits(text,Ascii.mag(a <> b,"",d,Unit{}))

def clear.zero() -> Clear("0"):
  from.digits("0",(Ascii.Digit{0,{==},{==}},Unit{}))

def clear.minus(+s: String,h: Clear(s)) -> Clear(SCon{'-',s}):
  ({==},h)

def shown.magnitude(sign: Bool,+xs: M.Limbs,h: M.Canon(10000,xs)) -> Clear(B.BigInt.show(B.BigInt{sign,xs})):
  match sign xs:
    case False{} Nil{}: clear.zero()
    case True{} Nil{}: clear.zero()
    case False{} a <> b: magnitude(a,b,h)
    case True{} +a <> +b: clear.minus(B.Mag.show(a <> b,""),magnitude(a,b,h))

def shown(+x: B.BigInt,h: M.Canonical(x)) -> Clear(B.BigInt.show(x)):
  B.BigInt{s,xs} = x
  shown.magnitude(s,xs,h)

def split.prefix(+s: String,+t: String,+h: String,+tail: List<&2,String>,clear: Clear(s),e: {String.split(t,'/') == h <> tail : List<&2,String>}) ->
  {String.split(s ++ t,'/') == (s ++ h) <> tail : List<&2,String>}:
  match s:
    case SNil{}: e
    case SCon{+c,+u}:
      (ok,rest) = clear
      +re = String.split(u ++ t,'/')
      +rs : List<&2,String> = (u ++ h) <> tail
      +a = Char.is_eq(c,'/')
      %Equal.sym(Bool,a,False{},ok) : {String.split.fin(c,re,_) == SCon{c,u ++ h} <> tail : List<&2,String>}
      Equal.cong(List<&2,String>,List<&2,String>,p => String.split.push(c,p),re,rs,split.prefix(u,t,h,tail,rest,e))

def append.nil(+s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}: Equal.cong(String,String,u => SCon{c,u},t ++ SNil{},t,append.nil(t))

def alone(+s: String,clear: Clear(s)) -> {String.split(s,'/') == s <> Nil{} : List<&2,String>}:
  +a = s ++ SNil{}
  +e = append.nil(s)
  Equal.trans(List<&2,String>,String.split(s,'/'),String.split(a,'/'),s <> Nil{},Equal.cong(String,List<&2,String>,v => String.split(v,'/'),s,a,Equal.sym(String,a,s,e)),
    Equal.trans(List<&2,String>,String.split(a,'/'),a <> Nil{},s <> Nil{},split.prefix(s,SNil{},SNil{},Nil{},clear,{==}),
      Equal.cong(String,List<&2,String>,v => v <> Nil{},a,s,e)))

def fraction(+a: String,+b: String,ha: Clear(a),hb: Clear(b)) ->
  {String.split(a ++ "/" ++ b,'/') == a <> b <> Nil{} : List<&2,String>}:
  +sep : String = SCon{Chr{47},b}
  +mid = a ++ sep
  +out : List<&2,String> = a <> b <> Nil{}
  +h = Equal.cong(List<&2,String>,List<&2,String>,xs => SNil{} <> xs,String.split(b,'/'),b <> Nil{},alone(b,hb))
  +e = split.prefix(a,sep,SNil{},b <> Nil{},ha,h)
  Equal.trans(List<&2,String>,String.split(mid,'/'),(a ++ SNil{}) <> b <> Nil{},out,e,
    Equal.cong(String,List<&2,String>,v => v <> b <> Nil{},a ++ SNil{},a,append.nil(a)))
