import Base
import ../bytes/append-proof.bend as Word

type Prefix<-p: String,-s: String> is Type:
  Found{rest: String, spelled: {s == p ++ rest : String}}
  Missing{absent: {String.starts_with(s,p) == False{} : Bool}}

def equal_heads(p: String,s: String) -> Bool:
  match p s:
    case SNil{} _: True{}
    case SCon{a,t} SNil{}: False{}
    case SCon{Chr{a},t} SCon{Chr{b},r}: U32.is_eq(b,a)

def prepend(+a: U32,+b: U32,+p: String,+s: String,+yes: {U32.is_eq(b,a) == True{} : Bool},t: Prefix<p,s>) ->
    Prefix<SCon{Chr{a},p},SCon{Chr{b},s}>:
  match t:
    case Found{+rest,same}:
      Found{rest,Equal.trans(String,SCon{Chr{b},s},SCon{Chr{a},s},SCon{Chr{a},p ++ rest},
        Equal.cong(U32,String,c => SCon{Chr{c},s},b,a,Word.u32_eq_true(b,a,yes)),
        Equal.cong(String,String,r => SCon{Chr{a},r},s,p ++ rest,same))}
    case Missing{err}:
      Missing{(%Equal.sym(Bool,U32.is_eq(b,a),True{},yes) : {String.starts_with.go.if(p,s,_) == False{} : Bool}; err)}

def inspect(p: String,+s: String,b: Bool,e: {equal_heads(p,s) == b : Bool}) -> Prefix<p,s>:
  match p s b:
    case SNil{} _ _: Found{s,{==}}
    case SCon{Chr{a},t} SNil{} _: Missing{{==}}
    case SCon{Chr{+a},+t} SCon{Chr{+c},+r} False{}:
      Missing{(%Equal.sym(Bool,U32.is_eq(c,a),False{},e) : {String.starts_with.go.if(t,r,_) == False{} : Bool}; {==})}
    case SCon{Chr{+a},+t} SCon{Chr{+c},+r} True{}:
      prepend(a,c,t,r,e,inspect(t,r,equal_heads(t,r),{==}))

def prefix(+p: String,+s: String) -> Prefix<p,s>:
  inspect(p,s,equal_heads(p,s),{==})
