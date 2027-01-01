import Base
import ./codec.bend as C
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree

def prefix(+p: String) -> String: p ++ C.nul()

type First<-text: String> is Type:
  FoundNul{before: String, after: String, split: {text == prefix(before) ++ after : String}, clean: Z.NulFree(before)}
  NoNul{clean: Z.NulFree(text)}

def prepend(+c: U32,+s: String,nz: {U32.is_eq(c,0) == False{} : Bool},found: First<s>) -> First<SCon{Chr{c},s}>:
  match found:
    case NoNul{clean}: NoNul{(nz,clean)}
    case FoundNul{+before,+after,split,clean}:
      FoundNul{SCon{Chr{c},before},after,Equal.cong(String,String,v => SCon{Chr{c},v},s,prefix(before) ++ after,split),(nz,clean)}

def dispatch(zero: Bool,+c: U32,+s: String,e: {U32.is_eq(c,0) == zero : Bool},rest: Unit -> First<s>) -> First<SCon{Chr{c},s}>:
  match zero:
    case False{}: prepend(c,s,e,rest(Unit{}))
    case True{}:
      FoundNul{SNil{},s,Equal.cong(U32,String,v => SCon{Chr{v},s},c,0,Packed.u32_eq_true(c,0,e)),Unit{}}

def split(s: String) -> First<s>:
  match s:
    case SNil{}: NoNul{Unit{}}
    case SCon{Chr{+c},+t}: dispatch(U32.is_eq(c,0),c,t,{==},_ => split(t))

def prefix_reads(s: String,+tail: String,+t: Tree.Tree<U32>,+i: U32,r: Packed.Reads(s ++ tail,t,i)) -> Packed.Reads(s,t,i):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+p}:
      (head,rest) = r
      (head,prefix_reads(p,tail,t,U32.add(i,1),rest))
