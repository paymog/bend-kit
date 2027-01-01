import Base
import ./text.bend as T
import ./distance-model-proof.bend as D
import ./distance-proof.bend as W
import ./distance-recurrence-proof.bend as R
import ./distance-metric-proof.bend as M
import ./distance-triangle-proof.bend as Tri
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def chars(+s: String) -> List<&2,Char>: String.to_list(s)
def reversed(+s: String) -> List<&2,Char>: R.reverse_onto(Char,chars(s),Nil{})
def size(+s: String) -> Nat: List.length(&2,Char,chars(s))
def fits(+a: String,+b: String,+cap: Nat) -> Data: N.lt(Nat.add(size(a),size(b)),cap)

def exact(+a: String,+b: String,+cap: Nat,e: {cap == L.pow2(32n) : Nat},h: fits(a,b,cap)) ->
  {U32.to_nat(T.distance(a,b)) == M.opt(reversed(a),reversed(b)) : Nat}:
  +x = chars(a)
  +y = chars(b)
  Equal.trans(Nat,U32.to_nat(T.distance(a,b)),D.distance(~Char,~Char.is_eq,x,y),M.opt(reversed(a),reversed(b)),
    W.distance(~Char,~Char.is_eq,x,y,cap,e,h),R.distance(~Char,~Char.is_eq,x,y))

def append(xs: List<&2,Char>,ys: List<&2,Char>) -> List<&2,Char>:
  match xs:
    case Nil{}: ys
    case Con{x,t}: x <> append(t,ys)

def rev_twice(+xs: List<&2,Char>,+acc: List<&2,Char>,+out: List<&2,Char>) ->
  {R.reverse_onto(Char,R.reverse_onto(Char,xs,acc),out) == R.reverse_onto(Char,acc,append(xs,out)) : List<&2,Char>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: rev_twice(t,x <> acc,out)

def append_empty(+xs: List<&2,Char>) -> {append(xs,Nil{}) == xs : List<&2,Char>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}: Equal.cong(List<&2,Char>,List<&2,Char>,r => x <> r,append(t,Nil{}),t,append_empty(t))

def unrev(+s: String) -> {R.reverse_onto(Char,reversed(s),Nil{}) == chars(s) : List<&2,Char>}:
  +xs = chars(s)
  Equal.trans(List<&2,Char>,R.reverse_onto(Char,reversed(s),Nil{}),append(xs,Nil{}),xs,rev_twice(xs,Nil{},Nil{}),append_empty(xs))

def from_chars(+s: String) -> {String.from_list(chars(s)) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}: Equal.cong(String,String,u => SCon{c,u},String.from_list(chars(t)),t,from_chars(t))

def chars_inj(+a: String,+b: String,h: {chars(a) == chars(b) : List<&2,Char>}) -> {a == b : String}:
  Equal.trans(String,a,String.from_list(chars(a)),b,Equal.sym(String,String.from_list(chars(a)),a,from_chars(a)),
    Equal.trans(String,String.from_list(chars(a)),String.from_list(chars(b)),b,
      Equal.cong(List<&2,Char>,String,String.from_list,chars(a),chars(b),h),from_chars(b)))

def reversed_inj(+a: String,+b: String,h: {reversed(a) == reversed(b) : List<&2,Char>}) -> {a == b : String}:
  +x = R.reverse_onto(Char,reversed(a),Nil{})
  +y = R.reverse_onto(Char,reversed(b),Nil{})
  chars_inj(a,b,Equal.trans(List<&2,Char>,chars(a),x,chars(b),Equal.sym(List<&2,Char>,x,chars(a),unrev(a)),
    Equal.trans(List<&2,Char>,x,y,chars(b),Equal.cong(List<&2,Char>,List<&2,Char>,r => R.reverse_onto(Char,r,Nil{}),reversed(a),reversed(b),h),unrev(b))))

def reflexive(+s: String,+cap: Nat,e: {cap == L.pow2(32n) : Nat},h: fits(s,s,cap)) -> {T.distance(s,s) == 0 : U32}:
  +v = M.opt(reversed(s),reversed(s))
  L.u32_to_nat_inj(T.distance(s,s),0,Equal.trans(Nat,U32.to_nat(T.distance(s,s)),v,0n,exact(s,s,cap,e,h),M.identity(reversed(s))))

def separates(+a: String,+b: String,+cap: Nat,e: {cap == L.pow2(32n) : Nat},h: fits(a,b,cap),z: {T.distance(a,b) == 0 : U32}) -> {a == b : String}:
  +x = reversed(a)
  +y = reversed(b)
  +p = M.opt(x,y)
  +q = U32.to_nat(T.distance(a,b))
  +eq = Equal.trans(Nat,p,q,0n,Equal.sym(Nat,q,p,exact(a,b,cap,e,h)),Equal.cong(U32,Nat,U32.to_nat,T.distance(a,b),0,z))
  reversed_inj(a,b,M.separation(x,y,eq))

def symmetry(+a: String,+b: String,+cap: Nat,+e: {cap == L.pow2(32n) : Nat},+h: fits(a,b,cap)) -> {T.distance(a,b) == T.distance(b,a) : U32}:
  +p = M.opt(reversed(a),reversed(b))
  +q = M.opt(reversed(b),reversed(a))
  +x = U32.to_nat(T.distance(a,b))
  +y = U32.to_nat(T.distance(b,a))
  +right = L.lt_rw(Nat.add(size(b),size(a)),Nat.add(size(a),size(b)),cap,N.add_comm(size(b),size(a)),h)
  L.u32_to_nat_inj(T.distance(a,b),T.distance(b,a),Equal.trans(Nat,x,p,y,exact(a,b,cap,e,h),
    Equal.trans(Nat,p,q,y,M.symmetry(reversed(a),reversed(b)),Equal.sym(Nat,y,q,exact(b,a,cap,e,right)))))

def triangle(+a: String,+b: String,+c: String,+cap: Nat,+e: {cap == L.pow2(32n) : Nat},ab: fits(a,b,cap),bc: fits(b,c,cap),ac: fits(a,c,cap)) ->
  N.le(U32.to_nat(T.distance(a,c)),Nat.add(U32.to_nat(T.distance(a,b)),U32.to_nat(T.distance(b,c)))):
  +x = reversed(a)
  +y = reversed(b)
  +z = reversed(c)
  %Equal.sym(Nat,U32.to_nat(T.distance(a,c)),M.opt(x,z),exact(a,c,cap,e,ac)) : N.le(_,Nat.add(U32.to_nat(T.distance(a,b)),U32.to_nat(T.distance(b,c))))
  %Equal.sym(Nat,U32.to_nat(T.distance(a,b)),M.opt(x,y),exact(a,b,cap,e,ab)) : N.le(M.opt(x,z),Nat.add(_,U32.to_nat(T.distance(b,c))))
  %Equal.sym(Nat,U32.to_nat(T.distance(b,c)),M.opt(y,z),exact(b,c,cap,e,bc)) : N.le(M.opt(x,z),Nat.add(M.opt(x,y),_))
  Tri.triangle(x,y,z)
