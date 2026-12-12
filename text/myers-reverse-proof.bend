import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-trim-proof.bend as Trim
import ../collections/deque.bend as Q
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rg(-A: Data,xs: List<&2,A>,acc: List<&2,A>) -> List<&2,A>: List.reverse.go(&2,A,xs,acc)
def rev(-A: Data,xs: List<&2,A>) -> List<&2,A>: rg(A,xs,Nil{})
def rev_edits(+es: C.Edits()) -> C.Edits(): rev(T.Edit<Char>,es)

def before_into(es: C.Edits(),+acc: C.Edits()) ->
  {T.before(Char,rg(T.Edit<Char>,es,acc)) == rg(Char,T.before(Char,es),T.before(Char,acc)) : C.Chars()}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{x},t}: before_into(t,T.Del{x} <> acc)
    case Con{T.Ins{y},t}: before_into(t,T.Ins{y} <> acc)
    case Con{T.Same{x,y},t}: before_into(t,T.Same{x,y} <> acc)

def after_into(es: C.Edits(),+acc: C.Edits()) ->
  {T.after(Char,rg(T.Edit<Char>,es,acc)) == rg(Char,T.after(Char,es),T.after(Char,acc)) : C.Chars()}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{x},t}: after_into(t,T.Del{x} <> acc)
    case Con{T.Ins{y},t}: after_into(t,T.Ins{y} <> acc)
    case Con{T.Same{x,y},t}: after_into(t,T.Same{x,y} <> acc)

def aligned_into(es: C.Edits(),+acc: C.Edits(),h: I.Aligned(es),z: I.Aligned(acc)) -> I.Aligned(rg(T.Edit<Char>,es,acc)):
  match es:
    case Nil{}: z
    case Con{T.Del{x},t}: aligned_into(t,T.Del{x} <> acc,h,z)
    case Con{T.Ins{y},t}: aligned_into(t,T.Ins{y} <> acc,h,z)
    case Con{T.Same{x,y},t}:
      (e,rest) = h
      aligned_into(t,T.Same{x,y} <> acc,rest,(e,z))

def cost_into(es: C.Edits(),+acc: C.Edits()) ->
  {I.price(rg(T.Edit<Char>,es,acc)) == Nat.add(I.price(es),I.price(acc)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{T.Same{x,y},t}: cost_into(t,T.Same{x,y} <> acc)
    case Con{T.Del{+x},+t}:
      %N.add_succ(I.price(t),I.price(acc)) : {I.price(rg(T.Edit<Char>,t,T.Del{x} <> acc)) == _ : Nat}
      cost_into(t,T.Del{x} <> acc)
    case Con{T.Ins{+y},+t}:
      %N.add_succ(I.price(t),I.price(acc)) : {I.price(rg(T.Edit<Char>,t,T.Ins{y} <> acc)) == _ : Nat}
      cost_into(t,T.Ins{y} <> acc)

def before(+es: C.Edits()) -> {T.before(Char,rev_edits(es)) == rev(Char,T.before(Char,es)) : C.Chars()}:
  before_into(es,Nil{})

def after(+es: C.Edits()) -> {T.after(Char,rev_edits(es)) == rev(Char,T.after(Char,es)) : C.Chars()}:
  after_into(es,Nil{})

def cost(+es: C.Edits()) -> {I.price(rev_edits(es)) == I.price(es) : Nat}:
  %N.add_zero(I.price(es)) : {I.price(rev_edits(es)) == _ : Nat}
  cost_into(es,Nil{})

def projection(+x: C.Chars(),+y: C.Chars(),+z: C.Chars(),a: {x == rev(Char,y) : C.Chars()},b: {y == z : C.Chars()}) -> {x == rev(Char,z) : C.Chars()}:
  Equal.trans(C.Chars(),x,rev(Char,y),rev(Char,z),a,Equal.cong(C.Chars(),C.Chars(),v => rev(Char,v),y,z,b))

def submitted(+a: C.Chars(),+b: C.Chars(),+k: Nat,w: I.Witness(a,b,k)) -> I.Witness(rev(Char,a),rev(Char,b),k):
  match w:
    case Tuple{+es,Tuple{pa,Tuple{pb,Tuple{c,h}}}}:
      +out = rev_edits(es)
      (out,(projection(T.before(Char,out),T.before(Char,es),a,before(es),pa),
        (projection(T.after(Char,out),T.after(Char,es),b,after(es),pb),
         (Equal.trans(Nat,I.price(out),I.price(es),k,cost(es),c),aligned_into(es,Nil{},h,Unit{})))))

def witness_bound(+a: C.Chars(),+b: C.Chars(),+k: Nat,w: I.Witness(a,b,k)) -> N.le(I.optimal(a,b),k):
  match w:
    case Tuple{+es,Tuple{pa,Tuple{pb,Tuple{c,h}}}}:
      Trim.pointwise(a,b,es,k,h,pa,pb,(%c : N.le(I.price(es),_); N.le_refl(I.price(es))))

def reverse_opt(+a: C.Chars(),+b: C.Chars()) -> {I.optimal(rev(Char,a),rev(Char,b)) == I.optimal(a,b) : Nat}:
  +ar = rev(Char,a)
  +br = rev(Char,b)
  +c = I.optimal(a,b)
  +r = I.optimal(ar,br)
  N.le_antisymm(r,c,witness_bound(ar,br,c,submitted(a,b,c,I.attained(a,b))),
    (%L.reverse_reverse(&2,Char,a) : N.le(I.optimal(_,b),r);
     %L.reverse_reverse(&2,Char,b) : N.le(I.optimal(rev(Char,ar),_),r);
     witness_bound(rev(Char,ar),rev(Char,br),r,submitted(ar,br,r,I.attained(ar,br)))))

def rg_cat(-A: Data,xs: List<&2,A>,+ys: List<&2,A>,+acc: List<&2,A>) ->
  {rg(A,List.append(&2,A,xs,ys),acc) == rg(A,ys,rg(A,xs,acc)) : List<&2,A>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: rg_cat(A,t,ys,x <> acc)

def reverse_cat(+a: C.Chars(),+b: C.Chars()) -> {rev(Char,Trim.cat(a,b)) == Trim.cat(rev(Char,b),rev(Char,a)) : C.Chars()}:
  +t = rev(Char,a)
  +r = rg(Char,b,t)
  Equal.trans(C.Chars(),rev(Char,Trim.cat(a,b)),r,Trim.cat(rev(Char,b),t),rg_cat(Char,a,b,Nil{}),
    Equal.sym(C.Chars(),Trim.cat(rev(Char,b),t),r,Q.Deque.lemma.reverse_go(Char,b,t)))

def suffix(+p: C.Chars(),+a: C.Chars(),+b: C.Chars()) -> {I.optimal(Trim.cat(a,p),Trim.cat(b,p)) == I.optimal(a,b) : Nat}:
  +old = Trim.cat(a,p)
  +new = Trim.cat(b,p)
  +ar = rev(Char,a)
  +br = rev(Char,b)
  +pr = rev(Char,p)
  %reverse_opt(old,new) : {_ == I.optimal(a,b) : Nat}
  %Equal.sym(C.Chars(),rev(Char,old),Trim.cat(pr,ar),reverse_cat(a,p)) : {I.optimal(_,rev(Char,new)) == I.optimal(a,b) : Nat}
  %Equal.sym(C.Chars(),rev(Char,new),Trim.cat(pr,br),reverse_cat(b,p)) : {I.optimal(Trim.cat(pr,ar),_) == I.optimal(a,b) : Nat}
  %Equal.sym(Nat,I.optimal(Trim.cat(pr,ar),Trim.cat(pr,br)),I.optimal(ar,br),Trim.prefix(pr,ar,br)) : {_ == I.optimal(a,b) : Nat}
  reverse_opt(a,b)
