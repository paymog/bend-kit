import Base
import ./distance-model-proof.bend as D
import ./distance-recurrence-proof.bend as R
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def eq_refl(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: eq_refl(p)

def eq_comm(a: Nat,b: Nat) -> {Nat.is_eq(a,b) == Nat.is_eq(b,a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: eq_comm(p,q)

def eq_true(+a: Nat,+b: Nat,h: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: Empty.absurd({0n == 1n+q : Nat},P.ft(h))
    case 1n+p 0n: Empty.absurd({1n+p == 0n : Nat},P.ft(h))
    case 1n++p 1n++q: Equal.cong(Nat,Nat,x => 1n+x,p,q,eq_true(p,q,h))

def word_same(+a: U32,+b: U32) -> {U32.is_eq(a,b) == Nat.is_eq(U32.to_nat(a),U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b))

def char_refl(+x: Char) -> {Char.is_eq(x,x) == True{} : Bool}:
  match x:
    case Chr{+a}:
      Equal.trans(Bool,U32.is_eq(a,a),Nat.is_eq(U32.to_nat(a),U32.to_nat(a)),True{},word_same(a,a),eq_refl(U32.to_nat(a)))

def char_comm(+x: Char,+y: Char) -> {Char.is_eq(x,y) == Char.is_eq(y,x) : Bool}:
  match x y:
    case Chr{+a} Chr{+b}:
      +u = U32.to_nat(a)
      +v = U32.to_nat(b)
      Equal.trans(Bool,U32.is_eq(a,b),Nat.is_eq(u,v),U32.is_eq(b,a),word_same(a,b),
        Equal.trans(Bool,Nat.is_eq(u,v),Nat.is_eq(v,u),U32.is_eq(b,a),eq_comm(u,v),Equal.sym(Bool,U32.is_eq(b,a),Nat.is_eq(v,u),word_same(b,a))))

def char_true(+x: Char,+y: Char,h: {Char.is_eq(x,y) == True{} : Bool}) -> {x == y : Char}:
  match x y:
    case Chr{+a} Chr{+b}:
      +u = U32.to_nat(a)
      +v = U32.to_nat(b)
      +e = Equal.trans(Bool,Nat.is_eq(u,v),U32.is_eq(a,b),True{},Equal.sym(Bool,U32.is_eq(a,b),Nat.is_eq(u,v),word_same(a,b)),h)
      Equal.cong(U32,Char,k => Chr{k},a,b,L.u32_to_nat_inj(a,b,eq_true(u,v,e)))

def opt(+a: List<&2,Char>,+b: List<&2,Char>) -> Nat:
  R.optimal(~Char,~Char.is_eq,a,b)

def cell_comm(+u: Nat,+l: Nat,+d: Nat,+same: Bool) -> {D.cell(u,l,d,same) == D.cell(l,u,d,same) : Nat}:
  Equal.cong(Nat,Nat,k => Nat.min(k,Nat.add(d,D.cost(same))),Nat.min(1n+u,1n+l),Nat.min(1n+l,1n+u),N.min_comm(1n+u,1n+l))

def flip_cell(+u: Nat,+l: Nat,+d: Nat,+p: Nat,+q: Nat,+r: Nat,+s: Bool,+t: Bool,
  eu: {u == q : Nat},el: {l == p : Nat},ed: {d == r : Nat},es: {s == t : Bool}) -> {D.cell(u,l,d,s) == D.cell(p,q,r,t) : Nat}:
  %eu : {D.cell(u,l,d,s) == D.cell(p,_,r,t) : Nat}
  %el : {D.cell(u,l,d,s) == D.cell(_,u,r,t) : Nat}
  %ed : {D.cell(u,l,d,s) == D.cell(l,u,_,t) : Nat}
  %es : {D.cell(u,l,d,s) == D.cell(l,u,d,_) : Nat}
  cell_comm(u,l,d,s)

def symmetry(+a: List<&2,Char>,+b: List<&2,Char>) -> {opt(a,b) == opt(b,a) : Nat}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{x,t}: {==}
    case Con{x,t} Nil{}: {==}
    case Con{+x,+xs} Con{+y,+ys}:
      flip_cell(opt(xs,y <> ys),opt(x <> xs,ys),opt(xs,ys),opt(ys,x <> xs),opt(y <> ys,xs),opt(ys,xs),Char.is_eq(x,y),Char.is_eq(y,x),
        symmetry(xs,y <> ys),symmetry(x <> xs,ys),symmetry(xs,ys),char_comm(x,y))

def min_zero(+x: Nat) -> {Nat.min(x,0n) == 0n : Nat}:
  N.le_antisymm(Nat.min(x,0n),0n,N.min_le_right(x,0n),N.zero_le(Nat.min(x,0n)))

def identity(+a: List<&2,Char>) -> {opt(a,a) == 0n : Nat}:
  match a:
    case Nil{}: {==}
    case Con{+x,+xs}:
      +u = opt(xs,x <> xs)
      +l = opt(x <> xs,xs)
      %Equal.sym(Bool,Char.is_eq(x,x),True{},char_refl(x)) : {D.cell(u,l,opt(xs,xs),_) == 0n : Nat}
      %Equal.sym(Nat,opt(xs,xs),0n,identity(xs)) : {D.cell(u,l,_,True{}) == 0n : Nat}
      min_zero(Nat.min(1n+u,1n+l))

def min_lower(+a: Nat,+b: Nat,+m: Nat,ha: N.le(m,a),hb: N.le(m,b)) -> N.le(m,Nat.min(a,b)):
  %Equal.sym(Bool,Nat.is_le(m,Nat.min(a,b)),Bool.and(Nat.is_le(m,a),Nat.is_le(m,b)),N.le_min(m,a,b)) : {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(m,a),True{},ha) : {Bool.and(_,Nat.is_le(m,b)) == True{} : Bool}
  hb

def positive(+u: Nat,+l: Nat,+d: Nat,+s: Bool,hd: N.le(1n,Nat.add(d,D.cost(s)))) -> N.le(1n,D.cell(u,l,d,s)):
  +m = Nat.min(1n+u,1n+l)
  min_lower(m,Nat.add(d,D.cost(s)),1n,min_lower(1n+u,1n+l,1n,N.succ_le_succ(0n,u,N.zero_le(u)),N.succ_le_succ(0n,l,N.zero_le(l))),hd)

def zero_cell(+u: Nat,+l: Nat,+d: Nat,s: Bool,h: {D.cell(u,l,d,s) == 0n : Nat}) -> {s == True{} : Bool} & {d == 0n : Nat}:
  match d s:
    case 0n True{}: ({==},{==})
    case 1n+p True{}:
      +bad : N.le(1n,0n) = (%h : N.le(1n,_); positive(u,l,1n+p,True{},N.succ_le_succ(0n,Nat.add(p,0n),N.zero_le(Nat.add(p,0n)))))
      Empty.absurd({True{} == True{} : Bool} & {1n+p == 0n : Nat},P.ft(bad))
    case 0n False{}:
      +bad : N.le(1n,0n) = (%h : N.le(1n,_); positive(u,l,0n,False{},{==}))
      Empty.absurd({False{} == True{} : Bool} & {0n == 0n : Nat},P.ft(bad))
    case 1n+p False{}:
      +bad : N.le(1n,0n) = (%h : N.le(1n,_); positive(u,l,1n+p,False{},N.succ_le_succ(0n,Nat.add(p,1n),N.zero_le(Nat.add(p,1n)))))
      Empty.absurd({False{} == True{} : Bool} & {1n+p == 0n : Nat},P.ft(bad))

def prepend(+x: Char,+y: Char,+xs: List<&2,Char>,+ys: List<&2,Char>,e: {x == y : Char},h: {xs == ys : List<&2,Char>}) -> {x <> xs == y <> ys : List<&2,Char>}:
  %e : {x <> xs == _ <> ys : List<&2,Char>}
  %h : {x <> xs == x <> _ : List<&2,Char>}
  {==}

def separate_step(+x: Char,+y: Char,+xs: List<&2,Char>,+ys: List<&2,Char>,facts: {Char.is_eq(x,y) == True{} : Bool} & {opt(xs,ys) == 0n : Nat},
  recur: @h:{opt(xs,ys) == 0n : Nat} -> {xs == ys : List<&2,Char>}) -> {x <> xs == y <> ys : List<&2,Char>}:
  (e,d) = facts
  prepend(x,y,xs,ys,char_true(x,y,e),recur(d))

def separation(+a: List<&2,Char>,+b: List<&2,Char>,h: {opt(a,b) == 0n : Nat}) -> {a == b : List<&2,Char>}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{x,t}: Empty.absurd({Nil{} == x <> t : List<&2,Char>},P.sne(List.length(&2,Char,t),h))
    case Con{x,t} Nil{}: Empty.absurd({x <> t == Nil{} : List<&2,Char>},P.sne(List.length(&2,Char,t),h))
    case Con{+x,+xs} Con{+y,+ys}:
      separate_step(x,y,xs,ys,zero_cell(opt(xs,y <> ys),opt(x <> xs,ys),opt(xs,ys),Char.is_eq(x,y),h),p => separation(xs,ys,p))
