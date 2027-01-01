import Base
import ./stable-sort-model.bend as M
import ./stable-select-proof.bend as S
import ./ordered-merge-proof.bend as O

def key(~A: Data, ~le: A -> A -> Bool, x: A, y: A) -> Bool:
  +a = x
  +b = y
  Bool.and(le(a,b),le(b,a))

def key_yes(~A: Data, ~le: A -> A -> Bool, +x: A, +y: A, xy: {le(x,y) == True{} : Bool}, yx: {le(y,x) == True{} : Bool}) -> {key(A,le,x,y) == True{} : Bool}:
  %Equal.sym(Bool,le(x,y),True{},xy) : {Bool.and(_,le(y,x)) == True{} : Bool}
  yx

def and_false(a: Bool) -> {Bool.and(a,False{}) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def disc(~A: Data, ~le: A -> A -> Bool, +x: A, +k: A, no: {le(x,k) == False{} : Bool}) -> {key(A,le,k,x) == False{} : Bool}:
  %Equal.sym(Bool,le(x,k),False{},no) : {Bool.and(le(k,x),_) == False{} : Bool}
  and_false(le(k,x))

def moves.step(~A: Data, ~le: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    seen: Bool, +k: A, +x: A, +y: A, ky: {le(k,y) == True{} : Bool}, no: {le(x,y) == False{} : Bool}, eq: {le(x,k) == seen : Bool}) ->
    {le(x,k) == False{} : Bool}:
  match seen:
    case False{}:
      eq
    case True{}:
      Empty.absurd({le(x,k) == False{} : Bool},O.false_true(Equal.trans(Bool,False{},le(x,y),True{},Equal.sym(Bool,le(x,y),False{},no),trans(x,k,y,eq,ky))))

def and_right(a: Bool, +b: Bool, h: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool},O.false_true(h))

def and_left(a: Bool, +b: Bool, h: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def moves(~A: Data, ~le: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    +k: A, +x: A, +y: A, h: {key(A,le,k,y) == True{} : Bool}, e: {le(x,y) == False{} : Bool}) -> {le(x,k) == False{} : Bool}:
  moves.step(A,le,trans,le(x,k),k,x,y,and_left(le(k,y),le(y,k),h),e,{==})


def selected(~A: Data, ~le: A -> A -> Bool, +k: A, +x: A, +t: List<&2,A>, keep: {key(A,le,k,x) == True{} : Bool}) ->
    {M.select(A,key(A,le),k,x <> t) == x <> M.select(A,key(A,le),k,t) : List<&2,A>}:
  %Equal.sym(Bool,key(A,le,k,x),True{},keep) : {M.select.if(A,_,x,M.select(A,key(A,le),k,t)) == x <> M.select(A,key(A,le),k,t) : List<&2,A>}
  {==}

def inhabited(~A: Data, xs: List<&2,A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x,t}:
      True{}

def nil_cons(~A: Data, +h: A, +t: List<&2,A>, e: {Nil{} == h <> t : List<&2,A>}) -> Empty:
  O.false_true(Equal.cong(List<&2,A>,Bool,inhabited(A),Nil{},h <> t,e))

def head(~A: Data, +fallback: A, xs: List<&2,A>) -> A:
  match xs:
    case Nil{}:
      fallback
    case Con{x,t}:
      x

def tail(~A: Data, xs: List<&2,A>) -> List<&2,A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x,t}:
      t

def Sel(~A: Data, ~le: A -> A -> Bool, k: A, xs: List<&2,A>) -> List<&2,A>:
  M.select(A,key(A,le),k,xs)

def head_eq(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    +x: A, +xs: List<&2,A>, +y: A, +ys: List<&2,A>, +xy: {le(x,y) == True{} : Bool}, +yx: {le(y,x) == True{} : Bool},
    eq: {Sel(A,le,x,x <> xs) == Sel(A,le,x,y <> ys) : List<&2,A>}) -> {x == y : A}:
  Equal.cong(List<&2,A>,A,head(A,x),x <> Sel(A,le,x,xs),y <> Sel(A,le,x,ys),
    Equal.trans(List<&2,A>,x <> Sel(A,le,x,xs),Sel(A,le,x,x <> xs),y <> Sel(A,le,x,ys),
      Equal.sym(List<&2,A>,Sel(A,le,x,x <> xs),x <> Sel(A,le,x,xs),selected(A,le,x,x,xs,key_yes(A,le,x,x,refl(x),refl(x)))),
      Equal.trans(List<&2,A>,Sel(A,le,x,x <> xs),Sel(A,le,x,y <> ys),y <> Sel(A,le,x,ys),eq,selected(A,le,x,y,ys,key_yes(A,le,x,y,xy,yx)))))

def no_head(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    +x: A, +t: List<&2,A>, +y: A, +ys: List<&2,A>, no: {Sel(A,le,y,x <> t) == Nil{} : List<&2,A>},
    eq: {Sel(A,le,y,x <> t) == Sel(A,le,y,y <> ys) : List<&2,A>}) -> Empty:
  nil_cons(A,y,Sel(A,le,y,ys),
    Equal.trans(List<&2,A>,Nil{},Sel(A,le,y,x <> t),y <> Sel(A,le,y,ys),
      Equal.sym(List<&2,A>,Sel(A,le,y,x <> t),Nil{},no),
      Equal.trans(List<&2,A>,Sel(A,le,y,x <> t),Sel(A,le,y,y <> ys),y <> Sel(A,le,y,ys),eq,selected(A,le,y,y,ys,key_yes(A,le,y,y,refl(y),refl(y))))))

def cancel_select(~A: Data, ~le: A -> A -> Bool, keep: Bool, +k: A, +x: A, +a: List<&2,A>, +b: List<&2,A>,
    h: {M.select.if(A,keep,x,Sel(A,le,k,a)) == M.select.if(A,keep,x,Sel(A,le,k,b)) : List<&2,A>}) ->
    {Sel(A,le,k,a) == Sel(A,le,k,b) : List<&2,A>}:
  match keep:
    case False{}:
      h
    case True{}:
      Equal.cong(List<&2,A>,List<&2,A>,tail(A),x <> Sel(A,le,k,a),x <> Sel(A,le,k,b),h)

def heads(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    xy: Bool, yx: Bool, +x: A, +a: List<&2,A>, +y: A, +b: List<&2,A>,
    sa: M.Sorted(A,le,x <> a), sb: M.Sorted(A,le,y <> b), ex: {le(x,y) == xy : Bool}, ey: {le(y,x) == yx : Bool},
    px: {Sel(A,le,x,x <> a) == Sel(A,le,x,y <> b) : List<&2,A>},
    py: {Sel(A,le,y,x <> a) == Sel(A,le,y,y <> b) : List<&2,A>}) -> {x == y : A}:
  match xy yx:
    case False{} _:
      Empty.absurd({x == y : A},no_head(A,le,refl,x,a,y,b,
        S.none_after(A,le,key(A,le),trans,(u => k => p => disc(A,le,u,k,p)),y,x <> a,sa,ex),py))
    case True{} False{}:
      Empty.absurd({x == y : A},no_head(A,le,refl,y,b,x,a,
        S.none_after(A,le,key(A,le),trans,(u => k => p => disc(A,le,u,k,p)),x,y <> b,sb,ey),
        Equal.sym(List<&2,A>,Sel(A,le,x,x <> a),Sel(A,le,x,y <> b),px)))
    case True{} True{}:
      head_eq(A,le,refl,x,a,y,b,ex,ey,px)

def select_tail(~A: Data, ~le: A -> A -> Bool, +k: A, +x: A, +a: List<&2,A>, +y: A, +b: List<&2,A>,
    e: {x == y : A}, s: {Sel(A,le,k,x <> a) == Sel(A,le,k,y <> b) : List<&2,A>}) ->
    {Sel(A,le,k,a) == Sel(A,le,k,b) : List<&2,A>}:
  cancel_select(A,le,key(A,le,k,x),k,x,a,b,
    (%Equal.sym(A,x,y,e) : {Sel(A,le,k,x <> a) == Sel(A,le,k,_ <> b) : List<&2,A>}; s))

def sorted_tail(~A: Data, ~le: A -> A -> Bool, +x: A, +t: List<&2,A>, p: M.Sorted(A,le,x <> t)) -> M.Sorted(A,le,t):
  (h,s) = p
  s

def join_eq(~A: Data, +x: A, +a: List<&2,A>, +y: A, +b: List<&2,A>, h: {x == y : A}, e: {a == b : List<&2,A>}) ->
    {x <> a == y <> b : List<&2,A>}:
  %h : {x <> a == _ <> b : List<&2,A>}
  Equal.cong(List<&2,A>,List<&2,A>,t => x <> t,a,b,e)

def Evidence(~A: Data, ~le: A -> A -> Bool, +a: List<&2,A>, +b: List<&2,A>, keys: List<&2,A>) -> Data:
  match keys:
    case Nil{}:
      Unit
    case Con{+k,+t}:
      +Sigma<{Sel(A,le,k,a) == Sel(A,le,k,b) : List<&2,A>}, _ => Evidence(A,le,a,b,t)>

def tail_evidence(~A: Data, ~le: A -> A -> Bool, keys: List<&2,A>, +x: A, +a: List<&2,A>, +y: A, +b: List<&2,A>,
    +h: {x == y : A}, e: Evidence(A,le,x <> a,y <> b,keys)) -> Evidence(A,le,a,b,keys):
  match keys:
    case Nil{}:
      Unit{}
    case Con{+k,+t}:
      (p,q) = e
      (select_tail(A,le,k,x,a,y,b,h,p),tail_evidence(A,le,t,x,a,y,b,h,q))

def missing_left(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    +y: A, +b: List<&2,A>, p: Evidence(A,le,Nil{},y <> b,y <> b)) -> Empty:
  (q, rest) = p
  nil_cons(A,y,Sel(A,le,y,b),
    Equal.trans(List<&2,A>,Nil{},Sel(A,le,y,y <> b),y <> Sel(A,le,y,b),q,selected(A,le,y,y,b,key_yes(A,le,y,y,refl(y),refl(y)))))

def missing_right(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    +x: A, +a: List<&2,A>, p: Evidence(A,le,x <> a,Nil{},x <> a)) -> Empty:
  (q, rest) = p
  nil_cons(A,x,Sel(A,le,x,a),
    Equal.trans(List<&2,A>,Nil{},Sel(A,le,x,x <> a),x <> Sel(A,le,x,a),
      Equal.sym(List<&2,A>,Sel(A,le,x,x <> a),Nil{},q),selected(A,le,x,x,a,key_yes(A,le,x,x,refl(x),refl(x)))))

def unique_step(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    +x: A, +a: List<&2,A>, +y: A, +b: List<&2,A>, sx: M.Sorted(A,le,x <> a), sy: M.Sorted(A,le,y <> b),
    px: Evidence(A,le,x <> a,y <> b,x <> a), py: Evidence(A,le,x <> a,y <> b,y <> b),
    ih: Evidence(A,le,a,b,a) -> Evidence(A,le,a,b,b) -> {a == b : List<&2,A>}) -> {x <> a == y <> b : List<&2,A>}:
  (hx,tx) = px
  (hy,ty) = py
  +eq = heads(A,le,refl,trans,le(x,y),le(y,x),x,a,y,b,sx,sy,{==},{==},hx,hy)
  join_eq(A,x,a,y,b,eq,ih(tail_evidence(A,le,a,x,a,y,b,eq,tx),tail_evidence(A,le,b,x,a,y,b,eq,ty)))

def unique(~A: Data, ~le: A -> A -> Bool, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    +xs: List<&2,A>, +ys: List<&2,A>, +sx: M.Sorted(A,le,xs), +sy: M.Sorted(A,le,ys),
    px: Evidence(A,le,xs,ys,xs), py: Evidence(A,le,xs,ys,ys)) ->
    {xs == ys : List<&2,A>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y,+b}:
      Empty.absurd({Nil{} == y <> b : List<&2,A>},missing_left(A,le,refl,y,b,py))
    case Con{+x,+a} Nil{}:
      Empty.absurd({x <> a == Nil{} : List<&2,A>},missing_right(A,le,refl,x,a,px))
    case Con{+x,+a} Con{+y,+b}:
      unique_step(A,le,refl,trans,x,a,y,b,sx,sy,px,py,
        pa => pb => unique(A,le,refl,trans,a,b,sorted_tail(A,le,x,a,sx),sorted_tail(A,le,y,b,sy),pa,pb))
