import Base
import ./text.bend as T
import ./patch-rows-proof.bend as R
import ./distance-metric-proof.bend as E
import ../lemmas/perfect.bend as P

def non_eq_go(a: String,b: String,c: Cmp,z: {Cmp.is_eq(c) == False{} : Bool}) ->
  {Cmp.is_eq(String.order.go(a,b,c)) == False{} : Bool}:
  match a b c:
    case SNil{} SNil{} _: z
    case SNil{} SCon{_,_} LT{}: {==}
    case SNil{} SCon{_,_} GT{}: {==}
    case SCon{_,_} SNil{} LT{}: {==}
    case SCon{_,_} SNil{} GT{}: {==}
    case SCon{Chr{_},_} SCon{Chr{_},_} LT{}: {==}
    case SCon{Chr{_},_} SCon{Chr{_},_} GT{}: {==}
    case _ _ EQ{}: Empty.absurd({Cmp.is_eq(String.order.go(a,b,EQ{})) == False{} : Bool},P.ft(Equal.sym(Bool,True{},False{},z)))

def finish_chars(+x: Char,+y: Char,+xs: String,+ys: String,h: {x == y : Char},r: {xs == ys : String}) ->
  {SCon{x,xs} == SCon{y,ys} : String}:
  %h : {SCon{x,xs} == SCon{_,ys} : String}
  Equal.cong(String,String,t => SCon{x,t},xs,ys,r)

def char_step(c: Cmp,+x: U32,+y: U32,+xs: String,+ys: String,e: {U32.cmp(x,y) == c : Cmp},
  h: {Cmp.is_eq(String.order.go(xs,ys,c)) == True{} : Bool},ih: {String.eq(xs,ys) == True{} : Bool} -> {xs == ys : String}) ->
  {SCon{Chr{x},xs} == SCon{Chr{y},ys} : String}:
  match c:
    case EQ{}:
      finish_chars(Chr{x},Chr{y},xs,ys,E.char_true(Chr{x},Chr{y},Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(x,y),EQ{},e)),ih(h))
    case LT{}:
      Empty.absurd({SCon{Chr{x},xs} == SCon{Chr{y},ys} : String},P.ft(Equal.trans(Bool,False{},Cmp.is_eq(String.order.go(xs,ys,LT{})),True{},
        Equal.sym(Bool,Cmp.is_eq(String.order.go(xs,ys,LT{})),False{},non_eq_go(xs,ys,LT{},{==})),h)))
    case GT{}:
      Empty.absurd({SCon{Chr{x},xs} == SCon{Chr{y},ys} : String},P.ft(Equal.trans(Bool,False{},Cmp.is_eq(String.order.go(xs,ys,GT{})),True{},
        Equal.sym(Bool,Cmp.is_eq(String.order.go(xs,ys,GT{})),False{},non_eq_go(xs,ys,GT{},{==})),h)))

def string_true(+a: String,+b: String,h: {String.eq(a,b) == True{} : Bool}) -> {a == b : String}:
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{+y,+ys}: Empty.absurd({SNil{} == SCon{y,ys} : String},P.ft(h))
    case SCon{+x,+xs} SNil{}: Empty.absurd({SCon{x,xs} == SNil{} : String},P.ft(h))
    case SCon{Chr{+x},+xs} SCon{Chr{+y},+ys}: char_step(U32.cmp(x,y),x,y,xs,ys,{==},h,p => string_true(xs,ys,p))

def align_insert(ls: List<&2,String>) -> R.Aligned(T.walk.ins(String,ls)):
  match ls:
    case Nil{}: Unit{}
    case Con{_,t}: align_insert(t)

def align_rest(a: List<&2,String>,b: List<&2,String>) -> R.Aligned(T.walk.rest(String,a,b)):
  match a:
    case Nil{}: align_insert(b)
    case Con{_,t}: align_rest(t,b)

def and_head(b: Bool,c: Bool,e: {Bool.and(b,c) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case False{}: e
    case True{}: {==}

def and_tail(b: Bool,c: Bool,e: {Bool.and(b,c) == True{} : Bool}) -> {c == True{} : Bool}:
  match b:
    case False{}: Empty.absurd({c == True{} : Bool},P.ft(e))
    case True{}: e

def paired_aligned(ms: List<&2,T.Move>,+a: List<&2,String>,+b: List<&2,String>,h: {T.paired(~String,~String.eq,ms,a,b) == True{} : Bool}) ->
  R.Aligned(T.walk(String,ms,a,b)):
  match ms a b:
    case Nil{} _ _: align_rest(a,b)
    case Con{T.MSame{},+t} Con{+x,+xs} Con{+y,+ys}:
      +h = h
      +eq = String.eq(x,y)
      +r = T.paired(~String,~String.eq,t,xs,ys)
      (string_true(x,y,and_head(eq,r,h)),paired_aligned(t,xs,ys,and_tail(eq,r,h)))
    case Con{T.MDel{},t} Con{_,xs} _: paired_aligned(t,xs,b,h)
    case Con{T.MIns{},t} _ Con{_,ys}: paired_aligned(t,a,ys,h)
    case Con{T.MSame{},t} Nil{} _: paired_aligned(t,Nil{},b,h)
    case Con{T.MSame{},t} Con{x,xs} Nil{}: paired_aligned(t,x <> xs,Nil{},h)
    case Con{T.MDel{},t} Nil{} _: paired_aligned(t,Nil{},b,h)
    case Con{T.MIns{},t} _ Nil{}: paired_aligned(t,a,Nil{},h)

def exact_emit_paired(~A: Data,~eq: A -> A -> Bool,ok: Bool,+x: A,+y: A,+a: List<&2,A>,+b: List<&2,A>,+ms: List<&2,T.Move>,
  e: {eq(x,y) == ok : Bool},h: {T.paired(~A,~eq,ms,a,b) == True{} : Bool}) ->
  {T.paired(~A,~eq,T.exact_pairs.emit(ok,ms),x <> a,y <> b) == True{} : Bool}:
  match ok:
    case True{}:
      %Equal.sym(Bool,eq(x,y),True{},e) : {Bool.and(_,T.paired(~A,~eq,ms,a,b)) == True{} : Bool}
      h
    case False{}: h

def exact_pairs_paired(~A: Data,~eq: A -> A -> Bool,ms: List<&2,T.Move>,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,T.exact_pairs(~A,~eq,ms,a,b),a,b) == True{} : Bool}:
  match ms a b:
    case Nil{} _ _: {==}
    case Con{T.MSame{},+t} Con{+x,+xs} Con{+y,+ys}:
      exact_emit_paired(~A,~eq,eq(x,y),x,y,xs,ys,T.exact_pairs(~A,~eq,t,xs,ys),{==},exact_pairs_paired(~A,~eq,t,xs,ys))
    case Con{T.MDel{},+t} Con{_,xs} _: exact_pairs_paired(~A,~eq,t,xs,b)
    case Con{T.MIns{},+t} _ Con{_,ys}: exact_pairs_paired(~A,~eq,t,a,ys)
    case Con{T.MSame{},t} Nil{} _: exact_pairs_paired(~A,~eq,t,Nil{},b)
    case Con{T.MSame{},t} Con{x,xs} Nil{}: exact_pairs_paired(~A,~eq,t,x <> xs,Nil{})
    case Con{T.MDel{},t} Nil{} _: exact_pairs_paired(~A,~eq,t,Nil{},b)
    case Con{T.MIns{},t} _ Nil{}: exact_pairs_paired(~A,~eq,t,a,Nil{})

def pick_paired(~A: Data,~eq: A -> A -> Bool,ok: Bool,+ms: List<&2,T.Move>,+a: List<&2,A>,+b: List<&2,A>,
  e: {T.paired(~A,~eq,ms,a,b) == ok : Bool}) ->
  {T.paired(~A,~eq,T.moves_by.pick(~A,~eq,ok,ms,a,b),a,b) == True{} : Bool}:
  match ok:
    case True{}: e
    case False{}: exact_pairs_paired(~A,~eq,T.moves(~A,~eq,a,b),a,b)

def moves_by_paired(~A: Data,~eq: A -> A -> Bool,~key: A -> U32,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,T.moves_by(~A,~eq,~key,a,b),a,b) == True{} : Bool}:
  +ms = T.moves(~U32,~U32.is_eq,T.keys(~A,~key,a),T.keys(~A,~key,b))
  pick_paired(~A,~eq,T.paired(~A,~eq,ms,a,b),ms,a,b,{==})

def diff_lines_aligned(+a: String,+b: String) -> R.Aligned(T.diff_lines(a,b)):
  +xs = T.lines(a)
  +ys = T.lines(b)
  paired_aligned(T.moves_by(~String,~String.eq,~T.fnv,xs,ys),xs,ys,moves_by_paired(~String,~String.eq,~T.fnv,xs,ys))
