import Base
import ./pure.bend as P
import ./sort-string-order-proof.bend as SO
import ./ordered-merge-proof.bend as O
import ../collections/order.bend as Order
import ../collections/LAWS.bend as Col
import ../collections/PROOF.bend as ColProof
import bend-kit-collections@0.1.6.0/order.bend as Hub

def Field() -> Data:
  +Sigma<String, _ => String>

def name(a: Field()) -> String:
  (n,v) = a
  n

def h_refl(a: Field()) -> {P.name.le(a,a) == True{} : Bool}:
  (+n,v) = a
  SO.le_refl(n)

def h_flip(a: Field(), b: Field(), e: {P.name.le(a,b) == False{} : Bool}) -> {P.name.le(b,a) == True{} : Bool}:
  (+x,u) = a
  (+y,v) = b
  SO.le_flip(x,y,e)

def h_trans(a: Field(), b: Field(), c: Field(), e: {P.name.le(a,b) == True{} : Bool}, f: {P.name.le(b,c) == True{} : Bool}) -> {P.name.le(a,c) == True{} : Bool}:
  (+x,u) = a
  (+y,v) = b
  (+z,w) = c
  SO.le_trans(x,y,z,e,f)

def q_local(+a: Field(), +b: Field()) -> Bool:
  (x,u) = a
  (y,v) = b
  P.pair.le.of(Order.string(x,y),u,v)

def q_eq(+a: Field(), +b: Field()) -> {P.pair.le(a,b) == q_local(a,b) : Bool}:
  (+x,u) = a
  (+y,v) = b
  Equal.cong(Cmp,Bool,t => P.pair.le.of(t,u,v),Hub.string(x,y),Order.string(x,y),SO.hub_eq(x,y))

def q_refl_local(a: Field()) -> {q_local(a,a) == True{} : Bool}:
  (+x,+u) = a
  %Equal.sym(Cmp,Order.string(x,x),EQ{},Col.order_string_refl(x)) : {P.pair.le.of(_,u,u) == True{} : Bool}
  SO.le_refl(u)

def q_refl(a: Field()) -> {P.pair.le(a,a) == True{} : Bool}:
  +p = a
  %Equal.sym(Bool,P.pair.le(p,p),q_local(p,p),q_eq(p,p)) : {_ == True{} : Bool}
  q_refl_local(p)

def q_flip_step(c: Cmp, +u: String, +v: String, h: {P.pair.le.of(c,u,v) == False{} : Bool}) -> {P.pair.le.of(Col.flip(c),v,u) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool},O.false_true(Equal.sym(Bool,True{},False{},h)))
    case EQ{}:
      SO.le_flip(u,v,h)
    case GT{}:
      {==}

def q_flip_local(+a: Field(), +b: Field(), h: {q_local(a,b) == False{} : Bool}) -> {q_local(b,a) == True{} : Bool}:
  (+x,+u) = a
  (+y,+v) = b
  %Equal.sym(Cmp,Order.string(y,x),Col.flip(Order.string(x,y)),Col.order_string_flip(x,y)) : {P.pair.le.of(_,v,u) == True{} : Bool}
  q_flip_step(Order.string(x,y),u,v,h)

def q_flip(a: Field(), b: Field(), h: {P.pair.le(a,b) == False{} : Bool}) -> {P.pair.le(b,a) == True{} : Bool}:
  +p = a
  +q = b
  %Equal.sym(Bool,P.pair.le(q,p),q_local(q,p),q_eq(q,p)) : {_ == True{} : Bool}
  q_flip_local(p,q,(%q_eq(p,q) : {_ == False{} : Bool}; h))

def q_trans_step(c1: Cmp, c2: Cmp, +x: String, +y: String, +z: String, +u: String, +v: String, +w: String,
    e1: {Order.string(x,y) == c1 : Cmp}, e2: {Order.string(y,z) == c2 : Cmp},
    h1: {P.pair.le.of(c1,u,v) == True{} : Bool}, h2: {P.pair.le.of(c2,v,w) == True{} : Bool}) ->
    {P.pair.le.of(Order.string(x,z),u,w) == True{} : Bool}:
  match c1 c2:
    case GT{} _:
      Empty.absurd({P.pair.le.of(Order.string(x,z),u,w) == True{} : Bool},O.false_true(h1))
    case _ GT{}:
      Empty.absurd({P.pair.le.of(Order.string(x,z),u,w) == True{} : Bool},O.false_true(h2))
    case LT{} LT{}:
      %Equal.sym(Cmp,Order.string(x,z),LT{},Col.order_string_trans(x,y,z,e1,e2)) : {P.pair.le.of(_,u,w) == True{} : Bool}
      {==}
    case LT{} EQ{}:
      %Col.order_string_eq(y,z,e2) : {P.pair.le.of(Order.string(x,_),u,w) == True{} : Bool}
      %Equal.sym(Cmp,Order.string(x,y),LT{},e1) : {P.pair.le.of(_,u,w) == True{} : Bool}
      {==}
    case EQ{} LT{}:
      %Equal.sym(String,x,y,Col.order_string_eq(x,y,e1)) : {P.pair.le.of(Order.string(_,z),u,w) == True{} : Bool}
      %Equal.sym(Cmp,Order.string(y,z),LT{},e2) : {P.pair.le.of(_,u,w) == True{} : Bool}
      {==}
    case EQ{} EQ{}:
      %Equal.sym(String,x,y,Col.order_string_eq(x,y,e1)) : {P.pair.le.of(Order.string(_,z),u,w) == True{} : Bool}
      %Equal.sym(Cmp,Order.string(y,z),EQ{},e2) : {P.pair.le.of(_,u,w) == True{} : Bool}
      SO.le_trans(u,v,w,h1,h2)

def q_trans_local(+a: Field(), +b: Field(), +c: Field(), h: {q_local(a,b) == True{} : Bool}, i: {q_local(b,c) == True{} : Bool}) ->
    {q_local(a,c) == True{} : Bool}:
  (+x,+u) = a
  (+y,+v) = b
  (+z,+w) = c
  q_trans_step(Order.string(x,y),Order.string(y,z),x,y,z,u,v,w,{==},{==},h,i)

def q_trans(a: Field(), b: Field(), c: Field(), h: {P.pair.le(a,b) == True{} : Bool}, i: {P.pair.le(b,c) == True{} : Bool}) ->
    {P.pair.le(a,c) == True{} : Bool}:
  +p = a
  +q = b
  +r = c
  %Equal.sym(Bool,P.pair.le(p,r),q_local(p,r),q_eq(p,r)) : {_ == True{} : Bool}
  q_trans_local(p,q,r,(%q_eq(p,q) : {_ == True{} : Bool}; h),(%q_eq(q,r) : {_ == True{} : Bool}; i))

def q_same_step(c: Cmp, +x: String, +y: String, +u: String, +v: String, cmp: {Order.string(x,y) == c : Cmp},
    h: {P.pair.le.of(c,u,v) == True{} : Bool}, i: {P.pair.le.of(Col.flip(c),v,u) == True{} : Bool}) -> {(x,u) == (y,v) : Field()}:
  match c:
    case LT{}:
      Empty.absurd({(x,u) == (y,v) : Field()},O.false_true(i))
    case GT{}:
      Empty.absurd({(x,u) == (y,v) : Field()},O.false_true(h))
    case EQ{}:
      %Col.order_string_eq(x,y,cmp) : {(x,u) == (_,v) : Field()}
      Equal.cong(String,Field(),k => (x,k),u,v,SO.le_both_eq(u,v,h,i))

def q_same_local(+a: Field(), +b: Field(), h: {q_local(a,b) == True{} : Bool}, i: {q_local(b,a) == True{} : Bool}) -> {a == b : Field()}:
  (+x,+u) = a
  (+y,+v) = b
  q_same_step(Order.string(x,y),x,y,u,v,{==},h,(%Col.order_string_flip(x,y) : {P.pair.le.of(_,v,u) == True{} : Bool}; i))

def q_same(+a: Field(), +b: Field(), h: {P.pair.le(a,b) == True{} : Bool}, i: {P.pair.le(b,a) == True{} : Bool}) -> {a == b : Field()}:
  q_same_local(a,b,(%q_eq(a,b) : {_ == True{} : Bool}; h),(%q_eq(b,a) : {_ == True{} : Bool}; i))
