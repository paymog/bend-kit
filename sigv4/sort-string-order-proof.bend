import Base
import ../collections/order.bend as Order
import ../collections/LAWS.bend as Col
import ../collections/PROOF.bend as ColProof
import ./ordered-merge-proof.bend as O
import bend-kit-collections@0.1.6.0/order.bend as Hub

def order_finish(a: String, b: String, c: Cmp) -> {String.order.go(a,b,c) == Order.string.fin(c,String.order(a,b)) : Cmp}:
  match a b c:
    case _ _ EQ{}:
      {==}
    case SNil{} SNil{} LT{}:
      {==}
    case SNil{} SCon{h,t} LT{}:
      {==}
    case SCon{Chr{h},t} SNil{} LT{}:
      {==}
    case SCon{Chr{h},t} SCon{Chr{i},u} LT{}:
      {==}
    case SNil{} SNil{} GT{}:
      {==}
    case SNil{} SCon{h,t} GT{}:
      {==}
    case SCon{Chr{h},t} SNil{} GT{}:
      {==}
    case SCon{Chr{h},t} SCon{Chr{i},u} GT{}:
      {==}

def base_eq(+a: String, +b: String) -> {String.order(a,b) == Order.string(a,b) : Cmp}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{h,t}:
      {==}
    case SCon{Chr{h},t} SNil{}:
      {==}
    case SCon{Chr{+x},+u} SCon{Chr{+y},+v}:
      +c = U32.cmp(x,y)
      Equal.trans(Cmp,String.order.go(u,v,c),Order.string.fin(c,String.order(u,v)),Order.string.fin(c,Order.string(u,v)),
        order_finish(u,v,c),Equal.cong(Cmp,Cmp,tail => Order.string.fin(c,tail),String.order(u,v),Order.string(u,v),base_eq(u,v)))

def le_refl(+a: String) -> {String.is_le(a,a) == True{} : Bool}:
  %Equal.sym(Cmp,String.order(a,a),EQ{},Equal.trans(Cmp,String.order(a,a),Order.string(a,a),EQ{},base_eq(a,a),Col.order_string_refl(a))) :
    {Cmp.is_le(_) == True{} : Bool}
  {==}

def cmp_right(c: Cmp, h: {Cmp.is_le(c) == False{} : Bool}) -> {Cmp.is_le(Col.flip(c)) == True{} : Bool}:
  match c:
    case GT{}:
      {==}
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({False{} == True{} : Bool},O.false_true(Equal.sym(Bool,True{},False{},h)))

def ord_flip(+a: String, +b: String, h: {Cmp.is_le(Order.string(a,b)) == False{} : Bool}) ->
    {Cmp.is_le(Order.string(b,a)) == True{} : Bool}:
  %Equal.sym(Cmp,Order.string(b,a),Col.flip(Order.string(a,b)),Col.order_string_flip(a,b)) : {Cmp.is_le(_) == True{} : Bool}
  cmp_right(Order.string(a,b),h)

def le_flip(+a: String, +b: String, h: {String.is_le(a,b) == False{} : Bool}) -> {String.is_le(b,a) == True{} : Bool}:
  %Equal.sym(Cmp,String.order(b,a),Order.string(b,a),base_eq(b,a)) : {Cmp.is_le(_) == True{} : Bool}
  ord_flip(a,b,(%base_eq(a,b) : {Cmp.is_le(_) == False{} : Bool}; h))

def trans_case(c1: Cmp, c2: Cmp, +a: String, +b: String, +c: String,
    h1: {Cmp.is_le(c1) == True{} : Bool}, h2: {Cmp.is_le(c2) == True{} : Bool},
    e1: {Order.string(a,b) == c1 : Cmp}, e2: {Order.string(b,c) == c2 : Cmp}) ->
    {Cmp.is_le(Order.string(a,c)) == True{} : Bool}:
  match c1 c2:
    case GT{} _:
      Empty.absurd({Cmp.is_le(Order.string(a,c)) == True{} : Bool},O.false_true(h1))
    case _ GT{}:
      Empty.absurd({Cmp.is_le(Order.string(a,c)) == True{} : Bool},O.false_true(h2))
    case EQ{} _:
      %Equal.sym(String,a,b,Col.order_string_eq(a,b,e1)) : {Cmp.is_le(Order.string(_,c)) == True{} : Bool}
      %Equal.sym(Cmp,Order.string(b,c),c2,e2) : {Cmp.is_le(_) == True{} : Bool}
      h2
    case LT{} EQ{}:
      %Col.order_string_eq(b,c,e2) : {Cmp.is_le(Order.string(a,_)) == True{} : Bool}
      %Equal.sym(Cmp,Order.string(a,b),LT{},e1) : {Cmp.is_le(_) == True{} : Bool}
      h1
    case LT{} LT{}:
      %Equal.sym(Cmp,Order.string(a,c),LT{},Col.order_string_trans(a,b,c,e1,e2)) : {Cmp.is_le(_) == True{} : Bool}
      {==}

def ord_le_trans(+a: String, +b: String, +c: String, h1: {Cmp.is_le(Order.string(a,b)) == True{} : Bool}, h2: {Cmp.is_le(Order.string(b,c)) == True{} : Bool}) ->
    {Cmp.is_le(Order.string(a,c)) == True{} : Bool}:
  trans_case(Order.string(a,b),Order.string(b,c),a,b,c,h1,h2,{==},{==})

def le_trans(+a: String, +b: String, +c: String, h1: {String.is_le(a,b) == True{} : Bool}, h2: {String.is_le(b,c) == True{} : Bool}) ->
    {String.is_le(a,c) == True{} : Bool}:
  %Equal.sym(Cmp,String.order(a,c),Order.string(a,c),base_eq(a,c)) : {Cmp.is_le(_) == True{} : Bool}
  ord_le_trans(a,b,c,(%base_eq(a,b) : {Cmp.is_le(_) == True{} : Bool}; h1),(%base_eq(b,c) : {Cmp.is_le(_) == True{} : Bool}; h2))

def both_eq.step(c: Cmp, +a: String, +b: String, e: {Order.string(a,b) == c : Cmp}, h: {Cmp.is_le(c) == True{} : Bool},
    r: {Cmp.is_le(Col.flip(c)) == True{} : Bool}) -> {a == b : String}:
  match c:
    case LT{}:
      Empty.absurd({a == b : String},O.false_true(r))
    case GT{}:
      Empty.absurd({a == b : String},O.false_true(h))
    case EQ{}:
      Col.order_string_eq(a,b,e)

def ord_both_eq(+a: String, +b: String, ab: {Cmp.is_le(Order.string(a,b)) == True{} : Bool},
    ba: {Cmp.is_le(Order.string(b,a)) == True{} : Bool}) -> {a == b : String}:
  both_eq.step(Order.string(a,b),a,b,{==},ab,(%Col.order_string_flip(a,b) : {Cmp.is_le(_) == True{} : Bool}; ba))

def le_both_eq(+a: String, +b: String, ab: {String.is_le(a,b) == True{} : Bool}, ba: {String.is_le(b,a) == True{} : Bool}) -> {a == b : String}:
  ord_both_eq(a,b,(%base_eq(a,b) : {Cmp.is_le(_) == True{} : Bool}; ab),(%base_eq(b,a) : {Cmp.is_le(_) == True{} : Bool}; ba))

def hub_finish(c: Cmp, +r: Cmp) -> {Hub.string.fin(c,r) == Order.string.fin(c,r) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def hub_eq(+a: String, +b: String) -> {Hub.string(a,b) == Order.string(a,b) : Cmp}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{h,t}:
      {==}
    case SCon{h,t} SNil{}:
      {==}
    case SCon{Chr{+x},+u} SCon{Chr{+y},+v}:
      +c = U32.cmp(x,y)
      Equal.trans(Cmp,Hub.string.fin(c,Hub.string(u,v)),Order.string.fin(c,Hub.string(u,v)),Order.string.fin(c,Order.string(u,v)),
        hub_finish(c,Hub.string(u,v)),Equal.cong(Cmp,Cmp,r => Order.string.fin(c,r),Hub.string(u,v),Order.string(u,v),hub_eq(u,v)))
