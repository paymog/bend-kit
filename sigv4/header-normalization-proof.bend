import Base
import ./pure.bend as P
import ./rearrangement.bend as R
import ./rearrangement-proof.bend as RP
import ./sort-canonical-order-proof.bend as C
import ./sort-string-order-proof.bend as SO
import ./sort-unique-proof.bend as U
import ./wire-field-proof.bend as W
import ./sort-rearrangement-proof.bend as SR
import ./ordered-merge-proof.bend as O
import ../collections/order.bend as Order
import ../collections/LAWS.bend as Col
import ../collections/PROOF.bend as ColProof

def Field() -> Data:
  R.Field()

def Fields() -> Data:
  List<&2,Field()>

def field(x: Field()) -> Field():
  (name,value) = x
  (String.to_lower(name),P.squash(String.trim(value),False{}))

def parsed(x: Field()) -> Maybe<&2,Field()>:
  Some{field(x)}

def parse_eq(xs: Fields()) -> {P.hdrs.low(xs) == W.map_parsed(Field(),Field(),parsed,xs) : Fields()}:
  match xs:
    case Nil{}:
      {==}
    case Con{(+name,+value),+t}:
      Equal.cong(Fields(),Fields(),r => field((name,value)) <> r,P.hdrs.low(t),W.map_parsed(Field(),Field(),parsed,t),parse_eq(t))

def kept(k: Field(), x: Field()) -> List<&2,Field()>:
  W.pick(Field(),P.name.le,k,parsed(x))

def field_spelling(+x: Field(), +y: Field(), same: R.HeaderSpelling(x,y)) -> {field(x) == field(y) : Field()}:
  (+xn,+xv) = x
  (+yn,+yv) = y
  (name,value) = same
  %name : {field((xn,xv)) == (_,P.squash(String.trim(yv),False{})) : Field()}
  %value : {field((xn,xv)) == (String.to_lower(xn),P.squash(String.trim(_),False{})) : Field()}
  {==}

def spelling(+k: Field(), +x: Field(), +y: Field(), same: R.HeaderSpelling(x,y)) -> {kept(k,x) == kept(k,y) : Fields()}:
  Equal.cong(Field(),Fields(),h => W.pick(Field(),P.name.le,k,Some{h}),field(x),field(y),field_spelling(x,y,same))

def same_name(+k: Field(), +h: Field(), +e: {U.key(Field(),P.name.le,k,h) == True{} : Bool}) -> {C.name(k) == C.name(h) : String}:
  (+kn,kv) = k
  (+hn,hv) = h
  SO.le_both_eq(kn,hn,U.and_left(String.is_le(kn,hn),String.is_le(hn,kn),e),U.and_right(String.is_le(kn,hn),String.is_le(hn,kn),e))

def cmp_eq(+a: String, +b: String, e: {a == b : String}) -> {Cmp.is_eq(String.order(a,b)) == True{} : Bool}:
  %e : {Cmp.is_eq(String.order(a,_)) == True{} : Bool}
  %Equal.sym(Cmp,String.order(a,a),Order.string(a,a),SO.base_eq(a,a)) : {Cmp.is_eq(_) == True{} : Bool}
  %Equal.sym(Cmp,Order.string(a,a),EQ{},Col.order_string_refl(a)) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def lower_name_eq(+k: Field(), +h: Field(), e: {U.key(Field(),P.name.le,k,field(h)) == True{} : Bool}) ->
    {C.name(k) == R.lower_name(h) : String}:
  (+n,+v) = h
  same_name(k,field((n,v)),e)

def disjoint(+k: Field(), +a: Field(), +b: Field(), h: R.HeaderAcross(a,b),
    r: {U.key(Field(),P.name.le,k,field(a)) == True{} : Bool}, s: {U.key(Field(),P.name.le,k,field(b)) == True{} : Bool}) -> Empty:
  +ka = C.name(k)
  +ha = R.lower_name(a)
  +hb = R.lower_name(b)
  +e = Equal.trans(String,ha,ka,hb,Equal.sym(String,ka,ha,lower_name_eq(k,a,r)),lower_name_eq(k,b,s))
  O.false_true(Equal.trans(Bool,False{},Cmp.is_eq(String.order(ha,hb)),True{},Equal.sym(Bool,Cmp.is_eq(String.order(ha,hb)),False{},h),cmp_eq(ha,hb,e)))

def kept_pair(+k: Field(), +a: Field(), +b: Field(), +x: Field(), +y: Field(), h: R.HeaderAcross(a,b),
    px: +Sigma<{U.key(Field(),P.name.le,k,field(a)) == True{} : Bool}, _ => {field(a) == x : Field()}>,
    py: +Sigma<{U.key(Field(),P.name.le,k,field(b)) == True{} : Bool}, _ => {field(b) == y : Field()}>) -> {x == y : Field()}:
  (r, rx) = px
  (s, sy) = py
  Empty.absurd({x == y : Field()},disjoint(k,a,b,h,r,s))

def commute(+k: Field(), +a: Field(), +b: Field(), +t: Fields(), h: R.HeaderAcross(a,b)) ->
    {List.append(&2,Field(),kept(k,a),List.append(&2,Field(),kept(k,b),t)) ==
      List.append(&2,Field(),kept(k,b),List.append(&2,Field(),kept(k,a),t)) : Fields()}:
  +pa = W.step(Field(),P.name.le,k,parsed(a))
  +pb = W.step(Field(),P.name.le,k,parsed(b))
  W.commute_lists(Field(),pa,pb,t,(+x => +y => ex => ey => kept_pair(k,a,b,x,y,h,
    W.piece_some(Field(),U.key(Field(),P.name.le,k,field(a)),field(a),x,ex),
    W.piece_some(Field(),U.key(Field(),P.name.le,k,field(b)),field(b),y,ey))))

def projected(+k: Field(), +xs: Fields()) -> {U.Sel(Field(),P.name.le,k,P.hdrs.low(xs)) == RP.observe(Field(),Field(),Field(),kept,k,xs) : Fields()}:
  %Equal.sym(Fields(),P.hdrs.low(xs),W.map_parsed(Field(),Field(),parsed,xs),parse_eq(xs)) :
    {U.Sel(Field(),P.name.le,k,_) == RP.observe(Field(),Field(),Field(),kept,k,xs) : Fields()}
  W.select_parsed(Field(),Field(),parsed,P.name.le,k,xs)

def project_eq(+change: R.Change, +a: Fields(), +b: Fields(), r: R.Rearrange(Field(),R.HeaderSpelling,R.HeaderAcross,change,a,b), +k: Field()) ->
    {U.Sel(Field(),P.name.le,k,P.hdrs.low(a)) == U.Sel(Field(),P.name.le,k,P.hdrs.low(b)) : Fields()}:
  +pa = RP.observe(Field(),Field(),Field(),kept,k,a)
  +pb = RP.observe(Field(),Field(),Field(),kept,k,b)
  %Equal.sym(Fields(),U.Sel(Field(),P.name.le,k,P.hdrs.low(a)),pa,projected(k,a)) : {_ == U.Sel(Field(),P.name.le,k,P.hdrs.low(b)) : Fields()}
  %Equal.sym(Fields(),U.Sel(Field(),P.name.le,k,P.hdrs.low(b)),pb,projected(k,b)) : {pa == _ : Fields()}
  RP.preserved(Field(),Field(),Field(),R.HeaderSpelling,R.HeaderAcross,kept,(key => x => y => eq => spelling(key,x,y,eq)),
    (key => x => y => t => allowed => commute(key,x,y,t,allowed)),change,k,a,b,r)

def headers(+change: R.Change, +a: Fields(), +b: Fields(), r: R.Rearrange(Field(),R.HeaderSpelling,R.HeaderAcross,change,a,b)) ->
    {P.headers(a) == P.headers(b) : Fields()}:
  Equal.cong(Fields(),Fields(),xs => P.grp(xs,Nil{}),List.sort(Field(),P.name.le,P.hdrs.low(a)),List.sort(Field(),P.name.le,P.hdrs.low(b)),
    SR.sort_eq(Field(),Field(),P.name.le,R.HeaderSpelling,R.HeaderAcross,P.hdrs.low,C.h_refl,C.h_flip,C.h_trans,
      (s => x => y => proof => k => project_eq(s,x,y,proof,k)),change,a,b,r))
