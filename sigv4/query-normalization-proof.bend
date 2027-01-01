import Base
import ./pure.bend as P
import ./rearrangement.bend as R
import ./rearrangement-proof.bend as RP
import ./sort-canonical-order-proof.bend as C
import ./sort-unique-proof.bend as U
import ./wire-field-proof.bend as W
import ./sort-rearrangement-proof.bend as SR

def Field() -> Data:
  R.Field()

def Fields() -> Data:
  List<&2,Field()>

def Segments() -> Data:
  List<&2,String>

def parse_part(empty: Bool, s: String) -> Maybe<&2,Field()>:
  match empty:
    case True{}:
      None{}
    case False{}:
      Some{P.pair(String.split(s,'='))}

def parsed(s: String) -> Maybe<&2,Field()>:
  +h = s
  parse_part(String.is_empty(h),h)

def parse_step(empty: Bool, +s: String, +rest: Fields()) -> {P.pairs.if(empty,s,rest) == W.emit(Field(),parse_part(empty,s),rest) : Fields()}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def parse_eq(xs: Segments()) -> {P.pairs(xs) == W.map_parsed(String,Field(),parsed,xs) : Fields()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x,+t}:
      +mt = W.map_parsed(String,Field(),parsed,t)
      %Equal.sym(Fields(),P.pairs(t),mt,parse_eq(t)) : {P.pairs.if(String.is_empty(x),x,_) == W.emit(Field(),parsed(x),mt) : Fields()}
      parse_step(String.is_empty(x),x,mt)

def kept(k: Field(), s: String) -> Fields():
  W.pick(Field(),P.pair.le,k,parsed(s))

def same_key(+k: Field(), +x: Field(), +h: {U.key(Field(),P.pair.le,k,x) == True{} : Bool}) -> {k == x : Field()}:
  C.q_same(k,x,U.and_left(P.pair.le(k,x),P.pair.le(x,k),h),U.and_right(P.pair.le(k,x),P.pair.le(x,k),h))

def kept_pair(+k: Field(), +a: String, +b: String, +x: Field(), +y: Field(),
    h: {W.step(Field(),P.pair.le,k,parsed(a)) == Some{x} : Maybe<&2,Field()>},
    i: {W.step(Field(),P.pair.le,k,parsed(b)) == Some{y} : Maybe<&2,Field()>}) -> {x == y : Field()}:
  Equal.trans(Field(),x,k,y,Equal.sym(Field(),k,x,same_key(k,x,W.kept(Field(),P.pair.le,k,parsed(a),x,h))),same_key(k,y,W.kept(Field(),P.pair.le,k,parsed(b),y,i)))

def commute(+k: Field(), +a: String, +b: String, +t: Fields()) ->
    {List.append(&2,Field(),kept(k,a),List.append(&2,Field(),kept(k,b),t)) ==
      List.append(&2,Field(),kept(k,b),List.append(&2,Field(),kept(k,a),t)) : Fields()}:
  W.commute_lists(Field(),W.step(Field(),P.pair.le,k,parsed(a)),W.step(Field(),P.pair.le,k,parsed(b)),t,
    (+x => +y => h => i => kept_pair(k,a,b,x,y,h,i)))

def projected(+k: Field(), +xs: Segments()) -> {U.Sel(Field(),P.pair.le,k,P.pairs(xs)) == RP.observe(Field(),String,Field(),kept,k,xs) : Fields()}:
  %Equal.sym(Fields(),P.pairs(xs),W.map_parsed(String,Field(),parsed,xs),parse_eq(xs)) :
    {U.Sel(Field(),P.pair.le,k,_) == RP.observe(Field(),String,Field(),kept,k,xs) : Fields()}
  W.select_parsed(String,Field(),parsed,P.pair.le,k,xs)

def project_eq(+change: R.Change, +a: Segments(), +b: Segments(), r: R.Rearrange(String,R.QuerySpelling,R.QueryAcross,change,a,b), +k: Field()) ->
    {U.Sel(Field(),P.pair.le,k,P.pairs(a)) == U.Sel(Field(),P.pair.le,k,P.pairs(b)) : Fields()}:
  +pa = RP.observe(Field(),String,Field(),kept,k,a)
  %Equal.sym(Fields(),U.Sel(Field(),P.pair.le,k,P.pairs(a)),pa,projected(k,a)) : {_ == U.Sel(Field(),P.pair.le,k,P.pairs(b)) : Fields()}
  %Equal.sym(Fields(),U.Sel(Field(),P.pair.le,k,P.pairs(b)),RP.observe(Field(),String,Field(),kept,k,b),projected(k,b)) : {pa == _ : Fields()}
  RP.preserved(Field(),String,Field(),R.QuerySpelling,R.QueryAcross,kept,(key => x => y => eq => Equal.cong(String,Fields(),s => kept(key,s),x,y,eq)),
    (key => x => y => t => allowed => commute(key,x,y,t)),change,k,a,b,r)

def query(+change: R.Change, +a: String, +b: String, r: R.Rearrange(String,R.QuerySpelling,R.QueryAcross,change,String.split(a,'&'),String.split(b,'&'))) ->
    {P.query(a) == P.query(b) : String}:
  +as = String.split(a,'&')
  +bs = String.split(b,'&')
  Equal.cong(Fields(),String,xs => String.join(P.pairs.show(xs),"&"),List.sort(Field(),P.pair.le,P.pairs(as)),List.sort(Field(),P.pair.le,P.pairs(bs)),
    SR.sort_eq(String,Field(),P.pair.le,R.QuerySpelling,R.QueryAcross,P.pairs,C.q_refl,C.q_flip,C.q_trans,
      (s => x => y => proof => k => project_eq(s,x,y,proof,k)),change,as,bs,r))
