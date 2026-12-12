import Base
import ./pure.bend as D
import ./query-pack-proof.bend as Wire
import ./name-shape-proof.bend as S
import ../bytes/append-proof.bend as P
import ../netip/show-string-proof.bend as Str
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def part(+label: String, +rest: String) ->
  {D.query.read.label(String.length(label), label ++ rest) == Some{D.QuestionPart{label,rest}} : Maybe<&2,D.QuestionPart>}:
  match label:
    case SNil{}: {==}
    case SCon{+h,+t}:
      Equal.cong(Maybe<&2,D.QuestionPart>, Maybe<&2,D.QuestionPart>, m => D.query.read.cons(h,m), D.query.read.label(String.length(t),t ++ rest), Some{D.QuestionPart{t,rest}}, part(t,rest))

def label.step(+fuel: Nat, +l: String, +rest: String, h: S.Label(l)) ->
  {D.query.read.labels(1n+fuel,SCon{Chr{U32.from_nat(String.length(l))},l ++ rest}) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}:
  (pos, +bound, ascii) = h
  +w = String.length(l)
  +v = U32.from_nat(w)
  -k : String -> Maybe<&2,List<&2,String>> = t => D.query.read.labels(fuel,t)
  %Equal.sym(Bool,U32.is_eq(v,0),False{},S.label.zero(w,bound,pos)) : {D.query.read.width(v,l ++ rest,_,U32.is_le(v,63),k) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Bool,U32.is_le(v,63),True{},S.label.width(w,bound)) : {D.query.read.width(v,l ++ rest,False{},_,k) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Nat,U32.to_nat(v),w,S.width.nat(w,bound)) : {D.query.read.part(D.query.read.label(_,l ++ rest),k) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Maybe<&2,D.QuestionPart>,D.query.read.label(w,l ++ rest),Some{D.QuestionPart{l,rest}},part(l,rest)) :
    {D.query.read.part(_,k) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Bool,D.label.ascii(l),True{},ascii) : {D.query.read.ascii(l,rest,_,k) == D.query.read.push(l,D.query.read.labels(fuel,rest)) : Maybe<&2,List<&2,String>>}
  {==}

def decode.labels(fuel: Nat, +xs: List<&2,String>, h: S.Labels(xs), room: N.lt(S.twice(xs),Nat.double(fuel))) ->
  {D.query.read.labels(fuel,Wire.fields(xs,D.query.tail())) == Some{xs} : Maybe<&2,List<&2,String>>}:
  match fuel xs:
    case 0n t:
      Empty.absurd({D.query.read.labels(0n,Wire.fields(t,D.query.tail())) == Some{t} : Maybe<&2,List<&2,String>>}, N.lt_zero(S.twice(t))(room))
    case 1n+ +p Nil{}: {==}
    case 1n+ +p Con{+l,+t}:
      (one, rest) = h
      +tail = Wire.fields(t,D.query.tail())
      Equal.trans(Maybe<&2,List<&2,String>>, D.query.read.labels(1n+p,Wire.fields(Con{l,t},D.query.tail())), D.query.read.push(l,D.query.read.labels(p,tail)), Some{Con{l,t}},
        label.step(p,l,tail,one), Equal.cong(Maybe<&2,List<&2,String>>,Maybe<&2,List<&2,String>>,m => D.query.read.push(l,m), D.query.read.labels(p,tail), Some{t}, decode.labels(p,t,rest,room)))

def split.wrap(xs: List<&2,String>) -> List<&2,String>:
  match xs:
    case Nil{}: [""]
    case Con{l,t}: Con{l,t}

def split.fin(+h: Char, xs: List<&2,String>, cut: Bool) -> {String.split.fin(h,xs,cut) == split.wrap(String.split.fin(h,xs,cut)) : List<&2,String>}:
  match xs cut:
    case Nil{} False{}: {==}
    case Nil{} True{}: {==}
    case Con{l,t} False{}: {==}
    case Con{l,t} True{}: {==}

def split.cons(+s: String) -> {String.split(s,'.') == split.wrap(String.split(s,'.')) : List<&2,String>}:
  match s:
    case SNil{}: {==}
    case SCon{+h,+t}: split.fin(h,String.split(t,'.'),Char.is_eq(h,'.'))

def join.push(+h: Char, xs: List<&2,String>) -> {D.name.join(String.split.push(h,xs)) == SCon{h,D.name.join(xs)} : String}:
  match xs:
    case Nil{}: {==}
    case Con{l,t}: {==}

def join.dot(xs: List<&2,String>) -> {D.name.join(Con{"", split.wrap(xs)}) == SCon{'.',D.name.join(split.wrap(xs))} : String}:
  match xs:
    case Nil{}: {==}
    case Con{l,t}: {==}

def same.char(+h: Char, e: {Char.is_eq(h,'.') == True{} : Bool}) -> {h == '.' : Char}:
  Chr{+c} = h
  Equal.cong(U32,Char,x => Chr{x},c,46,P.u32_eq_true(c,46,e))

def join.step(+h: Char, +t: String, cut: Bool, e: {Char.is_eq(h,'.') == cut : Bool}, tail: {D.name.join(String.split(t,'.')) == t : String}) ->
  {D.name.join(String.split.fin(h,String.split(t,'.'),cut)) == SCon{h,t} : String}:
  match cut:
    case False{}:
      +xs = String.split(t,'.')
      Equal.trans(String,D.name.join(String.split.push(h,xs)),SCon{h,D.name.join(xs)},SCon{h,t},join.push(h,xs),Equal.cong(String,String,a => SCon{h,a},D.name.join(xs),t,tail))
    case True{}:
      +xs = String.split(t,'.')
      +nonempty = split.cons(t)
      +head = same.char(h,e)
      +dot : {D.name.join(Con{"",xs}) == SCon{'.',D.name.join(xs)} : String} =
        (%Equal.sym(List<&2,String>,xs,split.wrap(xs),nonempty) : {D.name.join(Con{"",_}) == SCon{'.',D.name.join(_)} : String}; join.dot(xs))
      %Equal.sym(Char,h,'.',head) : {D.name.join(Con{"",xs}) == SCon{_,t} : String}
      Equal.trans(String,D.name.join(Con{"",xs}),SCon{'.',D.name.join(xs)},SCon{'.',t},dot,Equal.cong(String,String,a => SCon{'.',a},D.name.join(xs),t,tail))

def join.split(+s: String) -> {D.name.join(String.split(s,'.')) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h,+t}: join.step(h,t,Char.is_eq(h,'.'),{==},join.split(t))
