import Base
import ./stable-sort-model.bend as M
import ./sort-unique-proof.bend as U
import ./rearrangement-proof.bend as R
import ./ordered-merge-proof.bend as O

def piece(~A: Data, yes: Bool, x: A) -> Maybe<&2,A>:
  match yes:
    case True{}:
      Some{x}
    case False{}:
      None{}

def emit(~A: Data, p: Maybe<&2,A>, t: List<&2,A>) -> List<&2,A>:
  match p:
    case None{}:
      t
    case Some{x}:
      x <> t

def step(~A: Data, ~le: A -> A -> Bool, +k: A, p: Maybe<&2,A>) -> Maybe<&2,A>:
  match p:
    case None{}:
      None{}
    case Some{+x}:
      piece(A,U.key(A,le,k,x),x)

def pick(~A: Data, ~le: A -> A -> Bool, k: A, p: Maybe<&2,A>) -> List<&2,A>:
  emit(A,step(A,le,k,p),Nil{})

def emit_append(~A: Data, p: Maybe<&2,A>, +t: List<&2,A>) ->
    {List.append(&2,A,emit(A,p,Nil{}),t) == emit(A,p,t) : List<&2,A>}:
  match p:
    case None{}:
      {==}
    case Some{x}:
      {==}

def commute(~A: Data, a: Maybe<&2,A>, b: Maybe<&2,A>, +t: List<&2,A>,
    same: @+x:A -> @+y:A -> {a == Some{x} : Maybe<&2,A>} -> {b == Some{y} : Maybe<&2,A>} -> {x == y : A}) ->
    {emit(A,a,emit(A,b,t)) == emit(A,b,emit(A,a,t)) : List<&2,A>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{y}:
      {==}
    case Some{x} None{}:
      {==}
    case Some{+x} Some{+y}:
      %same(x,y,{==},{==}) : {x <> _ <> t == _ <> x <> t : List<&2,A>}
      {==}

def commute_lists(~A: Data, +a: Maybe<&2,A>, +b: Maybe<&2,A>, +t: List<&2,A>,
    same: @+x:A -> @+y:A -> {a == Some{x} : Maybe<&2,A>} -> {b == Some{y} : Maybe<&2,A>} -> {x == y : A}) ->
    {List.append(&2,A,emit(A,a,Nil{}),List.append(&2,A,emit(A,b,Nil{}),t)) ==
      List.append(&2,A,emit(A,b,Nil{}),List.append(&2,A,emit(A,a,Nil{}),t)) : List<&2,A>}:
  +r = List.append(&2,A,emit(A,b,Nil{}),List.append(&2,A,emit(A,a,Nil{}),t))
  %Equal.sym(List<&2,A>,List.append(&2,A,emit(A,b,Nil{}),t),emit(A,b,t),emit_append(A,b,t)) :
    {List.append(&2,A,emit(A,a,Nil{}),_) == r : List<&2,A>}
  %Equal.sym(List<&2,A>,List.append(&2,A,emit(A,a,Nil{}),emit(A,b,t)),emit(A,a,emit(A,b,t)),emit_append(A,a,emit(A,b,t))) :
    {_ == r : List<&2,A>}
  %Equal.sym(List<&2,A>,List.append(&2,A,emit(A,a,Nil{}),t),emit(A,a,t),emit_append(A,a,t)) :
    {emit(A,a,emit(A,b,t)) == List.append(&2,A,emit(A,b,Nil{}),_) : List<&2,A>}
  %Equal.sym(List<&2,A>,List.append(&2,A,emit(A,b,Nil{}),emit(A,a,t)),emit(A,b,emit(A,a,t)),emit_append(A,b,emit(A,a,t))) :
    {emit(A,a,emit(A,b,t)) == _ : List<&2,A>}
  commute(A,a,b,t,same)

def present(~A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2,A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2,A>,A,m => Maybe.default(&2,A,m,x),Some{x},Some{y},e)

def absent(~A: Data, +x: A, e: {None{} == Some{x} : Maybe<&2,A>}) -> Empty:
  O.false_true(Equal.cong(Maybe<&2,A>,Bool,Maybe.is_some(&2,A),None{},Some{x},e))

def piece_some(~A: Data, b: Bool, +x: A, +y: A, h: {piece(A,b,x) == Some{y} : Maybe<&2,A>}) ->
    +Sigma<{b == True{} : Bool}, _ => {x == y : A}>:
  match b:
    case False{}:
      Empty.absurd(+Sigma<{False{} == True{} : Bool}, _ => {x == y : A}>,absent(A,y,h))
    case True{}:
      ({==},present(A,x,y,h))

def select_emit_some(~A: Data, yes: Bool, +x: A, +t: List<&2,A>) ->
    {M.select.if(A,yes,x,t) == emit(A,piece(A,yes,x),t) : List<&2,A>}:
  match yes:
    case False{}:
      {==}
    case True{}:
      {==}

def kept.some(~A: Data, ~le: A -> A -> Bool, +k: A, +x: A, +y: A,
    h: +Sigma<{U.key(A,le,k,y) == True{} : Bool}, _ => {y == x : A}>) -> {U.key(A,le,k,x) == True{} : Bool}:
  (yes,eq) = h
  %eq : {U.key(A,le,k,_) == True{} : Bool}
  yes

def kept(~A: Data, ~le: A -> A -> Bool, +k: A, p: Maybe<&2,A>, +x: A,
    e: {step(A,le,k,p) == Some{x} : Maybe<&2,A>}) -> {U.key(A,le,k,x) == True{} : Bool}:
  match p:
    case None{}:
      Empty.absurd({U.key(A,le,k,x) == True{} : Bool},absent(A,x,e))
    case Some{+y}:
      kept.some(A,le,k,x,y,piece_some(A,U.key(A,le,k,y),y,x,e))

def select_emit(~A: Data, ~le: A -> A -> Bool, +k: A, p: Maybe<&2,A>, +t: List<&2,A>) ->
    {U.Sel(A,le,k,emit(A,p,t)) == emit(A,step(A,le,k,p),U.Sel(A,le,k,t)) : List<&2,A>}:
  match p:
    case None{}:
      {==}
    case Some{+x}:
      select_emit_some(A,U.key(A,le,k,x),x,U.Sel(A,le,k,t))

def map_parsed(~Wire: Data, ~A: Data, ~parse: Wire -> Maybe<&2,A>, xs: List<&2,Wire>) -> List<&2,A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x,t}:
      emit(A,parse(x),map_parsed(Wire,A,parse,t))

def select_parsed(~Wire: Data, ~A: Data, ~parse: Wire -> Maybe<&2,A>, ~le: A -> A -> Bool,
    +k: A, xs: List<&2,Wire>) ->
    {U.Sel(A,le,k,map_parsed(Wire,A,parse,xs)) == R.observe(A,Wire,A,(key => h => pick(A,le,key,parse(h))),k,xs) : List<&2,A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x,+t}:
      +p = parse(x)
      +chosen = step(A,le,k,p)
      +sel = U.Sel(A,le,k,map_parsed(Wire,A,parse,t))
      +obs = R.observe(A,Wire,A,(key => h => pick(A,le,key,parse(h))),k,t)
      %Equal.sym(List<&2,A>,U.Sel(A,le,k,emit(A,p,map_parsed(Wire,A,parse,t))),emit(A,chosen,sel),
        select_emit(A,le,k,p,map_parsed(Wire,A,parse,t))) : {_ == List.append(&2,A,emit(A,chosen,Nil{}),obs) : List<&2,A>}
      %Equal.sym(List<&2,A>,List.append(&2,A,emit(A,chosen,Nil{}),obs),emit(A,chosen,obs),emit_append(A,chosen,obs)) : {emit(A,chosen,sel) == _ : List<&2,A>}
      Equal.cong(List<&2,A>,List<&2,A>,r => emit(A,chosen,r),sel,obs,select_parsed(Wire,A,parse,le,k,t))
