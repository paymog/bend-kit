import Base
import ./distance-metric-proof.bend as Eq
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The first delimiter is the one following a numeric token.
type Token is Data:
  Token{word: String,delimiter: U32,rest: String}

def cons(c: U32,r: Maybe<&2,Token>) -> Maybe<&2,Token>:
  match r:
    case None{}: None{}
    case Some{Token{s,d,t}}: Some{Token{SCon{Chr{c},s},d,t}}

def is_separator(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c,44),U32.is_eq(c,32))

def step(stop: Bool,c: U32,t: String,next: Maybe<&2,Token>) -> Maybe<&2,Token>:
  match stop:
    case True{}: Some{Token{SNil{},c,t}}
    case False{}: cons(c,next)

def take(s: String) -> Maybe<&2,Token>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{+c},+t}: step(is_separator(c),c,t,take(t))

def eq_false(+a: U32,+b: U32,neq: {a == b : U32} -> Empty,both: Bool,obs: {U32.is_eq(a,b) == both : Bool}) -> {both == False{} : Bool}:
  match both:
    case False{}: {==}
    case True{}:
      +p = U32.to_nat(a)
      +q = U32.to_nat(b)
      +y = Equal.trans(Bool,Nat.is_eq(p,q),U32.is_eq(a,b),True{},Equal.sym(Bool,U32.is_eq(a,b),Nat.is_eq(p,q),Eq.word_same(a,b)),obs)
      Empty.absurd({True{} == False{} : Bool},neq(L.u32_to_nat_inj(a,b,Eq.eq_true(p,q,y))))

def smaller(+a: U32,+b: U32,h: N.lt(U32.to_nat(a),U32.to_nat(b)),e: {b == a : U32}) -> Empty:
  +p = U32.to_nat(a)
  N.lt_irrefl(p)((%Equal.cong(U32,Nat,U32.to_nat,b,a,e) : N.lt(p,_); h))

def nonsep(+c: U32,+lo: N.le(48n,U32.to_nat(c))) -> {is_separator(c) == False{} : Bool}:
  +p = U32.to_nat(c)
  +a = eq_false(c,44,e => smaller(44,c,N.lt_of_lt_of_le(44n,48n,p,{==},lo),e),U32.is_eq(c,44),{==})
  +b = eq_false(c,32,e => smaller(32,c,N.lt_of_lt_of_le(32n,48n,p,{==},lo),e),U32.is_eq(c,32),{==})
  %Equal.sym(Bool,U32.is_eq(c,44),False{},a) : {Bool.or(_,U32.is_eq(c,32)) == False{} : Bool}
  b

def lower_add(+a: U32,+b: U32,+sum: Nat,e: {Nat.add(U32.to_nat(a),U32.to_nat(b)) == sum : Nat},
  h: N.lt(sum,L.pow2(32n))) -> N.le(U32.to_nat(a),U32.to_nat(U32.add(a,b))):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +m = Nat.add(x,y)
  +bound = L.lt_rw(m,sum,L.pow2(32n),e,h)
  %Equal.sym(Nat,U32.to_nat(U32.add(a,b)),m,L.u32_add_nat(a,b,bound)) : N.le(x,_)
  N.le_add_right(x,y)

def digit_lower(+r: U32,+cap: Nat,cap_eq: {cap == L.pow2(32n) : Nat},fit: N.lt(58n,cap),
  h: N.lt(U32.to_nat(r),10n)) -> N.le(48n,U32.to_nat(U32.add(48,r))):
  +n = U32.to_nat(r)
  +m = Nat.add(48n,n)
  +hi = N.add_lt_add_left(n,10n,48n,h)
  +bound = N.lt_trans(m,58n,cap,hi,fit)
  +room : N.lt(m,L.pow2(32n)) = (%cap_eq : N.lt(m,_); bound)
  lower_add(48,r,m,{==},room)

def digit_step(+r: U32,+word: String,+d: U32,+tail: String,+s: String,h: N.lt(U32.to_nat(r),10n),obs: {take(s) == Some{Token{word,d,tail}} : Maybe<&2,Token>}) ->
  {take(SCon{Chr{U32.add(48,r)},s}) == Some{Token{SCon{Chr{U32.add(48,r)},word},d,tail}} : Maybe<&2,Token>}:
  +c = U32.add(48,r)
  %Equal.sym(Bool,is_separator(c),False{},nonsep(c,digit_lower(r,L.pow2(32n),{==},{==},h))) :
    {step(_,c,s,take(s)) == Some{Token{SCon{Chr{c},word},d,tail}} : Maybe<&2,Token>}
  Equal.cong(Maybe<&2,Token>,Maybe<&2,Token>,x => cons(c,x),take(s),Some{Token{word,d,tail}},obs)

def remainder(+n: U32,p: {Nat.add(Nat.mul(U32.to_nat(U32.div(n,10)),10n),U32.to_nat(U32.mod(n,10))) == U32.to_nat(n) : Nat} & N.lt(U32.to_nat(U32.mod(n,10)),10n)) -> N.lt(U32.to_nat(U32.mod(n,10)),10n):
  (_,h) = p
  h

def place(+f: Nat,z: Bool,+n: U32,+word: String,+d: U32,+tail: String,+s: String,e: {U32.is_zero(n) == z : Bool},
  h: {take(word ++ s) == Some{Token{word,d,tail}} : Maybe<&2,Token>}) ->
  {take(U32.show.go(f,n,word) ++ s) == Some{Token{U32.show.go(f,n,word),d,tail}} : Maybe<&2,Token>}:
  match f z:
    case 0n _: h
    case 1n+p True{}:
      %Equal.sym(Bool,U32.is_zero(n),True{},e) :
        {take(U32.show.fin(p,word,n,_) ++ s) == Some{Token{U32.show.fin(p,word,n,_),d,tail}} : Maybe<&2,Token>}
      h
    case 1n+p False{}:
      +q = U32.div(n,10)
      +r = U32.mod(n,10)
      +c : Char = Chr{U32.add(48,r)}
      %Equal.sym(Bool,U32.is_zero(n),False{},e) :
        {take(U32.show.fin(p,word,n,_) ++ s) == Some{Token{U32.show.fin(p,word,n,_),d,tail}} : Maybe<&2,Token>}
      place(p,U32.is_zero(q),q,SCon{c,word},d,tail,s,{==},digit_step(r,word,d,tail,word ++ s,remainder(n,L.u32_divmod_nat(n,10,{==})),h))

def delimiter(+d: U32,+tail: String,h: {is_separator(d) == True{} : Bool}) ->
  {take(SCon{Chr{d},tail}) == Some{Token{SNil{},d,tail}} : Maybe<&2,Token>}:
  %Equal.sym(Bool,is_separator(d),True{},h) :
    {step(_,d,tail,take(tail)) == Some{Token{SNil{},d,tail}} : Maybe<&2,Token>}
  {==}

def shown_if(z: Bool,+n: U32,+d: U32,+tail: String,h: {is_separator(d) == True{} : Bool}) ->
  {take(U32.show.if(n,z) ++ SCon{Chr{d},tail}) == Some{Token{U32.show.if(n,z),d,tail}} : Maybe<&2,Token>}:
  match z:
    case True{}: digit_step(0,SNil{},d,tail,SCon{Chr{d},tail},{==},delimiter(d,tail,h))
    case False{}: place(10n,U32.is_zero(n),n,SNil{},d,tail,SCon{Chr{d},tail},{==},delimiter(d,tail,h))

def shown(+n: U32,+d: U32,+tail: String,h: {is_separator(d) == True{} : Bool}) ->
  {take(U32.show(n) ++ SCon{Chr{d},tail}) == Some{Token{U32.show(n),d,tail}} : Maybe<&2,Token>}:
  shown_if(U32.is_zero(n),n,d,tail,h)
