import Base
import ./pure.bend as T

def digit(+d: U32,s: String) -> String:
  SCon{Chr{U32.add(d,48)},s}

def step(+n: Nat,+d: U32,+s: String,+x: U32,e: {T.is_digit(U32.add(d,48)) == True{} : Bool}) ->
  {T.digits.go(1n+n,digit(d,s),x,True{}) == T.digits.go(n,s,U32.sub(U32.add(U32.mul(x,10),U32.add(d,48)),48),True{}) : Maybe<&1,U32 & String>}:
  %Equal.sym(Bool,T.is_digit(U32.add(d,48)),True{},e) :
    {T.digits.go(n,s,U32.sub(U32.add(U32.mul(x,10),U32.add(d,48)),48),_) ==
     T.digits.go(n,s,U32.sub(U32.add(U32.mul(x,10),U32.add(d,48)),48),True{}) : Maybe<&1,U32 & String>}
  {==}

def continue(+n: Nat,r: Maybe<&1,U32 & String>) -> Maybe<&1,U32 & String>:
  match r:
    case None{}: None{}
    case Some{(x,t)}: T.digits.go(n,t,x,True{})

def fail(+n: Nat,+s: String,+x: U32) -> {T.digits.go(n,s,x,False{}) == None{} : Maybe<&1,U32 & String>}:
  match n:
    case 0n: {==}
    case 1n+k:
      match s:
        case SNil{}: {==}
        case SCon{Chr{c},+t}: fail(k,t,U32.sub(U32.add(U32.mul(x,10),c),48))

def split(n: Nat,+m: Nat,+s: String,+x: U32,+ok: Bool) ->
  {T.digits.go(Nat.add(n,m),s,x,ok) == continue(m,T.digits.go(n,s,x,ok)) : Maybe<&1,U32 & String>}:
  match n:
    case 0n:
      match ok:
        case True{}: {==}
        case False{}: fail(m,s,x)
    case 1n+k:
      match s:
        case SNil{}: {==}
        case SCon{Chr{+c},+t}:
          split(k,m,t,U32.sub(U32.add(U32.mul(x,10),c),48),Bool.and(ok,T.is_digit(c)))

def take_append(+s: String,+tail: String) -> {String.take(String.append(s,tail),String.length(s)) == s : String}:
  match s:
    case SNil{}:
      match tail:
        case SNil{}: {==}
        case SCon{_,_}: {==}
    case SCon{+c,+t}:
      Equal.cong(String,String,v => SCon{c,v},String.take(String.append(t,tail),String.length(t)),t,take_append(t,tail))

def drop_append(+s: String,+tail: String) -> {String.drop(String.append(s,tail),String.length(s)) == tail : String}:
  match s:
    case SNil{}:
      match tail:
        case SNil{}: {==}
        case SCon{_,_}: {==}
    case SCon{c,+t}: drop_append(t,tail)
