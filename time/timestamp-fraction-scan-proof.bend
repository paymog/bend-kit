import Base
import ./pure.bend as T
import ./timestamp-fraction-step-proof.bend as S

# A nonempty descending sequence of decimal place weights, indexed by one less than its length.
def weights(w: Nat,+first: U32,+last: U32) -> Data:
  match w:
    case 0n: {first == last : U32}
    case 1n+k: +Sigma<{U32.mul(10,U32.div(first,10)) == first : U32},_ => weights(k,U32.div(first,10),last)>

def tick(w: Nat,+k: U32) -> U32:
  match w:
    case 0n: k
    case 1n+j: tick(j,U32.add(k,1))

def head(+w: Nat,+c: U32,+s: String,+x: U32,+y: U32,e: {T.digits.go(1n+w,SCon{Chr{c},s},x,True{}) == Some{(y,"Z")} : Maybe<&1,U32 & String>}) ->
  {T.is_digit(c) == True{} : Bool}:
  S.head.at(T.is_digit(c),w,s,U32.sub(U32.add(U32.mul(x,10),c),48),y,"Z",e)

def advance(+c: U32,+s: String,+m: U32,+k: U32,+base: U32,+x: U32,+acc: U32,+count: U32,+value: U32,
  hd: {T.is_digit(c) == True{} : Bool},ea: {U32.add(S.seed(base,x,m),U32.mul(U32.sub(c,48),m)) == acc : U32},
  rec: {T.secfrac.go(s,T.at.head(s),U32.div(m,10),acc,U32.add(k,1)) == (count,value,"Z") : U32 & U32 & String}) ->
  {T.secfrac.go(SCon{Chr{c},s},T.is_digit(c),m,S.seed(base,x,m),k) == (count,value,"Z") : U32 & U32 & String}:
  %Equal.sym(Bool,T.is_digit(c),True{},hd) : {T.secfrac.go(SCon{Chr{c},s},_,m,S.seed(base,x,m),k) == (count,value,"Z") : U32 & U32 & String}
  %Equal.sym(U32,U32.add(S.seed(base,x,m),U32.mul(U32.sub(c,48),m)),acc,ea) :
    {T.secfrac.go(s,T.at.head(s),U32.div(m,10),_,U32.add(k,1)) == (count,value,"Z") : U32 & U32 & String}
  rec

def output_digit(r: Maybe<&1,U32 & String>) -> U32:
  match r:
    case None{}: 0
    case Some{(v,_)}: v

def output_rest(r: Maybe<&1,U32 & String>) -> String:
  match r:
    case None{}: ""
    case Some{(_,v)}: v

def last(+s: String,+v: U32,+y: U32,+k: U32,+base: U32,+m: U32,+unit: U32,e: {m == unit : U32},
  +r: {Some{(v,s)} == Some{(y,"Z")} : Maybe<&1,U32 & String>}) ->
  {T.secfrac.go(s,T.at.head(s),U32.div(m,10),U32.add(base,U32.mul(v,m)),k) == (k,U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String}:
  +s_eq = Equal.cong(Maybe<&1,U32 & String>,String,output_rest,Some{(v,s)},Some{(y,"Z")},r)
  +v_eq = Equal.cong(Maybe<&1,U32 & String>,U32,output_digit,Some{(v,s)},Some{(y,"Z")},r)
  %Equal.sym(String,s,"Z",s_eq) :
    {T.secfrac.go(_,T.at.head(_),U32.div(m,10),U32.add(base,U32.mul(v,m)),k) == (k,U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String}
  %Equal.sym(U32,v,y,v_eq) : {(k,U32.add(base,U32.mul(_,m)),"Z") == (k,U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String}
  %e : {(k,U32.add(base,U32.mul(y,m)),"Z") == (k,U32.add(base,U32.mul(y,_)),"Z") : U32 & U32 & String}
  {==}

def move_seed(+base: U32,+v: U32,+m: U32,e: {U32.mul(10,U32.div(m,10)) == m : U32}) ->
  {U32.add(base,U32.mul(v,m)) == S.seed(base,v,U32.div(m,10)) : U32}:
  %e : {U32.add(base,U32.mul(v,_)) == S.seed(base,v,U32.div(m,10)) : U32}
  {==}

def scan(w: Nat,+s: String,+x: U32,+y: U32,+k: U32,+base: U32,+m: U32,+unit: U32,ws: weights(w,m,unit),
  +e: {T.digits.go(1n+w,s,x,True{}) == Some{(y,"Z")} : Maybe<&1,U32 & String>}) ->
  {T.secfrac.go(s,T.at.head(s),m,S.seed(base,x,m),k) == (tick(1n+w,k),U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String}:
  match w s:
    case 0n SNil{}:
      Empty.absurd({(k,S.seed(base,x,m),"") == (U32.add(k,1),U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String},S.contradiction(y,"Z",e))
    case 0n SCon{Chr{+c},+t}:
      +hd = head(0n,c,t,x,y,e)
      +v = S.adv(x,c)
      advance(c,t,m,k,base,x,U32.add(base,U32.mul(v,m)),U32.add(k,1),U32.add(base,U32.mul(y,unit)),hd,
        S.weight(base,x,m,c),last(t,v,y,U32.add(k,1),base,m,unit,ws,S.read_next(0n,c,t,x,y,"Z",hd,e)))
    case 1n+ +w0 SNil{}:
      Empty.absurd({(k,S.seed(base,x,m),"") == (tick(2n+w0,k),U32.add(base,U32.mul(y,unit)),"Z") : U32 & U32 & String},S.contradiction(y,"Z",e))
    case 1n+ +w0 SCon{Chr{+c},+t}:
      (em,rest) = ws
      +hd = head(1n+w0,c,t,x,y,e)
      +v = S.adv(x,c)
      +m1 = U32.div(m,10)
      +k1 = U32.add(k,1)
      +a = U32.add(S.seed(base,x,m),U32.mul(U32.sub(c,48),m))
      advance(c,t,m,k,base,x,S.seed(base,v,m1),tick(1n+w0,k1),U32.add(base,U32.mul(y,unit)),hd,
        Equal.trans(U32,a,U32.add(base,U32.mul(v,m)),S.seed(base,v,m1),S.weight(base,x,m,c),move_seed(base,v,m,em)),
        scan(w0,t,v,y,k1,base,m1,unit,rest,S.read_next(1n+w0,c,t,x,y,"Z",hd,e)))
