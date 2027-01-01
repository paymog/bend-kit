import Base
import ./pure.bend as T
import ./timestamp-decimal-proof.bend as A
import ./timestamp-scan-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cat(+a: String,+b: String) -> String:
  String.append(a,b)

def assoc(+a: String,+b: String,+c: String) -> {cat(cat(a,b),c) == cat(a,cat(b,c)) : String}:
  match a:
    case SNil{}: {==}
    case SCon{+d,+t}:
      Equal.cong(String,String,v => SCon{d,v},cat(cat(t,b),c),cat(t,cat(b,c)),assoc(t,b,c))

def suffix(+s: String,+d: U32) -> {String.length(cat(s,S.digit(d,""))) == 1n+String.length(s) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{_,+t}:
      Equal.cong(Nat,Nat,v => 1n+v,String.length(cat(t,S.digit(d,""))),1n+String.length(t),suffix(t,d))

def more(stop: Bool,prior: String,d: U32) -> String:
  match stop:
    case True{}: ""
    case False{}: cat(prior,S.digit(d,""))

def unpad(w: Nat,+x: U32) -> String:
  match w:
    case 0n: ""
    case 1n+k: more(U32.is_zero(x),unpad(k,U32.div(x,10)),U32.mod(x,10))

def fits(w: Nat,+x: U32) -> Data:
  match w:
    case 0n: {U32.is_zero(x) == True{} : Bool}
    case 1n+k: fits(k,U32.div(x,10))

def stop(f: Nat,+x: U32,+tail: String,h: {U32.is_zero(x) == True{} : Bool}) ->
  {U32.show.go(f,x,tail) == tail : String}:
  match f:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Bool,U32.is_zero(x),True{},h) : {U32.show.fin(k,tail,x,_) == tail : String}
      {==}

def render.case(z: Bool,+w: Nat,+extra: Nat,+x: U32,+tail: String,
  rec: {U32.show.go(Nat.add(w,extra),U32.div(x,10),S.digit(U32.mod(x,10),tail)) == cat(unpad(w,U32.div(x,10)),S.digit(U32.mod(x,10),tail)) : String}) ->
  {U32.show.fin(Nat.add(w,extra),tail,x,z) == cat(more(z,unpad(w,U32.div(x,10)),U32.mod(x,10)),tail) : String}:
  match z:
    case True{}: {==}
    case False{}:
      +p = unpad(w,U32.div(x,10))
      +d = U32.mod(x,10)
      %Equal.sym(String,cat(cat(p,S.digit(d,"")),tail),cat(p,S.digit(d,tail)),assoc(p,S.digit(d,""),tail)) :
        {U32.show.go(Nat.add(w,extra),U32.div(x,10),S.digit(d,tail)) == _ : String}
      rec

def render(w: Nat,+extra: Nat,+x: U32,+tail: String,h: fits(w,x)) ->
  {U32.show.go(Nat.add(w,extra),x,tail) == cat(unpad(w,x),tail) : String}:
  match w:
    case 0n: stop(extra,x,tail,h)
    case 1n+ +k:
      render.case(U32.is_zero(x),k,extra,x,tail,render(k,extra,U32.div(x,10),S.digit(U32.mod(x,10),tail),h))

def length.case(z: Bool,+w: Nat,+p: String,+d: U32,b: N.le(String.length(p),w)) -> N.le(String.length(more(z,p,d)),1n+w):
  match z:
    case True{}: N.zero_le(1n+w)
    case False{}:
      %Equal.sym(Nat,String.length(cat(p,S.digit(d,""))),1n+String.length(p),suffix(p,d)) : N.le(_,1n+w)
      b

def length(w: Nat,+x: U32) -> N.le(String.length(unpad(w,x)),w):
  match w:
    case 0n: {==}
    case 1n+ +k: length.case(U32.is_zero(x),k,unpad(k,U32.div(x,10)),U32.mod(x,10),length(k,U32.div(x,10)))

def zero(+x: U32,e: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  L.u32_to_nat_inj(x,0,N.eq_of_is_eq(U32.to_nat(x),0n,Equal.trans(Bool,Nat.is_eq(U32.to_nat(x),0n),U32.is_zero(x),True{},
    Equal.sym(Bool,U32.is_zero(x),Nat.is_eq(U32.to_nat(x),0n),L.u32_is_eq_nat(x,0)),e)))

def scan.last(+p: String,+x: U32,+tail: String,
  rec: {T.digits.go(String.length(p),cat(p,S.digit(U32.mod(x,10),tail)),0,True{}) == Some{(U32.div(x,10),S.digit(U32.mod(x,10),tail))} : Maybe<&1,U32 & String>}) ->
  {T.digits.go(String.length(cat(p,S.digit(U32.mod(x,10),""))),cat(cat(p,S.digit(U32.mod(x,10),"")),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  +d = U32.mod(x,10)
  +q = U32.div(x,10)
  +n = String.length(p)
  +s = cat(p,S.digit(d,tail))
  +a = U32.sub(U32.add(U32.mul(q,10),U32.add(48,d)),48)
  %Equal.sym(String,cat(cat(p,S.digit(d,"")),tail),s,assoc(p,S.digit(d,""),tail)) : {T.digits.go(String.length(cat(p,S.digit(d,""))),_,0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  %Equal.sym(Nat,String.length(cat(p,S.digit(d,""))),1n+n,suffix(p,d)) : {T.digits.go(_,s,0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  %N.add_comm(n,1n) : {T.digits.go(_,s,0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  %Equal.sym(Maybe<&1,U32 & String>,T.digits.go(Nat.add(n,1n),s,0,True{}),S.continue(1n,T.digits.go(n,s,0,True{})),S.split(n,1n,s,0,True{})) : {_ == Some{(x,tail)} : Maybe<&1,U32 & String>}
  %Equal.sym(Maybe<&1,U32 & String>,T.digits.go(n,s,0,True{}),Some{(q,S.digit(d,tail))},rec) : {S.continue(1n,_) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  Equal.trans(Maybe<&1,U32 & String>,T.digits.go(1n,S.digit(d,tail),q,True{}),Some{(a,tail)},Some{(x,tail)},
    S.step(0n,d,tail,q,A.digit(x)),Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},a,x,A.decimal_last(x)))

def scan.case(z: Bool,+x: U32,+p: String,+tail: String,h: {U32.is_zero(x) == z : Bool},
  rec: {T.digits.go(String.length(p),cat(p,S.digit(U32.mod(x,10),tail)),0,True{}) == Some{(U32.div(x,10),S.digit(U32.mod(x,10),tail))} : Maybe<&1,U32 & String>}) ->
  {T.digits.go(String.length(more(z,p,U32.mod(x,10))),cat(more(z,p,U32.mod(x,10)),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  match z:
    case True{}:
      Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},0,x,Equal.sym(U32,x,0,zero(x,h)))
    case False{}: scan.last(p,x,tail,rec)

def scan(w: Nat,+x: U32,+tail: String,h: fits(w,x)) ->
  {T.digits.go(String.length(unpad(w,x)),cat(unpad(w,x),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  match w:
    case 0n: Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},0,x,Equal.sym(U32,x,0,zero(x,h)))
    case 1n+ +k:
      scan.case(U32.is_zero(x),x,unpad(k,U32.div(x,10)),tail,{==},scan(k,U32.div(x,10),S.digit(U32.mod(x,10),tail),h))

def empty_suffix(+s: String) -> {cat(s,"") == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}: Equal.cong(String,String,v => SCon{c,v},cat(t,""),t,empty_suffix(t))

def shown(z: Bool,p: String) -> String:
  match z:
    case True{}: "0"
    case False{}: p

def show.case(z: Bool,+x: U32,+p: String,h: {U32.show.go(10n,x,"") == p : String}) ->
  {U32.show.if(x,z) == shown(z,p) : String}:
  match z:
    case True{}: {==}
    case False{}: h

def show.eq(+w: Nat,+extra: Nat,+x: U32,e: {Nat.add(w,extra) == 10n : Nat},h: fits(w,x)) ->
  {U32.show(x) == shown(U32.is_zero(x),unpad(w,x)) : String}:
  +p = unpad(w,x)
  show.case(U32.is_zero(x),x,p,(%e : {U32.show.go(_,x,"") == p : String};
    Equal.trans(String,U32.show.go(Nat.add(w,extra),x,""),cat(p,""),p,render(w,extra,x,"",h),empty_suffix(p))))

def show.len(z: Bool,+n: Nat,+p: String,h: N.le(String.length(p),1n+n)) -> N.le(String.length(shown(z,p)),1n+n):
  match z:
    case True{}: N.zero_le(n)
    case False{}: h

def show.scan(z: Bool,+x: U32,+p: String,+tail: String,e: {U32.is_zero(x) == z : Bool},
  h: {T.digits.go(String.length(p),cat(p,tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}) ->
  {T.digits.go(String.length(shown(z,p)),cat(shown(z,p),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  match z:
    case True{}: Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},0,x,Equal.sym(U32,x,0,zero(x,e)))
    case False{}: h

def leading(n: Nat,+k: Nat,+s: String) ->
  {T.digits.go(Nat.add(n,k),cat(String.repeat("0",n),s),0,True{}) == T.digits.go(k,s,0,True{}) : Maybe<&1,U32 & String>}:
  match n:
    case 0n: {==}
    case 1n+p: leading(p,k,s)

def pad.replay(+w: Nat,+s: String,+x: U32,+tail: String,
  fit: N.le(String.length(s),w),e: {T.digits.go(String.length(s),cat(s,tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}) ->
  {T.digits.go(w,cat(cat(String.repeat("0",Nat.sub(w,String.length(s))),s),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  +n = String.length(s)
  +k = Nat.sub(w,n)
  +l = String.repeat("0",k)
  %Equal.sym(String,cat(cat(l,s),tail),cat(l,cat(s,tail)),assoc(l,s,tail)) :
    {T.digits.go(w,_,0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  %N.sub_add_cancel(w,n,fit) : {T.digits.go(_,cat(l,cat(s,tail)),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  Equal.trans(Maybe<&1,U32 & String>,T.digits.go(Nat.add(k,n),cat(l,cat(s,tail)),0,True{}),T.digits.go(n,cat(s,tail),0,True{}),Some{(x,tail)},leading(k,n,cat(s,tail)),e)

def pad(+n: Nat,+extra: Nat,+x: U32,+tail: String,fuel: {Nat.add(1n+n,extra) == 10n : Nat},+fit: fits(1n+n,x)) ->
  {T.digits.go(1n+n,cat(T.pad(x,1n+n),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  +w : Nat = 1n+n
  +z = U32.is_zero(x)
  +p = unpad(w,x)
  +s = shown(z,p)
  %Equal.sym(String,U32.show(x),s,show.eq(w,extra,x,fuel,fit)) :
    {T.digits.go(w,cat(cat(String.repeat("0",Nat.sub(w,String.length(_))),_),tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
  pad.replay(w,s,x,tail,show.len(z,n,p,length(w,x)),show.scan(z,x,p,tail,{==},scan(w,x,tail,fit)))
