import Base
import ./pure.bend as T
import ./civil-epoch-proof.bend as Epoch
import ./timestamp-decimal-proof.bend as A
import ./timestamp-products-proof.bend as R
import ./timestamp-scan-proof.bend as S
import ./civil-valid-proof.bend as V

def sub_add(+x: U32,+b: U32) -> {U32.add(U32.sub(x,b),b) == x : U32}:
  match x b:
    case U32{+a} U32{+c}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,Word.sub(32n,a,c),c),a,Epoch.restore.plus(32n,a,c,True{}))

def digit_value(+x: U32,+c: U32) -> {U32.sub(U32.add(x,c),48) == U32.add(x,U32.sub(c,48)) : U32}:
  +d = U32.sub(c,48)
  %sub_add(c,48) : {U32.sub(U32.add(x,_),48) == U32.add(x,d) : U32}
  %A.reassoc(x,d,48) : {U32.sub(_,48) == U32.add(x,d) : U32}
  A.add_sub(U32.add(x,d),48)

def seed(+base: U32,+x: U32,+mul: U32) -> U32:
  U32.add(base,U32.mul(x,U32.mul(10,mul)))

def adv(+x: U32,+c: U32) -> U32:
  U32.add(U32.mul(x,10),U32.sub(c,48))

def weight(+base: U32,+x: U32,+mul: U32,+c: U32) ->
  {U32.add(seed(base,x,mul),U32.mul(U32.sub(c,48),mul)) == U32.add(base,U32.mul(adv(x,c),mul)) : U32}:
  +p = U32.mul(x,U32.mul(10,mul))
  +d = U32.sub(c,48)
  +q = U32.mul(d,mul)
  +z = U32.mul(U32.mul(x,10),mul)
  %Equal.sym(U32,U32.add(U32.add(base,p),q),U32.add(base,U32.add(p,q)),A.reassoc(base,p,q)) : {_ == U32.add(base,U32.mul(adv(x,c),mul)) : U32}
  %R.assoc32(x,10,mul) : {U32.add(base,U32.add(_,q)) == U32.add(base,U32.mul(adv(x,c),mul)) : U32}
  %R.distrib32(U32.mul(x,10),d,mul) : {U32.add(base,_) == U32.add(base,U32.mul(adv(x,c),mul)) : U32}
  {==}

def result(r: Maybe<&1,U32 & String>) -> Bool:
  match r:
    case None{}: False{}
    case Some{_}: True{}

def contradiction(+x: U32,+tail: String,e: {None{} == Some{(x,tail)} : Maybe<&1,U32 & String>}) -> Empty:
  V.impossible(Equal.cong(Maybe<&1,U32 & String>,Bool,result,None{},Some{(x,tail)},e))

def head.at(b: Bool,+w: Nat,+s: String,+a: U32,+x: U32,+tail: String,
  e: {T.digits.go(w,s,a,b) == Some{(x,tail)} : Maybe<&1,U32 & String>}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool},contradiction(x,tail,
        Equal.trans(Maybe<&1,U32 & String>,None{},T.digits.go(w,s,a,False{}),Some{(x,tail)},
          Equal.sym(Maybe<&1,U32 & String>,T.digits.go(w,s,a,False{}),None{},S.fail(w,s,a)),e)))

def read_next(+w: Nat,+c: U32,+s: String,+x: U32,+y: U32,+tail: String,hd: {T.is_digit(c) == True{} : Bool},
  e: {T.digits.go(1n+w,SCon{Chr{c},s},x,True{}) == Some{(y,tail)} : Maybe<&1,U32 & String>}) ->
  {T.digits.go(w,s,adv(x,c),True{}) == Some{(y,tail)} : Maybe<&1,U32 & String>}:
  %digit_value(U32.mul(x,10),c) : {T.digits.go(w,s,_,True{}) == Some{(y,tail)} : Maybe<&1,U32 & String>}
  %hd : {T.digits.go(w,s,U32.sub(U32.add(U32.mul(x,10),c),48),_) == Some{(y,tail)} : Maybe<&1,U32 & String>}
  e
