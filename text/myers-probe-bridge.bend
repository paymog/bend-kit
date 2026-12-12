import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-match-proof.bend as M
import ./myers-index-probe-proof.bend as I
import ./myers-snake-proof.bend as S
import ./myers-diagonal-proof.bend as D
import ./myers-coordinate-proof.bend as K
import ../collections/vec-list-model.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_lt(+a: U32,+b: U32,+x: Nat,+y: Nat,ea: {U32.to_nat(a) == x : Nat},eb: {U32.to_nat(b) == y : Nat}) ->
  {U32.is_lt(a,b) == Nat.is_lt(x,y) : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Nat,U32.to_nat(a),x,ea) : {Nat.is_lt(_,U32.to_nat(b)) == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Nat,U32.to_nat(b),y,eb) : {Nat.is_lt(x,_) == Nat.is_lt(x,y) : Bool}
  {==}

def mirror_guard(~pa: U32 -> Char,~pb: U32 -> Char,ao: Bool,bo: Bool,+g: T.Geo,+rev: Bool,+x: U32,+y: U32,+a: Char,+b: Char,
  rea: {ao == True{} : Bool} -> {pa(S.old_at(rev,g,x)) == a : Char},
  reb: {bo == True{} : Bool} -> {pb(S.new_at(rev,g,y)) == b : Char}) ->
  {S.hit(~Char,~Char.is_eq,Bool.and(ao,bo),pa,pb,rev,g,x,y) == Bool.and(Bool.and(ao,bo),Char.is_eq(a,b)) : Bool}:
  match ao bo:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      %Equal.sym(Char,pa(S.old_at(rev,g,x)),a,rea({==})) : {Char.is_eq(_,pb(S.new_at(rev,g,y))) == Char.is_eq(a,b) : Bool}
      %Equal.sym(Char,pb(S.new_at(rev,g,y)),b,reb({==})) : {Char.is_eq(a,_) == Char.is_eq(a,b) : Bool}
      {==}

def mirror(~pa: U32 -> Char,~pb: U32 -> Char,+ao: Bool,+bo: Bool,+g: T.Geo,+rev: Bool,+xw: U32,+yw: U32,+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+seed: Char,
  read_a: {ao == True{} : Bool} -> {pa(S.old_at(rev,g,xw)) == V.at(Char,seed,a,x) : Char},
  read_b: {bo == True{} : Bool} -> {pb(S.new_at(rev,g,yw)) == V.at(Char,seed,b,y) : Char},
  ha: {Nat.is_lt(x,I.width(a)) == ao : Bool},hb: {Nat.is_lt(y,I.width(b)) == bo : Bool}) ->
  {S.hit(~Char,~Char.is_eq,Bool.and(ao,bo),pa,pb,rev,g,xw,yw) == M.pair(M.drop(a,x),M.drop(b,y)) : Bool}:
  +la = V.at(Char,seed,a,x)
  +lb = V.at(Char,seed,b,y)
  %Equal.sym(Bool,M.pair(M.drop(a,x),M.drop(b,y)),Bool.and(Bool.and(ao,bo),Char.is_eq(la,lb)),I.indices(ao,bo,a,b,x,y,seed,ha,hb)) :
    {S.hit(~Char,~Char.is_eq,Bool.and(ao,bo),pa,pb,rev,g,xw,yw) == _ : Bool}
  mirror_guard(~pa,~pb,ao,bo,g,rev,xw,yw,la,lb,read_a,read_b)

def point(~pa: U32 -> Char,~pb: U32 -> Char,+g: T.Geo,+rev: Bool,+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+seed: Char,
  ax: {U32.to_nat(K.axis(U32.from_nat(d),p)) == Nat.add(d,p) : Nat},
  by: {U32.to_nat(K.axis(U32.from_nat(i),p)) == Nat.add(i,p) : Nat},
  al: {U32.to_nat(T.geo.n(g)) == I.width(a) : Nat},bl: {U32.to_nat(T.geo.m(g)) == I.width(b) : Nat},
  ra: N.lt(Nat.add(d,p),I.width(a)) -> {pa(S.old_at(rev,g,K.axis(U32.from_nat(d),p))) == V.at(Char,seed,a,Nat.add(d,p)) : Char},
  rb: N.lt(Nat.add(i,p),I.width(b)) -> {pb(S.new_at(rev,g,K.axis(U32.from_nat(i),p))) == V.at(Char,seed,b,Nat.add(i,p)) : Char}) ->
  {D.hit(~Char,~Char.is_eq,~pa,~pb,rev,g,Unit{},d,i,p) == M.test(a,b,d,i,p) : Bool}:
  +xw = K.axis(U32.from_nat(d),p)
  +yw = K.axis(U32.from_nat(i),p)
  +x = Nat.add(d,p)
  +y = Nat.add(i,p)
  +aok = Nat.is_lt(x,I.width(a))
  +bok = Nat.is_lt(y,I.width(b))
  %Equal.sym(Bool,U32.is_lt(xw,T.geo.n(g)),aok,word_lt(xw,T.geo.n(g),x,I.width(a),ax,al)) :
    {S.hit(~Char,~Char.is_eq,Bool.and(_,U32.is_lt(yw,T.geo.m(g))),pa,pb,rev,g,xw,yw) == M.test(a,b,d,i,p) : Bool}
  %Equal.sym(Bool,U32.is_lt(yw,T.geo.m(g)),bok,word_lt(yw,T.geo.m(g),y,I.width(b),by,bl)) :
    {S.hit(~Char,~Char.is_eq,Bool.and(aok,_),pa,pb,rev,g,xw,yw) == M.test(a,b,d,i,p) : Bool}
  mirror(~pa,~pb,aok,bok,g,rev,xw,yw,a,b,x,y,seed,ra,rb,{==},{==})
