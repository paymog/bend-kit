import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-top-proof.bend as T
import ./text-d4-proof.bend as D4
import ./text-quotient-proof.bend as Q
import ./text-digits-proof.bend as Digits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def div.compose(+x: U32,+a: U32,+b: U32,+m: U32,e: {U32.to_nat(m) == Nat.mul(U32.to_nat(b),U32.to_nat(a)) : Nat},
  +pa: N.lt(0n,U32.to_nat(a)),+pb: N.lt(0n,U32.to_nat(b)),pm: N.lt(0n,U32.to_nat(m))) ->
  {U32.div(U32.div(x,a),b) == U32.div(x,m) : U32}:
  +v = U32.to_nat(x)
  +p = U32.to_nat(a)
  +q = U32.to_nat(b)
  +t = U32.to_nat(m)
  +ab = Nat.mul(q,p)
  +u = U32.div(x,a)
  +l = U32.div(u,b)
  +r = U32.div(x,m)
  +goal = Nat.div(Nat.div(v,p),q)
  +left = Equal.trans(Nat,U32.to_nat(l),Nat.div(U32.to_nat(u),q),goal,L.u32_div_nat(u,b,pb),
    Equal.cong(Nat,Nat,n => Nat.div(n,q),U32.to_nat(u),Nat.div(v,p),L.u32_div_nat(x,a,pa)))
  +right = Equal.trans(Nat,U32.to_nat(r),Nat.div(v,t),goal,L.u32_div_nat(x,m,pm),
    Equal.trans(Nat,Nat.div(v,t),Nat.div(v,ab),goal,Equal.cong(Nat,Nat,n => Nat.div(v,n),t,ab,e),Q.div.div(p,q,v,pa,pb)))
  L.u32_to_nat_inj(l,r,Equal.trans(Nat,U32.to_nat(l),goal,U32.to_nat(r),left,Equal.sym(Nat,U32.to_nat(r),goal,right)))

def mod.small(+x: U32,h: N.lt(U32.to_nat(x),10n)) -> {U32.mod(x,10) == x : U32}:
  +n = U32.to_nat(x)
  L.u32_to_nat_inj(U32.mod(x,10),x,Equal.trans(Nat,U32.to_nat(U32.mod(x,10)),Nat.mod(n,10n),n,L.u32_mod_nat(x,10,{==}),N.mod_eq_of_lt(n,10n,h)))

def word.zero(+n: Nat,+x: Word(n)) -> {Word.add(n,x,Word.zero(n)) == x : Word(n)}:
  L.adc_zero(n,x,False{})

def add.zero(+x: U32) -> {U32.add(x,0) == x : U32}:
  match x:
    case U32{+w}: Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,w,Word.zero(32n)),w,word.zero(32n,w))

def pad1(+a: U32) -> {B.Mag.group(a <> Nil{}) == B.Mag.group(a <> 0 <> 0 <> 0 <> Nil{}) : M.Limbs}:
  +x = U32.add(a,0)
  +y = U32.add(x,0)
  +z = U32.add(y,0)
  Equal.cong(U32,M.Limbs,w => w <> Nil{},a,z,Equal.sym(U32,z,a,
    Equal.trans(U32,z,y,a,add.zero(y),Equal.trans(U32,y,x,a,add.zero(x),add.zero(a)))))

def pad2(+a: U32,+b: U32) -> {B.Mag.group(a <> b <> Nil{}) == B.Mag.group(a <> b <> 0 <> 0 <> Nil{}) : M.Limbs}:
  +x = U32.add(a,U32.mul(10,b))
  +y = U32.add(x,0)
  +z = U32.add(y,0)
  Equal.cong(U32,M.Limbs,w => w <> Nil{},x,z,Equal.sym(U32,z,x,Equal.trans(U32,z,y,x,add.zero(y),add.zero(x))))

def pad3(+a: U32,+b: U32,+c: U32) -> {B.Mag.group(a <> b <> c <> Nil{}) == B.Mag.group(a <> b <> c <> 0 <> Nil{}) : M.Limbs}:
  +x = U32.add(U32.add(a,U32.mul(10,b)),U32.mul(100,c))
  Equal.cong(U32,M.Limbs,w => w <> Nil{},x,U32.add(x,0),Equal.sym(U32,U32.add(x,0),x,add.zero(x)))

def group.pad(z1: Bool,z2: Bool,z3: Bool,+a: U32,+b: U32,+c: U32,+d: U32) -> M.Limbs:
  a <> T.low.stop(z1,Nil{},T.low.stop(z2,Nil{},T.low.stop(z3,Nil{},Nil{},d),c),b)

def padded(z1: Bool,z2: Bool,z3: Bool,+b: U32,+c: U32,+d: U32) -> Data:
  match z1 z2 z3:
    case True{} x y: +Sigma<{b == 0 : U32},_ => +Sigma<{c == 0 : U32},_ => {d == 0 : U32}>>
    case False{} True{} x: +Sigma<{c == 0 : U32},_ => {d == 0 : U32}>
    case False{} False{} True{}: {d == 0 : U32}
    case False{} False{} False{}: Unit

def remove.pad(z1: Bool,z2: Bool,z3: Bool,+a: U32,+b: U32,+c: U32,+d: U32,e: padded(z1,z2,z3,b,c,d)) ->
  {B.Mag.group(group.pad(z1,z2,z3,a,b,c,d)) == B.Mag.group(a <> b <> c <> d <> Nil{}) : M.Limbs}:
  match z1 z2 z3:
    case True{} x y:
      (eb,tail) = e
      (ec,ed) = tail
      %Equal.sym(U32,b,0,eb) : {B.Mag.group(a <> Nil{}) == B.Mag.group(a <> _ <> c <> d <> Nil{}) : M.Limbs}
      %Equal.sym(U32,c,0,ec) : {B.Mag.group(a <> Nil{}) == B.Mag.group(a <> 0 <> _ <> d <> Nil{}) : M.Limbs}
      %Equal.sym(U32,d,0,ed) : {B.Mag.group(a <> Nil{}) == B.Mag.group(a <> 0 <> 0 <> _ <> Nil{}) : M.Limbs}
      pad1(a)
    case False{} True{} x:
      (ec,ed) = e
      %Equal.sym(U32,c,0,ec) : {B.Mag.group(a <> b <> Nil{}) == B.Mag.group(a <> b <> _ <> d <> Nil{}) : M.Limbs}
      %Equal.sym(U32,d,0,ed) : {B.Mag.group(a <> b <> Nil{}) == B.Mag.group(a <> b <> 0 <> _ <> Nil{}) : M.Limbs}
      pad2(a,b)
    case False{} False{} True{}:
      %Equal.sym(U32,d,0,e) : {B.Mag.group(a <> b <> c <> Nil{}) == B.Mag.group(a <> b <> c <> _ <> Nil{}) : M.Limbs}
      pad3(a,b,c)
    case False{} False{} False{}: {==}

def padding(z1: Bool,z2: Bool,z3: Bool,+q: U32,e1: {U32.is_zero(q) == z1 : Bool},
  e2: {U32.is_zero(U32.div(q,10)) == z2 : Bool},e3: {U32.is_zero(U32.div(U32.div(q,10),10)) == z3 : Bool}) ->
  padded(z1,z2,z3,U32.mod(q,10),U32.mod(U32.div(q,10),10),U32.mod(U32.div(U32.div(q,10),10),10)):
  match z1 z2 z3:
    case True{} x y:
      +e = T.zero.eq(q,e1)
      (Equal.cong(U32,U32,v => U32.mod(v,10),q,0,e),
        (Equal.cong(U32,U32,v => U32.mod(U32.div(v,10),10),q,0,e),
         Equal.cong(U32,U32,v => U32.mod(U32.div(U32.div(v,10),10),10),q,0,e)))
    case False{} True{} z:
      +v = U32.div(q,10)
      +e = T.zero.eq(v,e2)
      (Equal.cong(U32,U32,w => U32.mod(w,10),v,0,e),Equal.cong(U32,U32,w => U32.mod(U32.div(w,10),10),v,0,e))
    case False{} False{} True{}:
      +v = U32.div(U32.div(q,10),10)
      Equal.cong(U32,U32,w => U32.mod(w,10),v,0,T.zero.eq(v,e3))
    case False{} False{} False{}: Unit{}

def align(+a: U32,+b: U32,+c: U32,+d: U32,+c1: U32,+d1: U32,ec: {c == c1 : U32},ed: {d == d1 : U32}) ->
  {B.Mag.group(a <> b <> c <> d <> Nil{}) == B.Mag.group(a <> b <> c1 <> d1 <> Nil{}) : M.Limbs}:
  %ec : {B.Mag.group(a <> b <> c <> d <> Nil{}) == B.Mag.group(a <> b <> _ <> d1 <> Nil{}) : M.Limbs}
  %ed : {B.Mag.group(a <> b <> c <> d <> Nil{}) == B.Mag.group(a <> b <> c <> _ <> Nil{}) : M.Limbs}
  {==}

def top.low.group(+x: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},room: N.lt(U32.to_nat(x),cap),
  h: N.lt(U32.to_nat(x),10000n),nz: N.lt(0n,U32.to_nat(x))) ->
  {B.Mag.group(T.low(4n,x,Nil{})) == x <> Nil{} : M.Limbs}:
  +q1 = U32.div(x,10)
  +q2 = U32.div(q1,10)
  +q3 = U32.div(q2,10)
  +z1 = U32.is_zero(q1)
  +z2 = U32.is_zero(q2)
  +z3 = U32.is_zero(q3)
  +a = U32.mod(x,10)
  +b = U32.mod(q1,10)
  +c = U32.mod(q2,10)
  +d = U32.mod(q3,10)
  +y2 = U32.div(x,100)
  +y3 = U32.div(x,1000)
  +eq2 = div.compose(x,10,10,100,{==},{==},{==},{==})
  +eq3 = Equal.trans(U32,q3,U32.div(y2,10),y3,Equal.cong(U32,U32,v => U32.div(v,10),q2,y2,eq2),
    div.compose(x,100,10,1000,{==},{==},{==},{==}))
  +eh = T.quotient.bound(q2,10n,T.quotient.bound(q1,100n,T.quotient.bound(x,1000n,h)))
  +c_eq = Equal.cong(U32,U32,v => U32.mod(v,10),q2,y2,eq2)
  +d_eq = Equal.trans(U32,d,q3,y3,mod.small(q3,eh),eq3)
  %Equal.sym(Bool,U32.is_zero(x),False{},T.nonzero.flag(x,nz)) :
    {B.Mag.group(T.low.stop(_,Nil{},T.low(3n,q1,Nil{}),a)) == x <> Nil{} : M.Limbs}
  Equal.trans(M.Limbs,B.Mag.group(group.pad(z1,z2,z3,a,b,c,d)),B.Mag.group(a <> b <> c <> d <> Nil{}),x <> Nil{},
    remove.pad(z1,z2,z3,a,b,c,d,padding(z1,z2,z3,q1,{==},{==},{==})),
    Equal.trans(M.Limbs,B.Mag.group(a <> b <> c <> d <> Nil{}),B.Mag.group(Digits.collect(D4.unpack(x),Nil{})),x <> Nil{},
      align(a,b,c,d,U32.mod(y2,10),y3,c_eq,d_eq),D4.group(x,Nil{},cap,ec,room)))
