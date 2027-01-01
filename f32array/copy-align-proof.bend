import Base
import ./packed-proof.bend as B
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def BitsZero(+a: Bool,+b: Bool,+c: Bool) -> Type:
  {a == False{} : Bool} & {b == False{} : Bool} & {c == False{} : Bool}

def low_zero(a: Bool,b: Bool,c: Bool,h: {Nat.is_eq(G.lane3(a,b,c),0n) == True{} : Bool}) -> BitsZero(a,b,c):
  match a b c:
    case False{} False{} False{}: ({==},({==},{==}))
    case False{} False{} True{}: Empty.absurd(BitsZero(False{},False{},True{}),P.ft(h))
    case False{} True{} False{}: Empty.absurd(BitsZero(False{},True{},False{}),P.ft(h))
    case False{} True{} True{}: Empty.absurd(BitsZero(False{},True{},True{}),P.ft(h))
    case True{} False{} False{}: Empty.absurd(BitsZero(True{},False{},False{}),P.ft(h))
    case True{} False{} True{}: Empty.absurd(BitsZero(True{},False{},True{}),P.ft(h))
    case True{} True{} False{}: Empty.absurd(BitsZero(True{},True{},False{}),P.ft(h))
    case True{} True{} True{}: Empty.absurd(BitsZero(True{},True{},True{}),P.ft(h))

def left_zero(a: Bool,b: Bool,h: {Bool.or(a,b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: h

def right_zero(a: Bool,b: Bool,h: {Bool.or(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}: h
    case True{}: Empty.absurd({b == False{} : Bool},P.ft(Equal.sym(Bool,True{},False{},h)))

def lane_zero(+a: Bool,+b: Bool,+c: Bool,h: BitsZero(a,b,c)) -> {G.lane3(a,b,c) == 0n : Nat}:
  match h:
    case Tuple{ea,Tuple{eb,ec}}:
      %Equal.sym(Bool,a,False{},ea) : {G.lane3(_,b,c) == 0n : Nat}
      %Equal.sym(Bool,b,False{},eb) : {G.lane3(False{},_,c) == 0n : Nat}
      %Equal.sym(Bool,c,False{},ec) : {G.lane3(False{},False{},_) == 0n : Nat}
      {==}

def left_bits(+a: Bool,+b: Bool,+c: Bool,+x: Bool,+y: Bool,+z: Bool,
  h: BitsZero(Bool.or(a,x),Bool.or(b,y),Bool.or(c,z))) -> BitsZero(a,b,c):
  (e,rest) = h
  (f,g) = rest
  (left_zero(a,x,e),(left_zero(b,y,f),left_zero(c,z,g)))

def right_bits(+a: Bool,+b: Bool,+c: Bool,+x: Bool,+y: Bool,+z: Bool,
  h: BitsZero(Bool.or(a,x),Bool.or(b,y),Bool.or(c,z))) -> BitsZero(x,y,z):
  (e,rest) = h
  (f,g) = rest
  (right_zero(a,x,e),(right_zero(b,y,f),right_zero(c,z,g)))

def separate(+a: Bool,+b: Bool,+c: Bool,+x: Bool,+y: Bool,+z: Bool,
  +h: {Nat.is_eq(G.lane3(Bool.or(a,x),Bool.or(b,y),Bool.or(c,z)),0n) == True{} : Bool}) ->
  {G.lane3(a,b,c) == 0n : Nat} & {G.lane3(x,y,z) == 0n : Nat}:
  (lane_zero(a,b,c,left_bits(a,b,c,x,y,z,low_zero(Bool.or(a,x),Bool.or(b,y),Bool.or(c,z),h))),
   lane_zero(x,y,z,right_bits(a,b,c,x,y,z,low_zero(Bool.or(a,x),Bool.or(b,y),Bool.or(c,z),h))))

def word_offsets(+s: U32,+d: U32,h: {U32.is_eq(B.offset(U32.or(s,d)),0) == True{} : Bool}) ->
  {U32.to_nat(B.offset(s)) == 0n : Nat} & {U32.to_nat(B.offset(d)) == 0n : Nat}:
  match s d:
    case U32{WCon{+a,WCon{+b,WCon{+c,+t}}}} U32{WCon{+x,WCon{+y,WCon{+z,+u}}}}:
      +p = Bool.or(a,x)
      +q = Bool.or(b,y)
      +r = Bool.or(c,z)
      +ss : U32 = U32{WCon{a,WCon{b,WCon{c,t}}}}
      +dd : U32 = U32{WCon{x,WCon{y,WCon{z,u}}}}
      +ox = B.offset(U32.or(ss,dd))
      h1 : {Nat.is_eq(U32.to_nat(ox),0n) == True{} : Bool} = (%B.word_eq(ox,0) : {_ == True{} : Bool}; h)
      hz : {Nat.is_eq(G.lane3(p,q,r),0n) == True{} : Bool} =
        (%G.and3_value(p,q,r,Word.or(29n,t,u)) : {Nat.is_eq(_,0n) == True{} : Bool}; h1)
      %Equal.sym(Nat,U32.to_nat(B.offset(ss)),G.lane3(a,b,c),G.and3_value(a,b,c,t)) :
        ({_ == 0n : Nat} & {U32.to_nat(B.offset(dd)) == 0n : Nat})
      %Equal.sym(Nat,U32.to_nat(B.offset(dd)),G.lane3(x,y,z),G.and3_value(x,y,z,u)) :
        ({G.lane3(a,b,c) == 0n : Nat} & {_ == 0n : Nat})
      separate(a,b,c,x,y,z,hz)

def width(+i: U32,h: {U32.to_nat(B.offset(i)) == 0n : Nat}) -> {U32.to_nat(i) == Nat.mul(8n,U32.to_nat(B.slot(i))) : Nat}:
  +q = Nat.mul(8n,U32.to_nat(B.slot(i)))
  +r = U32.to_nat(B.offset(i))
  Equal.trans(Nat,U32.to_nat(i),Nat.add(q,r),q,G.split3(i),
    Equal.trans(Nat,Nat.add(q,r),Nat.add(q,0n),q,Equal.cong(Nat,Nat,x => Nat.add(q,x),r,0n,h),N.add_zero(q)))

def ceil(+n: Nat) -> Nat: Nat.div(Nat.add(n,7n),8n)

def ceil_shift(+s: Nat,+n: Nat) -> {ceil(Nat.add(Nat.mul(8n,s),n)) == Nat.add(s,ceil(n)) : Nat}:
  +base = Nat.mul(8n,s)
  +end = Nat.add(n,7n)
  Equal.trans(Nat,ceil(Nat.add(base,n)),Nat.div(Nat.add(base,end),8n),Nat.add(s,ceil(n)),
    Equal.cong(Nat,Nat,i => Nat.div(i,8n),Nat.add(Nat.add(base,n),7n),Nat.add(base,end),N.add_assoc(base,n,7n)),
    Equal.trans(Nat,Nat.div(Nat.add(base,end),8n),Nat.div(Nat.add(end,base),8n),Nat.add(s,ceil(n)),
      Equal.cong(Nat,Nat,i => Nat.div(i,8n),Nat.add(base,end),Nat.add(end,base),N.add_comm(base,end)),
      Equal.trans(Nat,Nat.div(Nat.add(end,base),8n),Nat.add(ceil(n),s),Nat.add(s,ceil(n)),N.add_mul_div_left(end,s,7n),N.add_comm(ceil(n),s))))
