import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-sub-proof.bend as Sub
import ./decimal-div-proof.bend as Digit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(left: Bool,+bd: U32,+bs: U32) -> U32:
  match left:
    case True{}: U32.sub(U32.add(bs,66),bd)
    case False{}: U32.sub(U32.sub(bd,bs),66)

def numerator(left: Bool,+d: List<&2,U32>,+s: U32) -> List<&2,U32>:
  match left:
    case True{}: F.Big.shl(d,s)
    case False{}: d

def denominator(left: Bool,+d: List<&2,U32>,+s: U32) -> List<&2,U32>:
  match left:
    case True{}: d
    case False{}: F.Big.shl(d,s)

def num_floor(left: Bool,+n: Nat,+k: Nat) -> Nat:
  Bool.pick(Nat,left,Nat.add(n,k),n)

def den_floor(left: Bool,+s: Nat,+k: Nat) -> Nat:
  Bool.pick(Nat,left,s,Nat.add(s,k))

type Gap<-left: Bool,-bd: U32,-bs: U32,-n: Nat,-s: Nat> is Data:
  Gap{shift: Nat,exact: {U32.to_nat(offset(left,bd,bs)) == shift : Nat},
    aligned: {num_floor(left,n,shift) == Nat.add(den_floor(left,s,shift),66n) : Nat}}

def add_width(+a: U32,+b: U32,+n: Nat,+m: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},
    ea: {U32.to_nat(a) == n : Nat},eb: {U32.to_nat(b) == m : Nat},fit: N.lt(Nat.add(n,m),cap)) ->
    {U32.to_nat(U32.add(a,b)) == Nat.add(n,m) : Nat}:
  +p = Nat.add(U32.to_nat(a),U32.to_nat(b))
  +z = Nat.add(n,m)
  +e : {p == z : Nat} =
    (%Equal.sym(Nat,U32.to_nat(a),n,ea) : {Nat.add(_,U32.to_nat(b)) == z : Nat}
     %Equal.sym(Nat,U32.to_nat(b),m,eb) : {Nat.add(n,_) == z : Nat}
     {==})
  Equal.trans(Nat,U32.to_nat(U32.add(a,b)),p,z,
    L.u32_add_nat(a,b,Big.below_word(p,cap,width,(%Equal.sym(Nat,p,z,e) : N.lt(_,cap); fit))),e)

def add_count(+bs: U32,+s: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},eq: {U32.to_nat(bs) == 1n+s : Nat},
    fit: N.lt(Nat.add(1n+s,66n),cap)) -> {U32.to_nat(U32.add(bs,66)) == Nat.add(1n+s,66n) : Nat}:
  add_width(bs,66,1n+s,66n,cap,width,eq,{==},fit)

def natural_flag(+a: U32,+b: U32) -> {U32.is_ge(a,b) == Cmp.is_ge(Nat.cmp(U32.to_nat(a),U32.to_nat(b))) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_ge,U32.cmp(a,b),Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b))

def exact_left(+bd: U32,+bs: U32,+n: Nat,+s: Nat,+delta: Nat,
    +ed: {U32.to_nat(bd) == 1n+n : Nat},+es: {U32.to_nat(U32.add(bs,66)) == Nat.add(1n+s,66n) : Nat},
    +h: N.le(n,Nat.add(s,66n)),+e: {delta == Nat.sub(Nat.add(s,66n),n) : Nat}) -> Gap<True{},bd,bs,n,s>:
  +u = U32.add(bs,66)
  +ok : N.le(U32.to_nat(bd),U32.to_nat(u)) =
    (%Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : N.le(_,U32.to_nat(u));
     %Equal.sym(Nat,U32.to_nat(u),Nat.add(1n+s,66n),es) : N.le(1n+n,_); h)
  +actual : {U32.to_nat(offset(True{},bd,bs)) == delta : Nat} =
    Equal.trans(Nat,U32.to_nat(U32.sub(u,bd)),Nat.sub(U32.to_nat(u),U32.to_nat(bd)),delta,L.u32_sub_nat(u,bd,ok),
      (%Equal.sym(Nat,U32.to_nat(u),Nat.add(1n+s,66n),es) : {Nat.sub(_,U32.to_nat(bd)) == delta : Nat}
       %Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : {Nat.sub(Nat.add(1n+s,66n),_) == delta : Nat}
       Equal.sym(Nat,delta,Nat.sub(Nat.add(s,66n),n),e)))
  +fits : {Nat.add(n,delta) == Nat.add(s,66n) : Nat} =
    (%Equal.sym(Nat,delta,Nat.sub(Nat.add(s,66n),n),e) : {Nat.add(n,_) == Nat.add(s,66n) : Nat};
     Equal.trans(Nat,Nat.add(n,Nat.sub(Nat.add(s,66n),n)),Nat.add(Nat.sub(Nat.add(s,66n),n),n),Nat.add(s,66n),
       N.add_comm(n,Nat.sub(Nat.add(s,66n),n)),N.sub_add_cancel(Nat.add(s,66n),n,h)))
  Gap{delta,actual,fits}

def right_sum(+n: Nat,+s: Nat,+m: Nat,+k: Nat,e: {Nat.add(m,s) == n : Nat},p: {Nat.add(k,66n) == m : Nat}) ->
    {n == Nat.add(Nat.add(s,k),66n) : Nat}:
  %e : {_ == Nat.add(Nat.add(s,k),66n) : Nat}
  %p : {Nat.add(_,s) == Nat.add(Nat.add(s,k),66n) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(k,66n),s),Nat.add(s,Nat.add(k,66n)),Nat.add(Nat.add(s,k),66n),
    N.add_comm(Nat.add(k,66n),s),Equal.sym(Nat,Nat.add(Nat.add(s,k),66n),Nat.add(s,Nat.add(k,66n)),N.add_assoc(s,k,66n)))

def exact_right(+bd: U32,+bs: U32,+n: Nat,+s: Nat,
    +ed: {U32.to_nat(bd) == 1n+n : Nat},+es: {U32.to_nat(bs) == 1n+s : Nat},+h: N.le(Nat.add(s,66n),n)) -> Gap<False{},bd,bs,n,s>:
  +sd = N.le_trans(s,Nat.add(s,66n),n,N.le_add_right(s,66n),h)
  +ok : N.le(U32.to_nat(bs),U32.to_nat(bd)) =
    (%Equal.sym(Nat,U32.to_nat(bs),1n+s,es) : N.le(_,U32.to_nat(bd));
     %Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : N.le(1n+s,_); sd)
  +m = Nat.sub(n,s)
  +w = U32.sub(bd,bs)
  +word = U32.to_nat(w)
  +e : {word == m : Nat} = Equal.trans(Nat,word,Nat.sub(U32.to_nat(bd),U32.to_nat(bs)),m,L.u32_sub_nat(bd,bs,ok),
    (%Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : {Nat.sub(_,U32.to_nat(bs)) == m : Nat};
     %Equal.sym(Nat,U32.to_nat(bs),1n+s,es) : {Nat.sub(1n+n,_) == m : Nat}; {==}))
  +can = Sub.remain(s,n,66n,h)
  +room : N.le(66n,word) = (%Equal.sym(Nat,word,m,e) : N.le(66n,_); can)
  +k = Nat.sub(m,66n)
  +shift = Equal.trans(Nat,U32.to_nat(U32.sub(w,66)),Nat.sub(word,66n),k,L.u32_sub_nat(w,66,room),
    Equal.cong(Nat,Nat,t => Nat.sub(t,66n),word,m,e))
  Gap{k,shift,right_sum(n,s,m,k,N.sub_add_cancel(n,s,sd),N.sub_add_cancel(m,66n,can))}

type Route<-bd: U32,-bs: U32,-n: Nat,-s: Nat> is Data:
  Route{left: Bool,guard: {U32.is_ge(U32.add(bs,66),bd) == left : Bool},gap: Gap<left,bd,bs,n,s>}

def branch(b: Bool,+bd: U32,+bs: U32,+n: Nat,+s: Nat,ed: {U32.to_nat(bd) == 1n+n : Nat},
    es: {U32.to_nat(bs) == 1n+s : Nat},e: {U32.to_nat(U32.add(bs,66)) == Nat.add(1n+s,66n) : Nat},
    cmp: {Cmp.is_ge(Nat.cmp(Nat.add(s,66n),n)) == b : Bool}) -> Gap<b,bd,bs,n,s>:
  match b:
    case True{}:
      +h = N.le_of_not_lt(Nat.add(s,66n),n,Digit.ge_case(Nat.cmp(Nat.add(s,66n),n),cmp))
      exact_left(bd,bs,n,s,Nat.sub(Nat.add(s,66n),n),ed,e,h,{==})
    case False{}:
      exact_right(bd,bs,n,s,ed,es,N.le_of_lt(Nat.add(s,66n),n,Digit.lt_case(Nat.cmp(Nat.add(s,66n),n),cmp)))

def route(+bd: U32,+bs: U32,+n: Nat,+s: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},+ed: {U32.to_nat(bd) == 1n+n : Nat},
    +es: {U32.to_nat(bs) == 1n+s : Nat},fit: N.lt(Nat.add(1n+s,66n),cap)) -> Route<bd,bs,n,s>:
  +a = U32.add(bs,66)
  +e = add_count(bs,s,cap,width,es,fit)
  +raw = Cmp.is_ge(Nat.cmp(U32.to_nat(a),U32.to_nat(bd)))
  +b = Cmp.is_ge(Nat.cmp(Nat.add(s,66n),n))
  +tag : {raw == b : Bool} =
    (%Equal.sym(Nat,U32.to_nat(a),Nat.add(1n+s,66n),e) : {Cmp.is_ge(Nat.cmp(_,U32.to_nat(bd))) == b : Bool}
     %Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : {Cmp.is_ge(Nat.cmp(Nat.add(1n+s,66n),_)) == b : Bool}
     {==})
  Route{b,Equal.trans(Bool,U32.is_ge(a,bd),raw,b,natural_flag(a,bd),tag),branch(b,bd,bs,n,s,ed,es,e,{==})}
