import Base
import ./f64.bend as F
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def carry_flag(q: Bool, +r: Nat, +a: Nat, +b: Nat, +m: Nat,
    hb: N.lt(b,m), e: {Nat.add(r,L.scale(q,m)) == Nat.add(a,b) : Nat}) -> {Nat.is_lt(r,a) == q : Bool}:
  match q:
    case False{}:
      +eq = Equal.trans(Nat,r,Nat.add(r,0n),Nat.add(a,b),N.add_zero_sym(r),e)
      %Equal.sym(Nat,r,Nat.add(a,b),eq) : {Nat.is_lt(_,a) == False{} : Bool}
      N.not_lt_of_le(a,Nat.add(a,b),N.le_add_right(a,b))
    case True{}:
      N.lt_of_add_lt_add_right(r,a,m,L.lt_rw(Nat.add(r,m),Nat.add(a,b),Nat.add(a,m),e,N.add_lt_add_left(b,m,a,hb)))

def with_flag(q: Bool, +m: Nat, +a: Nat, +b: Nat, +r: Nat, hb: N.lt(b,m),
    +e: {Nat.add(r,L.scale(q,m)) == Nat.add(a,b) : Nat}) ->
    {Nat.add(r,L.scale(Nat.is_lt(r,a),m)) == Nat.add(a,b) : Nat}:
  %Equal.sym(Bool,Nat.is_lt(r,a),q,carry_flag(q,r,a,b,m,hb,e)) : {Nat.add(r,L.scale(_,m)) == Nat.add(a,b) : Nat}
  e

def remainder_case(small: Bool, +m: Nat, +a: Nat, +b: Nat, +r: Nat,
    ha: N.lt(a,m), +hb: N.lt(b,m), h: {Nat.is_lt(Nat.add(a,b),m) == small : Bool},
    modded: {r == Nat.mod(Nat.add(a,b),m) : Nat}) ->
    {Nat.add(r,L.scale(Nat.is_lt(r,a),m)) == Nat.add(a,b) : Nat}:
  match small:
    case True{}:
      +s = Nat.add(a,b)
      +eq = Equal.trans(Nat,r,Nat.mod(s,m),s,modded,N.mod_eq_of_lt(s,m,h))
      with_flag(False{},m,a,b,r,hb,Equal.trans(Nat,Nat.add(r,0n),r,s,N.add_zero(r),eq))
    case False{}:
      +s = Nat.add(a,b)
      +d = Nat.sub(s,m)
      +split = N.sub_add_cancel(s,m,N.le_of_not_lt(s,m,h))
      +room = N.lt_of_add_lt_add_right(d,m,m,L.lt_rw(Nat.add(d,m),s,Nat.add(m,m),split,N.add_lt_add(a,b,m,m,ha,hb)))
      +e = Equal.trans(Nat,r,Nat.mod(s,m),d,modded,Equal.sym(Nat,d,Nat.mod(s,m),L.add_mod_carry(True{},d,m,s,split,room)))
      with_flag(True{},m,a,b,r,hb,Equal.trans(Nat,Nat.add(r,m),Nat.add(d,m),s,Equal.cong(Nat,Nat,v => Nat.add(v,m),r,d,e),split))

def lift_sum(+m: Nat, +a: Nat, +b: Nat, +r: Nat, +q: Bool,
    ha: N.lt(a,m), hb: N.lt(b,m), modded: {r == Nat.mod(Nat.add(a,b),m) : Nat}, cmp: {q == Nat.is_lt(r,a) : Bool}) ->
    {Nat.add(r,L.scale(q,m)) == Nat.add(a,b) : Nat}:
  %Equal.sym(Bool,q,Nat.is_lt(r,a),cmp) : {Nat.add(r,L.scale(_,m)) == Nat.add(a,b) : Nat}
  remainder_case(Nat.is_lt(Nat.add(a,b),m),m,a,b,r,ha,hb,{==},modded)

def sum_exact(+a: U32, +b: U32) ->
    {Nat.add(U32.to_nat(U32.add(a,b)),L.scale(U32.is_lt(U32.add(a,b),a),L.pow2(32n))) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +w = U32.add(a,b)
  lift_sum(L.pow2(32n),U32.to_nat(a),U32.to_nat(b),U32.to_nat(w),U32.is_lt(w,a),
    L.u32_to_nat_lt(a),L.u32_to_nat_lt(b),L.u32_add_mod(a,b),L.u32_is_lt_nat(w,a))

def carry_nat(s: Bool) -> {U32.to_nat(F.u01(s)) == L.b2n(s) : Nat}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def cannot_both(+m: Nat, +a: Nat, +b: Nat, +c: Nat, +r: Nat, +s: Nat,
    ha: N.lt(a,m), hb: N.lt(b,m), hc: N.le(c,1n), er: {Nat.add(r,m) == Nat.add(a,b) : Nat}, es: {Nat.add(s,m) == Nat.add(r,c) : Nat}) -> Empty:
  +rlt = carry_flag(True{},r,a,b,m,hb,er)
  +step = N.lt_of_le_of_lt(1n+r,a,m,N.succ_le_of_lt(r,a,rlt),ha)
  +rs : N.lt(Nat.add(r,1n),m) = (%Equal.sym(Nat,Nat.add(r,1n),1n+r,N.add_comm(r,1n)) : N.lt(_,m); step)
  +sum = N.lt_of_le_of_lt(Nat.add(r,c),Nat.add(r,1n),m,N.add_le_add_left(c,1n,r,hc),rs)
  N.lt_irrefl(m)(N.lt_of_le_of_lt(m,Nat.add(s,m),m,N.le_add_left(m,s),L.lt_rw(Nat.add(s,m),Nat.add(r,c),m,es,sum)))

def scale_join(q: Bool, p: Bool, +m: Nat, +a: Nat, +b: Nat, +c: Nat, +r: Nat, +s: Nat,
    ha: N.lt(a,m), hb: N.lt(b,m), hc: N.le(c,1n),
    er: {Nat.add(r,L.scale(q,m)) == Nat.add(a,b) : Nat},
    es: {Nat.add(s,L.scale(p,m)) == Nat.add(r,c) : Nat}) ->
    {L.scale(Bool.or(q,p),m) == Nat.add(L.scale(p,m),L.scale(q,m)) : Nat}:
  match q p:
    case False{} False{}:
      {==}
    case False{} True{}:
      N.add_zero_sym(m)
    case True{} False{}:
      {==}
    case True{} True{}:
      Empty.absurd({m == Nat.add(m,m) : Nat},cannot_both(m,a,b,c,r,s,ha,hb,hc,er,es))

def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)) : {_ == Nat.add(Nat.add(a,c),b) : Nat}
  %Equal.sym(Nat,Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),b) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,c),b),Nat.add(a,Nat.add(c,b)),N.add_assoc(a,c,b))

def combine(+q: Bool, +p: Bool, +m: Nat, +a: Nat, +b: Nat, +c: Nat, +r: Nat, +s: Nat,
    ha: N.lt(a,m), hb: N.lt(b,m), hc: N.le(c,1n),
    +er: {Nat.add(r,L.scale(q,m)) == Nat.add(a,b) : Nat},
    +es: {Nat.add(s,L.scale(p,m)) == Nat.add(r,c) : Nat}) ->
    {Nat.add(s,L.scale(Bool.or(q,p),m)) == Nat.add(Nat.add(a,b),c) : Nat}:
  +x = L.scale(p,m)
  +y = L.scale(q,m)
  %Equal.sym(Nat,L.scale(Bool.or(q,p),m),Nat.add(x,y),scale_join(q,p,m,a,b,c,r,s,ha,hb,hc,er,es)) :
    {Nat.add(s,_) == Nat.add(Nat.add(a,b),c) : Nat}
  %N.add_assoc(s,x,y) : {_ == Nat.add(Nat.add(a,b),c) : Nat}
  %Equal.sym(Nat,Nat.add(s,x),Nat.add(r,c),es) : {Nat.add(_,y) == Nat.add(Nat.add(a,b),c) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(r,c),y),Nat.add(Nat.add(r,y),c),add_swap(r,c,y)) : {_ == Nat.add(Nat.add(a,b),c) : Nat}
  Equal.cong(Nat,Nat,v => Nat.add(v,c),Nat.add(r,y),Nat.add(a,b),er)

def decoded(base: Nat, l: F.Limb) -> Nat:
  match l:
    case F.Limb{s,c}:
      Nat.add(U32.to_nat(s),Nat.mul(U32.to_nat(c),base))

def scale_carry(q: Bool, +m: Nat) -> {Nat.mul(U32.to_nat(F.u01(q)),m) == L.scale(q,m) : Nat}:
  match q:
    case False{}:
      {==}
    case True{}:
      N.add_zero(m)

def exact_at(+m: Nat, +a: U32, +b: U32, +c: U32,
    ha: N.lt(U32.to_nat(a),m), hb: N.lt(U32.to_nat(b),m), hc: N.le(U32.to_nat(c),1n),
    er: {Nat.add(U32.to_nat(U32.add(a,b)),L.scale(U32.is_lt(U32.add(a,b),a),m)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat},
    es: {Nat.add(U32.to_nat(U32.add(U32.add(a,b),c)),L.scale(U32.is_lt(U32.add(U32.add(a,b),c),U32.add(a,b)),m)) == Nat.add(U32.to_nat(U32.add(a,b)),U32.to_nat(c)) : Nat}) ->
    {decoded(m,F.Limb.add(a,b,c)) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}:
  +r = U32.add(a,b)
  +s = U32.add(r,c)
  +q = U32.is_lt(r,a)
  +p = U32.is_lt(s,r)
  %Equal.sym(Nat,Nat.mul(U32.to_nat(F.u01(Bool.or(q,p))),m),L.scale(Bool.or(q,p),m),scale_carry(Bool.or(q,p),m)) :
    {Nat.add(U32.to_nat(s),_) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}
  combine(q,p,m,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(r),U32.to_nat(s),
    ha,hb,hc,er,es)

def exact(+a: U32, +b: U32, +c: U32, h: N.le(U32.to_nat(c),1n)) ->
    {decoded(L.pow2(32n),F.Limb.add(a,b,c)) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}:
  exact_at(L.pow2(32n),a,b,c,L.u32_to_nat_lt(a),L.u32_to_nat_lt(b),h,sum_exact(a,b),sum_exact(U32.add(a,b),c))
