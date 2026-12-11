import Base
import ./f64.bend as F
import ./trunc-direction-proof.bend as D
import ./trunc-order-bits.bend as B
import ./round-unit-shift-proof.bend as U
import ./high-order-proof.bend as H
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def step(negative: Bool) -> F.F64:
  match negative:
    case True{}: F.F64.neg(F.F64.one())
    case False{}: F.F64.one()

def step_parts(s: Bool) -> {F.unpack(F.F64.hi(step(s)),F.F64.lo(step(s))) == F.Parts{F.Fin{},F.u01(s),5119,F.W2{1048576,0}} : F.Parts}:
  match s:
    case True{}: {==}
    case False{}: {==}

def sign_scale(b: Bool) -> {L.scale(b,1n) == U32.to_nat(F.u01(b)) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def sign(+hi: U32) -> {U32.shrn(hi,31n) == F.u01(D.neg(hi)) : U32}:
  match hi:
    case U32{+w}:
      +t = U32.shrn(U32{w},31n)
      +b = B.top(31n,w)
      %Equal.sym(Bool,D.neg(U32{w}),U32.is_le(2147483648,U32{w}),B.ge_as_le(U32{w},2147483648)) : {t == F.u01(_) : U32}
      %Equal.sym(Bool,U32.is_le(2147483648,U32{w}),b,B.sign_ge(31n,w)) : {t == F.u01(_) : U32}
      L.u32_to_nat_inj(t,F.u01(b),Equal.trans(Nat,U32.to_nat(t),W.high(32n,31n,w),U32.to_nat(F.u01(b)),W.shrn_high(31n,U32{w}),
        Equal.trans(Nat,W.high(32n,31n,w),L.scale(b,1n),U32.to_nat(F.u01(b)),H.sign_value(31n,w),sign_scale(b))))

def exp_word(a: U32) -> U32:
  U32.and(U32.shrn(a,20n),2047)

def sig_word(a: U32) -> U32:
  U32.or(U32.and(a,1048575),1048576)

def normal_parts(+a: U32, +x: U32, +s: Bool, ex_all: {U32.is_eq(exp_word(a),2047) == False{} : Bool},
    ex_zero: {U32.is_zero(exp_word(a)) == False{} : Bool}, hsign: {U32.shrn(a,31n) == F.u01(s) : U32}) ->
    {F.unpack(a,x) == F.Parts{F.Fin{},F.u01(s),U32.add(exp_word(a),4096),F.W2{sig_word(a),x}} : F.Parts}:
  +e = exp_word(a)
  %Equal.sym(Bool,U32.is_eq(e,2047),False{},ex_all) : {F.unpack.special(_,U32.is_zero(e),e,a,x) == F.Parts{F.Fin{},F.u01(s),U32.add(e,4096),F.W2{sig_word(a),x}} : F.Parts}
  %Equal.sym(Bool,U32.is_zero(e),False{},ex_zero) : {F.unpack.sub(_,e,a,x) == F.Parts{F.Fin{},F.u01(s),U32.add(e,4096),F.W2{sig_word(a),x}} : F.Parts}
  Equal.cong(U32,F.Parts,w => F.Parts{F.Fin{},w,U32.add(e,4096),F.W2{sig_word(a),x}},U32.shrn(a,31n),F.u01(s),hsign)

def eq_sign(s: Bool) -> {U32.is_eq(F.u01(s),F.u01(s)) == True{} : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

def nz_word(+a: U32, x: U32, h: {U32.is_zero(a) == False{} : Bool}) -> {F.W2.nz(F.W2{a,x}) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(a),False{},h) : {Bool.not(Bool.and(_,U32.is_zero(x))) == True{} : Bool}
  {==}

def lo_no_lt(go: Bool, +x: U32) -> {F.mag.eq(go,x,0) == False{} : Bool}:
  match go:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,U32.is_lt(x,0),Nat.is_lt(U32.to_nat(x),0n),L.u32_is_lt_nat(x,0)) : {_ == False{} : Bool}
      N.not_lt_of_le(0n,U32.to_nat(x),N.zero_le(U32.to_nat(x)))

def ord_equal(go: Bool, +a: U32, +x: U32, h: {U32.is_lt(a,1048576) == False{} : Bool}) ->
    {F.mag.same(go,F.W2{a,x},F.W2{1048576,0}) == False{} : Bool}:
  match go:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,U32.is_lt(a,1048576),False{},h) : {F.mag.hi(_,U32.is_eq(a,1048576),x,0) == False{} : Bool}
      lo_no_lt(U32.is_eq(a,1048576),x)

def alignment(+s: U32, +e: U32, +a: U32, +x: U32, +d: U32, h: N.lt(U32.to_nat(d),53n)) ->
    {F.add.de(True{},s,e,F.W2{a,x},d,F.W2{1048576,0}) ==
      F.add.pair(True{},s,e,F.W4{a,x,0,0},U.unit_shift(U32.to_nat(d))) : F.F64}:
  Equal.cong(F.W4 & Bool,F.F64,v => F.add.pair(True{},s,e,F.W4{a,x,0,0},v),F.W4.shr(F.W4{1048576,0,0,0},d),U.unit_shift(U32.to_nat(d)),U.exact(d,h))

def start(s: Bool, +t: U32, +x: U32) ->
    {F.F64.add(F.F64{t,x},step(s)) ==
      F.add.both(F.F64{t,x},step(s),F.unpack(t,x),F.unpack(F.F64.hi(step(s)),F.F64.lo(step(s)))) : F.F64}:
  match s:
    case True{}: {==}
    case False{}: {==}

def from_normal(+s: Bool, +a: U32, +x: U32, +t: U32, +f: U32, +e: U32,
    hp: {F.unpack(t,x) == F.Parts{F.Fin{},F.u01(s),e,F.W2{a,x}} : F.Parts},
    nz: {U32.is_zero(a) == False{} : Bool}, ha: {U32.is_lt(a,1048576) == False{} : Bool},
    he: {U32.is_lt(e,5119) == False{} : Bool}, hf: {U32.sub(e,5119) == f : U32}, h: N.lt(U32.to_nat(f),53n)) ->
    {F.F64.add(F.F64{t,x},step(s)) == F.add.pair(True{},F.u01(s),e,F.W4{a,x,0,0},U.unit_shift(U32.to_nat(f))) : F.F64}:
  +v = {F.F64{t,x} : F.F64}
  +p = {F.Parts{F.Fin{},F.u01(s),e,F.W2{a,x}} : F.Parts}
  +q = {F.Parts{F.Fin{},F.u01(s),5119,F.W2{1048576,0}} : F.Parts}
  +goal = F.add.pair(True{},F.u01(s),e,F.W4{a,x,0,0},U.unit_shift(U32.to_nat(f)))
  %Equal.sym(F.F64,F.F64.add(v,step(s)),F.add.both(v,step(s),F.unpack(t,x),F.unpack(F.F64.hi(step(s)),F.F64.lo(step(s)))),start(s,t,x)) :
    {_ == goal : F.F64}
  %Equal.sym(F.Parts,F.unpack(t,x),p,hp) : {F.add.both(v,step(s),_,F.unpack(F.F64.hi(step(s)),F.F64.lo(step(s)))) == goal : F.F64}
  %Equal.sym(F.Parts,F.unpack(F.F64.hi(step(s)),F.F64.lo(step(s))),q,step_parts(s)) : {F.add.both(v,step(s),p,_) == goal : F.F64}
  %Equal.sym(Bool,F.W2.nz(F.W2{a,x}),True{},nz_word(a,x,nz)) :
    {F.add.fin.z(_,True{},v,step(s),F.u01(s),e,F.W2{a,x},F.u01(s),5119,F.W2{1048576,0}) == goal : F.F64}
  +sw : {F.mag.lt(e,F.W2{a,x},5119,F.W2{1048576,0}) == False{} : Bool} =
    (%Equal.sym(Bool,U32.is_lt(e,5119),False{},he) : {F.mag.exp(_,U32.is_eq(e,5119),F.W2{a,x},F.W2{1048576,0}) == False{} : Bool};
      ord_equal(U32.is_eq(e,5119),a,x,ha))
  %Equal.sym(Bool,F.mag.lt(e,F.W2{a,x},5119,F.W2{1048576,0}),False{},sw) :
    {F.add.ord(_,F.u01(s),e,F.W2{a,x},F.u01(s),5119,F.W2{1048576,0}) == goal : F.F64}
  %Equal.sym(Bool,U32.is_eq(F.u01(s),F.u01(s)),True{},eq_sign(s)) :
    {F.add.de(_,F.u01(s),e,F.W2{a,x},U32.sub(e,5119),F.W2{1048576,0}) == goal : F.F64}
  %Equal.sym(U32,U32.sub(e,5119),f,hf) : {F.add.de(True{},F.u01(s),e,F.W2{a,x},_,F.W2{1048576,0}) == goal : F.F64}
  alignment(F.u01(s),e,a,x,f,h)
