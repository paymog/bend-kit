import Base
import ./json-number-packed-miss-proof.bend as Bad
import ./json-number-boundary-proof.bend as Boundary
import ./json-number-grammar-proof.bend as G
import ./json-number-input-proof.bend as Syntax
import ./json-number-string-proof.bend as Text
import ./json-ascii-dispatch-proof.bend as Wire
import ./json-valid.bend as Domain
import ./json.bend as J
import ./json-keyword-match-proof.bend as Match
import ../encoding/utf8-spec.bend as Utf8
import ../json/hub/number-scan-proof.bend as Hub
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def step(+c: U32,+t: List<&2,U32>,+st: U32,+next: U32,+r: List<&2,U32>,eq: {Ref.num.trans(st,c) == next : U32},
    ok: {U32.is_eq(next,99) == False{} : Bool},tail: Bad.Missing(t,next,r)) -> Bad.Missing(c <> t,st,r):
  %Equal.sym(U32,Ref.num.trans(st,c),next,eq) : Sigma<&2,&2,{U32.is_eq(_,99) == False{} : Bool},_ => Bad.Missing(t,_,r)>
  (ok,tail)

def digits(ds: List<&2,U32>,+t: List<&2,U32>,+st: U32,+r: List<&2,U32>,+loop: {Config.loop(st) == True{} : Bool},
    +ok: {U32.is_eq(st,99) == False{} : Bool},xs: Scan.Oks(~Ref.digit,ds),tail: Bad.Missing(t,st,r)) -> Bad.Missing(List.append(&2,U32,ds,t),st,r):
  match ds:
    case Nil{}: tail
    case Con{+c,+more}:
      (h,b) = xs
      step(c,List.append(&2,U32,more,t),st,st,r,Hub.stay(st,c,loop,h),ok,digits(more,t,st,r,loop,ok,b,tail))

def integer(i: G.Integer,+negative: Bool,+t: List<&2,U32>,+r: List<&2,U32>,
    tail: Bad.Missing(t,G.int_state(Boundary.is_zero(i)),r)) -> Bad.Missing(G.integer(i,t),G.entry(negative),r):
  match i:
    case G.IntZero{}: step(48,t,G.entry(negative),2,r,G.int_zero(negative),{==},tail)
    case G.Nonzero{+c,+ds,ok,nz,more}:
      step(c,List.append(&2,U32,ds,t),G.entry(negative),3,r,G.int_first(negative,c,ok,nz),{==},digits(ds,t,3,r,{==},{==},more,tail))

def signed(n: Bool,+i: G.Integer,+t: List<&2,U32>,+r: List<&2,U32>,
    tail: Bad.Missing(t,G.int_state(Boundary.is_zero(i)),r)) -> Bad.Missing(G.signed(n,i,t),0,r):
  match n:
    case False{}: integer(i,False{},t,r,tail)
    case True{}: step(45,G.integer(i,t),0,1,r,{==},{==},integer(i,True{},t,r,tail))

def after_dot(+c: U32,no: {Ref.digit(c) == False{} : Bool}) -> {99 == Ref.num.trans(4,c) : U32}:
  %Equal.sym(Bool,Ref.digit(c),False{},no) : {99 == Bool.pick(U32,_,5,Bool.pick(U32,Bool.and(J.is_e(c),False{}),6,99)) : U32}
  %Equal.sym(Bool,Bool.and(J.is_e(c),False{}),False{},Match.and_false(J.is_e(c))) : {99 == Bool.pick(U32,_,6,99) : U32}
  {==}

def dot(+neg: Bool,+i: G.Integer,+s: String,valid: Utf8.scalars(s),no: Text.no_digit(s)) ->
    Bad.Missing(G.signed(neg,i,46 <> Nil{}),0,Domain.codes(Utf8.encode(s))):
  +r = Domain.codes(Utf8.encode(s))
  +st = G.int_state(Boundary.is_zero(i))
  signed(neg,i,46 <> Nil{},r,step(46,Nil{},st,4,r,G.point(Boundary.is_zero(i)),{==},
    ({==},Boundary.next(r,4,after_dot(Wire.wire_head(s),Boundary.wire_digit(s,valid,no))))))

def no_high_sign(+c: U32,+high: N.le(128n,U32.to_nat(c))) -> {J.is_sign(c) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(c,43),False{},Wire.u32_ascii_ne(c,43,high,{==})) : {Bool.or(_,U32.is_eq(c,45)) == False{} : Bool}
  Wire.u32_ascii_ne(c,45,high,{==})

def sign_false(s: String,stop: Syntax.no_sign(s)) -> {J.is_sign(Wire.first(s)) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: stop

def wire_sign(+s: String,valid: Utf8.scalars(s),stop: Syntax.no_sign(s)) -> {J.is_sign(Wire.wire_head(s)) == False{} : Bool}:
  %Equal.sym(Bool,J.is_sign(Wire.wire_head(s)),J.is_sign(Wire.first(s)),Wire.transport(~J.is_sign,~no_high_sign,s,valid)) : {_ == False{} : Bool}
  sign_false(s,stop)

def after_e(+c: U32,no: {Ref.digit(c) == False{} : Bool},sign: {J.is_sign(c) == False{} : Bool}) -> {99 == Ref.num.trans(6,c) : U32}:
  %Equal.sym(Bool,J.is_sign(c),False{},sign) : {99 == Bool.pick(U32,_,7,Bool.pick(U32,Ref.digit(c),8,99)) : U32}
  %Equal.sym(Bool,Ref.digit(c),False{},no) : {99 == Bool.pick(U32,_,8,99) : U32}
  {==}

def sign_bytes(sig: G.Sign) -> List<&2,U32>:
  match sig:
    case G.Unsigned{}: Nil{}
    case G.Plus{}: 43 <> Nil{}
    case G.Minus{}: 45 <> Nil{}

def sign(sig: G.Sign,+s: String,+valid: Utf8.scalars(s),stop: Syntax.sign_stop(sig,s),no: Text.no_digit(s)) ->
    Bad.Missing(sign_bytes(sig),6,Domain.codes(Utf8.encode(s))):
  match sig:
    case G.Unsigned{}:
      +r = Domain.codes(Utf8.encode(s))
      +c = Wire.wire_head(s)
      ({==},Boundary.next(r,6,after_e(c,Boundary.wire_digit(s,valid,no),wire_sign(s,valid,stop))))
    case G.Plus{}:
      +r = Domain.codes(Utf8.encode(s))
      step(43,Nil{},6,7,r,{==},{==},({==},Boundary.next(r,7,Boundary.at_exponent(Wire.wire_head(s),Boundary.wire_digit(s,valid,no)))))
    case G.Minus{}:
      +r = Domain.codes(Utf8.encode(s))
      step(45,Nil{},6,7,r,{==},{==},({==},Boundary.next(r,7,Boundary.at_exponent(Wire.wire_head(s),Boundary.wire_digit(s,valid,no)))))

def with_letter(l: G.Letter,+m: G.Mantissa,+tail: List<&2,U32>,+r: List<&2,U32>,bad: Bad.Missing(tail,6,r)) ->
    Bad.Missing(Syntax.lead_letter(l) <> tail,G.state(m),r):
  match l:
    case G.Lower{}: step(101,tail,G.state(m),6,r,G.exp_enter(m,G.Lower{}),{==},bad)
    case G.Upper{}: step(69,tail,G.state(m),6,r,G.exp_enter(m,G.Upper{}),{==},bad)

def fraction_digits(d: G.Digits,+tail: List<&2,U32>,+r: List<&2,U32>,after: Bad.Missing(tail,5,r)) ->
    Bad.Missing(G.digits(d,tail),4,r):
  G.Digits{+c,+ds,ok,more} = d
  step(c,List.append(&2,U32,ds,tail),4,5,r,Boundary.fraction_digit(c,ok),{==},digits(ds,tail,5,r,{==},{==},more,after))

def fraction(f: G.Fraction,+z: Bool,+tail: List<&2,U32>,+r: List<&2,U32>,
    after: Bad.Missing(tail,G.state(Boundary.mantissa(f,z)),r)) -> Bad.Missing(G.fraction(f,tail),G.int_state(z),r):
  match f z:
    case G.NoFraction{} True{}: after
    case G.NoFraction{} False{}: after
    case G.Fraction{+d} True{}: step(46,G.digits(d,tail),2,4,r,{==},{==},fraction_digits(d,tail,r,after))
    case G.Fraction{+d} False{}: step(46,G.digits(d,tail),3,4,r,{==},{==},fraction_digits(d,tail,r,after))

def exponent(+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,valid: Utf8.scalars(s),
    stop: Syntax.sign_stop(sig,s),no: Text.no_digit(s)) ->
    Bad.Missing(G.signed(neg,i,G.fraction(f,Syntax.lead_letter(l) <> sign_bytes(sig))),0,Domain.codes(Utf8.encode(s))):
  +z = Boundary.is_zero(i)
  +r = Domain.codes(Utf8.encode(s))
  +tail : List<&2,U32> = Syntax.lead_letter(l) <> sign_bytes(sig)
  signed(neg,i,G.fraction(f,tail),r,fraction(f,z,tail,r,
    with_letter(l,Boundary.mantissa(f,z),sign_bytes(sig),r,sign(sig,s,valid,stop,no))))
