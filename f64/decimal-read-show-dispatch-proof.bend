import Base
import ./f64.bend as F
import ./decimal-render-fallback-proof.bend as Render
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-read-proof.bend as Read
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-rational-proof.bend as Rat
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-render-scanner-width-proof.bend as Width
import ./decimal-order-proof.bend as Canon
import ./decimal-special-replay-proof.bend as Special
import ./decimal-cache-edge-check-proof.bend as Flags
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def RoundTrip(+x: F.F64) -> Type:
  {F.F64.read(F.F64.show(x)) == Some{x} : Maybe<&2,F.F64>}

def neg(+h: U32) -> Bool: U32.is_ge(h,2147483648)
def finite_text(+h: U32,+l: U32) -> String:
  +e = Fields.exponent(h)
  +m = Sig.fraction(h)
  F.Sh.finite.pick(F.Fast.show(e,m,l),e,m,l)
def cell(+base: Nat,+h: U32,+l: U32) -> Sc.Ratio:
  Print.seed(base,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l))

def ValueAt(+base: Nat,+h: U32,+l: U32) -> Type:
  @+acc: F.Dec -> @+eb: U32 -> Canon.canonical(Read.coefficient(acc),base) -> Width.Width(base,acc) ->
  Mid.rational_at(Packed.parity(l),cell(base,h,l),Rat.num(base,acc,eb),Rat.den(eb)) ->
  {F.Rd.value(Bits.sign(h),Read.coefficient(acc),Count.nd(acc),eb) == F.F64{h,l} : F.F64}

def exact_word(+a: U32,+b: U32,e: {U32.is_eq(a,b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a,b,N.eq_of_is_eq(U32.to_nat(a),U32.to_nat(b),(%L.u32_is_eq_nat(a,b) : {_ == True{} : Bool}; e)))

def finite(+base: Nat,+h: U32,+l: U32,proof: Render.Reader<base,neg(h),finite_text(h,l),Packed.parity(l),cell(base,h,l)>,value: ValueAt(base,h,l)) ->
    {F.F64.read(F.Sh.sign(neg(h),finite_text(h,l))) == Some{F.F64{h,l}} : Maybe<&2,F.F64>}:
  Render.Reader{+acc,+eb,read,canonical,inside,width} = proof
  +v = F.Rd.value(F.u01(neg(h)),Read.coefficient(acc),Count.nd(acc),eb)
  +b = F.Rd.value(Bits.sign(h),Read.coefficient(acc),Count.nd(acc),eb)
  +x : F.F64 = F.F64{h,l}
  +same = Equal.cong(U32,F.F64,s => F.Rd.value(s,Read.coefficient(acc),Count.nd(acc),eb),F.u01(neg(h)),Bits.sign(h),Equal.sym(U32,Bits.sign(h),F.u01(neg(h)),U.sign(h)))
  Equal.trans(Maybe<&2,F.F64>,F.F64.read(F.Sh.sign(neg(h),finite_text(h,l))),Some{v},Some{x},read,
    Equal.cong(F.F64,Maybe<&2,F.F64>,t => Some{t},v,x,Equal.trans(F.F64,v,b,x,same,value(acc,eb,canonical,width,inside))))

def pack_at(+h: U32,+l: U32,+s: U32,+ex: U32,sign: {Bits.sign(h) == s : U32},expo: {Fields.exponent(h) == ex : U32},
    m: {Sig.fraction(h) == 0 : U32},lost: {l == 0 : U32}) -> {F.F64.pack(s,ex,0,0) == F.F64{h,l} : F.F64}:
  %sign : {F.F64.pack(_,ex,0,0) == F.F64{h,l} : F.F64}
  %expo : {F.F64.pack(Bits.sign(h),_,0,0) == F.F64{h,l} : F.F64}
  Equal.trans(F.F64,F.F64.pack(Bits.sign(h),Fields.exponent(h),0,0),F.F64{h,0},F.F64{h,l},
    Bits.exact(h,0,0,Equal.sym(U32,Sig.fraction(h),0,m)),
    Equal.cong(U32,F.F64,w => F.F64{h,w},0,l,Equal.sym(U32,l,0,lost)))

def zero_packed(sign: Bool) -> {F.F64.pack(F.u01(sign),0,0,0) == F.F64.zero.sign(F.u01(sign)) : F.F64}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def inf_packed(sign: Bool) -> {F.F64.pack(F.u01(sign),2047,0,0) == F.F64.inf.sign(F.u01(sign)) : F.F64}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def compared(+x: F.F64,+y: F.F64,eq: {x == y : F.F64},proof: RoundTrip(x)) -> RoundTrip(y):
  %eq : RoundTrip(_)
  proof

def special_at(+h: U32,+l: U32,+ex: U32,+x: F.F64,x_eq: {F.F64.pack(F.u01(neg(h)),ex,0,0) == x : F.F64},proof: RoundTrip(x),
    ee: {Fields.exponent(h) == ex : U32},fields: {U32.is_zero(Sig.fraction(h)) == True{} : Bool} & {U32.is_zero(l) == True{} : Bool}) -> RoundTrip(F.F64{h,l}):
  (mh,ll) = fields
  +p = F.F64.pack(F.u01(neg(h)),ex,0,0)
  compared(x,F.F64{h,l},Equal.trans(F.F64,x,p,F.F64{h,l},Equal.sym(F.F64,p,x,x_eq),
    pack_at(h,l,F.u01(neg(h)),ex,U.sign(h),ee,exact_word(Sig.fraction(h),0,mh),exact_word(l,0,ll))),proof)

def special(+h: U32,+l: U32,+ex: U32,+x: F.F64,x_eq: {F.F64.pack(F.u01(neg(h)),ex,0,0) == x : F.F64},proof: RoundTrip(x),
    ee: {Fields.exponent(h) == ex : U32},fraction: {Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)) == True{} : Bool}) -> RoundTrip(F.F64{h,l}):
  special_at(h,l,ex,x,x_eq,proof,ee,Flags.both(U32.is_zero(Sig.fraction(h)),U32.is_zero(l),fraction))

def infinity_fraction(q: Bool,+direct: {Bool.not(q) == False{} : Bool}) -> {q == True{} : Bool}:
  match q:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},Trunc.false_true(Equal.sym(Bool,True{},False{},direct)))

def infinity_at(+h: U32,+l: U32,+all: {U32.is_eq(Fields.exponent(h),2047) == True{} : Bool},nn: {F.F64.is_nan(F.F64{h,l}) == False{} : Bool}) -> RoundTrip(F.F64{h,l}):
  +q = Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l))
  +not_q : {Bool.not(q) == False{} : Bool} = (%all : {Bool.and(_,Bool.not(q)) == False{} : Bool}; nn)
  special(h,l,2047,F.F64.inf.sign(F.u01(neg(h))),inf_packed(neg(h)),Special.infinity(neg(h)),exact_word(Fields.exponent(h),2047,all),infinity_fraction(q,not_q))

def zero_pieces(+h: U32,+l: U32,fields: {U32.is_zero(Fields.exponent(h)) == True{} : Bool} &
    {Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)) == True{} : Bool}) -> RoundTrip(F.F64{h,l}):
  (ee,frac) = fields
  special(h,l,0,F.F64.zero.sign(F.u01(neg(h))),zero_packed(neg(h)),Special.zero(neg(h)),exact_word(Fields.exponent(h),0,ee),frac)

def zero_at(+h: U32,+l: U32,is_zero: {Packed.zero(h,l) == True{} : Bool}) -> RoundTrip(F.F64{h,l}):
  zero_pieces(h,l,Flags.both(U32.is_zero(Fields.exponent(h)),Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)),is_zero))

def finite_spelling(+h: U32,+l: U32,fin: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},nz: {Packed.zero(h,l) == False{} : Bool}) ->
    {F.F64.show(F.F64{h,l}) == F.Sh.sign(neg(h),finite_text(h,l)) : String}:
  %Equal.sym(Bool,U32.is_eq(Fields.exponent(h),2047),False{},fin) : {F.Sh.go(_,Packed.zero(h,l),neg(h),Fields.exponent(h),Sig.fraction(h),l) == F.Sh.sign(neg(h),finite_text(h,l)) : String}
  %Equal.sym(Bool,Packed.zero(h,l),False{},nz) : {F.Sh.go(False{},_,neg(h),Fields.exponent(h),Sig.fraction(h),l) == F.Sh.sign(neg(h),finite_text(h,l)) : String}
  {==}

def Finite(+h: U32,+l: U32) -> Type:
  {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool} -> {Packed.zero(h,l) == False{} : Bool} ->
  {F.F64.read(F.Sh.sign(neg(h),finite_text(h,l))) == Some{F.F64{h,l}} : Maybe<&2,F.F64>}

def choose(+h: U32,+l: U32,all: Bool,zero: Bool,+ex: {U32.is_eq(Fields.exponent(h),2047) == all : Bool},
    +part: {Packed.zero(h,l) == zero : Bool},nn: {F.F64.is_nan(F.F64{h,l}) == False{} : Bool},finish: Finite(h,l)) -> RoundTrip(F.F64{h,l}):
  match all zero:
    case True{} _: infinity_at(h,l,ex,nn)
    case False{} True{}: zero_at(h,l,part)
    case False{} False{}:
      +x : F.F64 = F.F64{h,l}
      +a = F.F64.show(x)
      +b = F.Sh.sign(neg(h),finite_text(h,l))
      Equal.trans(Maybe<&2,F.F64>,F.F64.read(a),F.F64.read(b),Some{x},Equal.cong(String,Maybe<&2,F.F64>,F.F64.read,a,b,finite_spelling(h,l,ex,part)),finish(ex,part))

def native(+h: U32,+l: U32,nn: {F.F64.is_nan(F.F64{h,l}) == False{} : Bool},finish: Finite(h,l)) -> RoundTrip(F.F64{h,l}):
  choose(h,l,U32.is_eq(Fields.exponent(h),2047),Packed.zero(h,l),{==},{==},nn,finish)
