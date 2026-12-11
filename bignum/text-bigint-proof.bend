import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-magnitude-proof.bend as Text
import ./text-top-proof.bend as Top
import ./order-proof.bend as O
import ./text-ascii-proof.bend as Ascii
import ./norm-top-proof.bend as Disjoint
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sign.ok(x: B.BigInt) -> Data:
  match x:
    case B.BigInt{s,Nil{}}: {s == False{} : Bool}
    case B.BigInt{s,h <> t}: Unit

def Canonical(+x: B.BigInt) -> Data:
  +Sigma<M.Canonical(x),_ => sign.ok(x)>

def cons.keep(+x: U32,+t: M.Limbs,h: M.top.ok(x <> t)) -> {B.Mag.cons(x,t) == x <> t : M.Limbs}:
  match t:
    case Nil{}:
      %Equal.sym(Bool,U32.is_zero(x),False{},Top.nonzero.flag(x,h)) : {B.Mag.lone(_,x) == x <> Nil{} : M.Limbs}
      {==}
    case y <> ys: {==}

def norm.keep(+xs: M.Limbs,+h: M.top.ok(xs)) -> {B.Mag.norm(xs) == xs : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      Equal.trans(M.Limbs,B.Mag.norm(x <> t),B.Mag.cons(x,t),x <> t,
        Equal.cong(M.Limbs,M.Limbs,v => B.Mag.cons(x,v),B.Mag.norm(t),t,norm.keep(t,O.top.tail(x,t,h))),cons.keep(x,t,h))

def grouped(neg: Bool,qr: Bool & M.Limbs) -> Maybe<&2,B.BigInt>:
  (ok,ds) = qr
  match ok ds:
    case True{} Nil{}: None{}
    case True{} h <> t: Some{B.BigInt.mk(neg,B.Mag.norm(h <> t))}
    case False{} s: None{}

def finish(+neg: Bool,qr: Bool & M.Limbs) -> {B.BigInt.read.fin(neg,qr) == grouped(neg,Text.decoded(qr)) : Maybe<&2,B.BigInt>}:
  (ok,ds) = qr
  match ok ds:
    case False{} v: {==}
    case True{} Nil{}: {==}
    case True{} x <> Nil{}: {==}
    case True{} x <> y <> Nil{}: {==}
    case True{} x <> y <> z <> Nil{}: {==}
    case True{} x <> y <> z <> w <> t: {==}

def finish.same(+neg: Bool,+s: String,+h: U32,+t: M.Limbs,e: {Text.chars(s,Nil{}) == (True{},h <> t) : Bool & M.Limbs},
  top: M.top.ok(h <> t)) -> {B.BigInt.read.fin(neg,B.Mag.digits(s,True{},Nil{})) == Some{B.BigInt{neg,h <> t}} : Maybe<&2,B.BigInt>}:
  +xs : M.Limbs = h <> t
  a = grouped(neg,Text.chars(s,Nil{}))
  b = grouped(neg,(True{},xs))
  +out : Maybe<&2,B.BigInt> = Some{B.BigInt{neg,xs}}
  Equal.trans(Maybe<&2,B.BigInt>,B.BigInt.read.fin(neg,B.Mag.digits(s,True{},Nil{})),a,out,finish(neg,B.Mag.digits(s,True{},Nil{})),
    Equal.trans(Maybe<&2,B.BigInt>,a,b,out,Equal.cong(Bool & M.Limbs,Maybe<&2,B.BigInt>,w => grouped(neg,w),Text.chars(s,Nil{}),(True{},xs),e),
      Equal.cong(M.Limbs,Maybe<&2,B.BigInt>,w => Some{B.BigInt.mk(neg,w)},B.Mag.norm(xs),xs,norm.keep(xs,top))))
def read.head(+c: U32,+t: String,d: Ascii.Digit<c>) ->
  {B.BigInt.read(SCon{Chr{c},t}) == B.BigInt.read.fin(False{},B.Mag.digits(SCon{Chr{c},t},True{},Nil{})) : Maybe<&2,B.BigInt>}:
  Ascii.Digit{+w,hd,e} = d
  %Equal.sym(U32,c,U32.add(48,w),e) :
    {B.BigInt.read(SCon{Chr{_},t}) == B.BigInt.read.fin(False{},B.Mag.digits(SCon{Chr{_},t},True{},Nil{})) : Maybe<&2,B.BigInt>}
  Ascii.digit.elim(v => {B.BigInt.read(SCon{B.Mag.dig(v),t}) == B.BigInt.read.fin(False{},B.Mag.digits(SCon{B.Mag.dig(v),t},True{},Nil{})) : Maybe<&2,B.BigInt>},
    w,hd,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def unsigned.read(+s: String,h: Ascii.All(s)) ->
  {B.BigInt.read(s) == B.BigInt.read.fin(False{},B.Mag.digits(s,True{},Nil{})) : Maybe<&2,B.BigInt>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},t}:
      (d,_) = h
      read.head(c,t,d)

def read.sign(neg: Bool,+h: U32,+t: M.Limbs,+e: {Text.chars(B.Mag.show(h <> t,""),Nil{}) == (True{},h <> t) : Bool & M.Limbs},
  top: M.top.ok(h <> t),ascii: Ascii.All(B.Mag.show(h <> t,""))) -> {B.BigInt.read(B.BigInt.show(B.BigInt{neg,h <> t})) == Some{B.BigInt{neg,h <> t}} : Maybe<&2,B.BigInt>}:
  match neg:
    case False{}:
      +m : M.Limbs = h <> t
      +s = B.Mag.show(m,"")
      Equal.trans(Maybe<&2,B.BigInt>,B.BigInt.read(s),B.BigInt.read.fin(False{},B.Mag.digits(s,True{},Nil{})),Some{B.BigInt{False{},m}},
        unsigned.read(s,ascii),finish.same(False{},s,h,t,e,top))
    case True{}: finish.same(True{},B.Mag.show(h <> t,""),h,t,e,top)

def nonempty(neg: Bool,+h: U32,+t: M.Limbs,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),
  +d: M.digits(10000,h <> t),+top: M.top.ok(h <> t)) -> {B.BigInt.read(B.BigInt.show(B.BigInt{neg,h <> t})) == Some{B.BigInt{neg,h <> t}} : Maybe<&2,B.BigInt>}:
  read.sign(neg,h,t,Text.parsed(h <> t,cap,ec,lim,size,d,top),top,Ascii.mag(h <> t,"",d,Unit{}))

def zero(sign: Bool,e: {sign == False{} : Bool}) ->
  {B.BigInt.read(B.BigInt.show(B.BigInt{sign,Nil{}})) == Some{B.BigInt{sign,Nil{}}} : Maybe<&2,B.BigInt>}:
  match sign:
    case False{}: {==}
    case True{}: Empty.absurd({B.BigInt.read("0") == Some{B.BigInt{True{},Nil{}}} : Maybe<&2,B.BigInt>},Disjoint.contradiction(e))


def prove(+x: B.BigInt,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),h: Canonical(x)) ->
  {B.BigInt.read(B.BigInt.show(x)) == Some{x} : Maybe<&2,B.BigInt>}:
  match x:
    case B.BigInt{+s,Nil{}}:
      (_,e) = h
      zero(s,e)
    case B.BigInt{s,+a <> +t}:
      (canon,_) = h
      (digits,top) = canon
      nonempty(s,a,t,cap,ec,lim,size,digits,top)
