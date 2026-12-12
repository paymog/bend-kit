import Base
import ./f64.bend as F
import ./sqrt-radicand-proof.bend as Rad
import ./decimal-quotient-word-proof.bend as Word
import ./restoring-prefix-proof.bend as Prefix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def biased(+e: U32) -> U32: U32.add(e,5119)

def parity(+e: U32) -> U32: U32.and(U32.add(e,1),1)

def parity_sum(w: U32) -> {U32.and(biased(w),1) == parity(w) : U32}:
  match w:
    case U32{WCon{b,+t}}:
      match b:
        case False{}:
          +x : U32 = U32{WCon{False{},t}}
          +u = U32.add(x,5119)
          +v = U32.add(x,1)
          Equal.trans(U32,U32.and(u,1),1,U32.and(v,1),Field.and_mask_word(u,1),
            Equal.sym(U32,U32.and(v,1),1,Field.and_mask_word(v,1)))
        case True{}:
          +x : U32 = U32{WCon{True{},t}}
          +u = U32.add(x,5119)
          +v = U32.add(x,1)
          Equal.trans(U32,U32.and(u,1),0,U32.and(v,1),Field.and_mask_word(u,1),
            Equal.sym(U32,U32.and(v,1),0,Field.and_mask_word(v,1)))

type Parity<-e: U32> is Data:
  Parity{+bit: Bool,which: {parity(e) == F.u01(bit) : U32}}

def mask_bit(b: Bool,+tail: Word(31n)) -> {U32.and(U32{WCon{b,tail}},1) == F.u01(b) : U32}:
  match b:
    case False{}: Field.and_mask_word(U32{WCon{False{},tail}},1)
    case True{}: Field.and_mask_word(U32{WCon{True{},tail}},1)

def at(w: U32,+e: U32,wire: {U32.add(e,1) == w : U32}) -> Parity<e>:
  match w:
    case U32{WCon{+b,+t}}:
      +v : U32 = U32{WCon{b,t}}
      +mask = mask_bit(b,t)
      Parity{b,Equal.trans(U32,parity(e),U32.and(v,1),F.u01(b),Equal.cong(U32,U32,x => U32.and(x,1),U32.add(e,1),v,wire),mask)}

def exact(+e: U32) -> Parity<e>: at(U32.add(e,1),e,{==})

def rem(+e: U32,+bit: Bool,flag: {parity(e) == F.u01(bit) : U32}) -> {Nat.mod(U32.to_nat(biased(e)),2n) == L.scale(bit,1n) : Nat}:
  +x = biased(e)
  +p = U32.and(x,1)
  +q = parity(e)
  +mod = Nat.mod(U32.to_nat(x),2n)
  Equal.trans(Nat,mod,U32.to_nat(p),L.scale(bit,1n),Equal.sym(Nat,U32.to_nat(p),mod,Field.mask_mod(x,1,{==})),
    Equal.trans(Nat,U32.to_nat(p),U32.to_nat(q),L.scale(bit,1n),Equal.cong(U32,Nat,U32.to_nat,p,q,parity_sum(e)),
      Equal.trans(Nat,U32.to_nat(q),U32.to_nat(F.u01(bit)),L.scale(bit,1n),Equal.cong(U32,Nat,U32.to_nat,q,F.u01(bit),flag),Word.one_value(bit))))

def half(+e: U32,+bit: Bool,flag: {parity(e) == F.u01(bit) : U32}) ->
    {Nat.add(Nat.double(U32.to_nat(Rad.exponent(e))),L.scale(bit,1n)) == U32.to_nat(biased(e)) : Nat}:
  +x = biased(e)
  +n = U32.to_nat(x)
  +q = Nat.div(n,2n)
  +r = Nat.mod(n,2n)
  +out = U32.to_nat(Rad.exponent(e))
  +p = L.scale(bit,1n)
  +first = Equal.cong(Nat,Nat,t => Nat.add(Nat.double(t),p),out,q,Field.shrn_nat(x,1n))
  +second = Equal.cong(Nat,Nat,t => Nat.add(Nat.double(q),t),p,r,Equal.sym(Nat,r,p,rem(e,bit,flag)))
  Equal.trans(Nat,Nat.add(Nat.double(out),p),Nat.add(Nat.double(q),p),n,first,
    Equal.trans(Nat,Nat.add(Nat.double(q),p),Nat.add(Nat.double(q),r),n,second,
      Equal.trans(Nat,Nat.add(Nat.double(q),r),Nat.add(r,Nat.double(q)),n,N.add_comm(Nat.double(q),r),
        Equal.trans(Nat,Nat.add(r,Nat.double(q)),Nat.add(r,Nat.mul(2n,q)),n,
          Equal.cong(Nat,Nat,t => Nat.add(r,t),Nat.double(q),Nat.mul(2n,q),Equal.sym(Nat,Nat.mul(2n,q),Nat.double(q),Prefix.double_span(q))),N.mod_add_div(n,2n)))))
