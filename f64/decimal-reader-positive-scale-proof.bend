import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-rational-scale-proof.bend as Scale
import ./decimal-reader-grid-transport-proof.bend as Grid
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decimal_power(e: Nat) -> {Nat.pow(10n,e) == Nat.mul(Nat.pow(5n,e),L.pow2(e)) : Nat}:
  match e:
    case 0n: {==}
    case 1n+ +k:
      +a = Nat.pow(5n,k)
      +b = L.pow2(k)
      %Grid.left_two(b) : {Nat.mul(10n,Nat.pow(10n,k)) == Nat.mul(Nat.mul(5n,a),_) : Nat}
      %Equal.sym(Nat,Nat.pow(10n,k),Nat.mul(a,b),decimal_power(k)) : {Nat.mul(10n,_) == Nat.mul(Nat.mul(5n,a),Nat.mul(2n,b)) : Nat}
      Scale.pair_product(5n,2n,a,b)

def cross(+digits: Nat,+n: Nat,+radix: Nat,+drop: Nat,+e: Nat,+bias: Nat,+x: Nat,
    radix_eq: {L.pow2(16n) == radix : Nat},num: {n == Nat.mul(digits,Nat.pow(5n,e)) : Nat},
    exp: {Nat.add(Nat.add(e,Nat.mul(drop,16n)),bias) == x : Nat}) ->
    {Nat.mul(n,L.pow2(x)) == Nat.mul(Nat.mul(digits,Nat.pow(10n,e)),Nat.mul(Nat.pow(radix,drop),L.pow2(bias))) : Nat}:
  +f = Nat.pow(5n,e)
  +m = Nat.mul(drop,16n)
  +a = L.pow2(e)
  +b = L.pow2(m)
  +g = L.pow2(bias)
  +u = Nat.mul(digits,f)
  +dp = Nat.pow(radix,drop)
  +rad : {dp == b : Nat} = (%radix_eq : {Nat.pow(_,drop) == b : Nat}; Big.block_power(drop,16n))
  +p = Nat.add(e,m)
  +w = Nat.mul(a,Nat.mul(b,g))
  +z : {w == L.pow2(x) : Nat} = Equal.trans(Nat,w,Nat.mul(Nat.mul(a,b),g),L.pow2(x),
    Equal.sym(Nat,Nat.mul(Nat.mul(a,b),g),w,N.mul_assoc(a,b,g)),
    (%Field.pow2_add(e,m) : {Nat.mul(_,g) == L.pow2(x) : Nat};
     %Field.pow2_add(p,bias) : {_ == L.pow2(x) : Nat}; Equal.cong(Nat,Nat,L.pow2,Nat.add(p,bias),x,exp)))
  %Equal.sym(Nat,n,u,num) : {Nat.mul(_,L.pow2(x)) == Nat.mul(Nat.mul(digits,Nat.pow(10n,e)),Nat.mul(dp,g)) : Nat}
  %Equal.sym(Nat,Nat.pow(10n,e),Nat.mul(f,a),decimal_power(e)) : {Nat.mul(u,L.pow2(x)) == Nat.mul(Nat.mul(digits,_),Nat.mul(dp,g)) : Nat}
  %Equal.sym(Nat,dp,b,rad) : {Nat.mul(u,L.pow2(x)) == Nat.mul(Nat.mul(digits,Nat.mul(f,a)),Nat.mul(_,g)) : Nat}
  %z : {Nat.mul(u,_) == Nat.mul(Nat.mul(digits,Nat.mul(f,a)),Nat.mul(b,g)) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(digits,Nat.mul(f,a)),Nat.mul(b,g)),Nat.mul(u,w),
    (%N.mul_assoc(digits,f,a) : {Nat.mul(_,Nat.mul(b,g)) == Nat.mul(u,w) : Nat}; N.mul_assoc(u,a,Nat.mul(b,g))))
