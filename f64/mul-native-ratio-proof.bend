import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-unpack-proof.bend as Parts
import ./mul-operand-proof.bend as Operand
import ./mul-product-proof.bend as Product
import ./mul-exponent-proof.bend as Exponent
import ./mul-scale-proof.bend as Scale
import ./decimal-add-proof.bend as Add
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exp(+a: U32,+b: U32) -> U32: Exponent.word(Parts.exponent(a),Parts.exponent(b))

def exp_total(+cap: Nat,+a: U32,+b: U32,word: {L.pow2(32n) == cap : Nat},
    low_a: N.le(U32.to_nat(4097),U32.to_nat(Parts.exponent(a))),high_a: N.le(U32.to_nat(Parts.exponent(a)),U32.to_nat(6142)),
    low_b: N.le(U32.to_nat(4097),U32.to_nat(Parts.exponent(b))),high_b: N.le(U32.to_nat(Parts.exponent(b)),U32.to_nat(6142))) ->
    {Nat.add(U32.to_nat(exp(a,b)),U32.to_nat(5119)) == Nat.add(U32.to_nat(Parts.exponent(a)),U32.to_nat(Parts.exponent(b))) : Nat}:
  +x = Parts.exponent(a)
  +y = Parts.exponent(b)
  +raw = Exponent.word(x,y)
  +k = U32.to_nat(5119)
  Equal.trans(Nat,Nat.add(U32.to_nat(exp(a,b)),k),Nat.add(U32.to_nat(raw),k),Nat.add(U32.to_nat(x),U32.to_nat(y)),
    Equal.cong(U32,Nat,v => Nat.add(U32.to_nat(v),k),exp(a,b),raw,{==}),Exponent.exact(cap,x,y,word,low_a,high_a,low_b,high_b))

def raw(+a: U32,+al: U32,+b: U32,+bl: U32) -> F.W4: Product.shifted(Parts.mantissa(a,al),Parts.mantissa(b,bl))

def ledger(+a: Nat,+b: Nat,+p: Nat,+pp: Nat,+q: Nat,+qq: Nat,+ref: Nat,
    ea: {Nat.add(p,ref) == Nat.add(q,a) : Nat},eb: {Nat.add(pp,ref) == Nat.add(qq,b) : Nat}) ->
    {Nat.add(Nat.add(q,qq),Nat.add(a,b)) == Nat.add(Nat.add(p,pp),Nat.add(ref,ref)) : Nat}:
  +x = Nat.add(Nat.add(q,a),Nat.add(qq,b))
  +y = Nat.add(Nat.add(p,ref),Nat.add(pp,ref))
  +out = Nat.add(Nat.add(p,pp),Nat.add(ref,ref))
  Equal.trans(Nat,Nat.add(Nat.add(q,qq),Nat.add(a,b)),x,out,Scale.regroup(q,qq,a,b),
    Equal.trans(Nat,x,y,out,Scale.sums(Nat.add(q,a),Nat.add(qq,b),Nat.add(p,ref),Nat.add(pp,ref),
      Equal.sym(Nat,Nat.add(p,ref),Nat.add(q,a),ea),Equal.sym(Nat,Nat.add(pp,ref),Nat.add(qq,b),eb)),Scale.regroup(p,ref,pp,ref)))

def offsets(+a: U32,+b: U32,oa: Offset.Offset<Fields.biased(a),1075,U32.is_ge(Fields.biased(a),1075)>,
    ob: Offset.Offset<Fields.biased(b),1075,U32.is_ge(Fields.biased(b),1075)>) ->
    {Nat.add(Nat.add(M.pow_den(a),M.pow_den(b)),Nat.add(U32.to_nat(Fields.biased(a)),U32.to_nat(Fields.biased(b)))) ==
      Nat.add(Nat.add(M.pow_num(a),M.pow_num(b)),Nat.add(U32.to_nat(1075),U32.to_nat(1075))) : Nat}:
  Offset.Offset{pa,_,_} = oa
  Offset.Offset{pb,_,_} = ob
  ledger(U32.to_nat(Fields.biased(a)),U32.to_nat(Fields.biased(b)),M.pow_num(a),M.pow_num(b),M.pow_den(a),M.pow_den(b),U32.to_nat(1075),pa,pb)

def ratio(+half: Nat,+cap: Nat,+a: U32,+al: U32,+b: U32,+bl: U32,+ref: Nat,+gap: Nat,
    radix: Add.Radix<half,cap>,word: {L.pow2(32n) == cap : Nat},size: {L.pow2(128n) == Product.capacity(cap) : Nat},
    stitch: {Nat.add(Nat.add(U32.to_nat(1075),U32.to_nat(1075)),Nat.add(U32.to_nat(4096),U32.to_nat(4096))) == Nat.add(gap,U32.to_nat(5119)) : Nat},
    place: {Nat.add(gap,12n) == ref : Nat},left: Operand.Finite<cap,a,al>,right: Operand.Finite<cap,b,bl>) ->
    {Nat.mul(Nat.mul(W.rank(raw(a,al,b,bl),cap),L.pow2(U32.to_nat(exp(a,b)))),M.denominator(a,b)) ==
      Nat.mul(Nat.mul(Product.sig(cap,Parts.mantissa(a,al),Parts.mantissa(b,bl)),L.pow2(Nat.add(M.pow_num(a),M.pow_num(b)))),L.pow2(ref)) : Nat}:
  Operand.Finite{_,ar,ae,alo,ahi} = left
  Operand.Finite{_,br,be,blo,bhi} = right
  +pa = Fields.biased(a)
  +pb = Fields.biased(b)
  +xa = Parts.exponent(a)
  +xb = Parts.exponent(b)
  +e = U32.to_nat(exp(a,b))
  +p = Nat.add(M.pow_num(a),M.pow_num(b))
  +q = Nat.add(M.pow_den(a),M.pow_den(b))
  +rank = Product.native(half,cap,Parts.mantissa(a,al),Parts.mantissa(b,bl),radix,ar,br,size)
  +native = exp_total(cap,a,b,word,alo,ahi,blo,bhi)
  +model = offsets(a,b,Offset.exact(pa,1075),Offset.exact(pb,1075))
  +center = Scale.centered(p,q,U32.to_nat(pa),U32.to_nat(pb),U32.to_nat(xa),U32.to_nat(xb),
    U32.to_nat(4096),U32.to_nat(1075),U32.to_nat(5119),gap,e,ae,be,model,native,stitch)
  Scale.value(Product.sig(cap,Parts.mantissa(a,al),Parts.mantissa(b,bl)),p,q,e,12n,ref,W.rank(raw(a,al,b,bl),cap),rank,
    Scale.aligned(e,q,p,gap,12n,ref,center,place))

