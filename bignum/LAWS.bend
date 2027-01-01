import Base
import ./bigint.bend as Big
import ./decimal.bend as Dec
import ./rational.bend as Rat
import ./division-proof.bend as Div
import ./signed-div-proof.bend as Reconstruction
import ./magnitude-proof.bend as Mag
import ./order-proof.bend as Order
import ./signed-model-proof.bend as Int
import ./text-bigint-proof.bend as IntegerText
import ./text-decimal-proof.bend as DecimalText
import ./text-rational-proof.bend as RationalText

law add_agrees_with_int:
  for +a: Big.BigInt
  for +b: Big.BigInt
  for a_canonical: Mag.Canonical(a)
  for b_canonical: Mag.Canonical(b)
  {Int.to_int(U32.to_nat(10000),Big.BigInt.add(a,b)) ==
    Int.add(Int.to_int(U32.to_nat(10000),a),Int.to_int(U32.to_nat(10000),b)) : Int.Int}

law sub_agrees_with_int:
  for +a: Big.BigInt
  for +b: Big.BigInt
  for a_canonical: Mag.Canonical(a)
  for b_canonical: Mag.Canonical(b)
  {Int.to_int(U32.to_nat(10000),Big.BigInt.sub(a,b)) ==
    Int.sub(Int.to_int(U32.to_nat(10000),a),Int.to_int(U32.to_nat(10000),b)) : Int.Int}

law compare_magnitudes:
  for +a: Mag.Limbs
  for +b: Mag.Limbs
  for a_digits: Mag.digits(10000,a)
  for b_digits: Mag.digits(10000,b)
  for a_top: Mag.top.ok(a)
  for b_top: Mag.top.ok(b)
  Order.Order(Big.Mag.cmp(a,b),Mag.value(U32.to_nat(10000),a),Mag.value(U32.to_nat(10000),b))

law mul_agrees_with_int:
  for +a: Big.BigInt
  for +b: Big.BigInt
  for a_canonical: Mag.Canonical(a)
  for b_canonical: Mag.Canonical(b)
  {Int.to_int(U32.to_nat(10000),Big.BigInt.mul(a,b)) ==
    Int.mul(Int.to_int(U32.to_nat(10000),a),Int.to_int(U32.to_nat(10000),b)) : Int.Int}

law division_reconstructs:
  for +a: Big.BigInt
  for +b: Big.BigInt
  for a_canonical: Mag.Canonical(a)
  for b_canonical: Mag.Canonical(b)
  Reconstruction.law.result(U32.to_nat(10000),a,b,Big.BigInt.divmod(a,b))

law divide_by_numeric_zero:
  for +a: Big.BigInt
  for +b: Big.BigInt
  for canonical: Mag.Canonical(b)
  {Div.missing(Big.BigInt.divmod(a,b)) == Nat.is_eq(Mag.magnitude(10000n,b),0n) : Bool}

law division_result_signs:
  for +sa: Bool
  for +sb: Bool
  for a: List<&2,U32>
  for b: List<&2,U32>
  Div.signs(sa,sb,Big.BigInt.divmod(Big.BigInt{sa,a},Big.BigInt{sb,b}))

law bigint_text_roundtrip:
  for +x: Big.BigInt
  for canonical: IntegerText.Canonical(x)
  {Big.BigInt.read(Big.BigInt.show(x)) == Some{x} : Maybe<&2, Big.BigInt>}

law decimal_text_roundtrip:
  for +x: Dec.Decimal
  for canonical: DecimalText.canonical(x)
  {Dec.Decimal.read(Dec.Decimal.show(x)) == Some{x} : Maybe<&2, Dec.Decimal>}

law rational_text_roundtrip:
  for +x: Rat.Rational
  for canonical: RationalText.Canonical(x)
  {Rat.Rational.read(Rat.Rational.show(x)) == Some{x} : Maybe<&2, Rat.Rational>}
