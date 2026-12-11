import Base
import bend-kit-random@0.1.0.1/random.bend as Rand
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./property.bend as Prop
import ./shrink.bend as Shrink
import ./trials-proof.bend as Trials
import ./soundness-proof.bend as Sound
import ./shrink-order-proof.bend as Order
import ./shrink-list-proof.bend as Lists
import ./shrink-scalar-proof.bend as Scalar
import ./shrink-text-proof.bend as Text
import ./shrink-bytes-proof.bend as Packed

# The callbacks may be affine. The tester preserves the verdict of the value
# it returns, and the copier preserves its retained input.
law reported_counterexample_fails:
  for ~T: Type
  for ~gen: Rand.Rng -> T & Rand.Rng
  for ~copy: T -> T & T
  for ~shrink: T -> List<&1,T>
  for ~test: T -> T & Bool
  for ~tested: @x:T -> Sound.TestResult(~T,~test,x)
  for ~copied: @x:T -> Sound.CopyResult(~T,~copy,x)
  for +seed: U32
  for trials: Nat
  Sound.CheckOK(~T,~test,Prop.check(~T,~gen,~copy,~shrink,~test,seed,trials))

law minimizing_preserves_failure:
  for ~T: Type
  for ~copy: T -> T & T
  for ~shrink: T -> List<&1,T>
  for ~test: T -> T & Bool
  for ~tested: @x:T -> Sound.TestResult(~T,~test,x)
  for ~copied: @x:T -> Sound.CopyResult(~T,~copy,x)
  for x: T
  for bad: Sound.Fails(~T,~test,x)
  Sound.Fails(~T,~test,Prop.minimize.start(~T,~copy,~shrink,~test,x))

law success_iff_all_trials_pass:
  for ~T: Type
  for ~gen: Rand.Rng -> T & Rand.Rng
  for ~copy: T -> T & T
  for ~shrink: T -> List<&1,T>
  for ~test: T -> T & Bool
  for +seed: U32
  for trials: Nat
  {Trials.no_failure(T,Prop.check(~T,~gen,~copy,~shrink,~test,seed,trials)) == Trials.trials(~T,~gen,~test,trials,Rand.seed(seed)) : Bool}

law nat_shrinks_descend:
  for +n: Nat
  Order.Below(~Nat,~Order.nat.rank,n,Shrink.nat(n))

law word_shrinks_descend:
  for +n: U32
  Order.Below(~U32,~U32.to_nat,U32.to_nat(n),Shrink.u32(n))

law char_shrinks_descend:
  for +c: Char
  Order.Below(~Char,~Scalar.char.rank,Scalar.char.rank(c),Shrink.char(c))

law maybe_shrinks_descend:
  for ~A: Data
  for ~weight: A -> Nat
  for ~shrink: A -> List<&1,A>
  for +value: Maybe<&2,A>
  for less: @x:A -> Order.Below(~A,~weight,weight(x),shrink(x))
  Order.Below(~Maybe<&2,A>,~Scalar.maybe.rank(~A,~weight),Scalar.maybe.rank(~A,~weight,value),Shrink.maybe(~A,~shrink,value))

law list_shrinks_descend:
  for ~A: Data
  for ~weight: A -> Nat
  for ~shrink: A -> List<&1,A>
  for +xs: List<&2,A>
  for less: Lists.ElementOrder(~A,~weight,~shrink,xs)
  Order.Below(~List<&2,A>,~Lists.rank(~A,~weight),Lists.rank(~A,~weight,xs),Shrink.list(~A,~shrink,xs))

law string_shrinks_descend:
  for +s: String
  Order.Below(~String,~Text.rank,Text.rank(s),Shrink.string(s))

# The packed writer must be able to round the source and candidate sizes to
# words without overflow. List shrinking never increases the byte length.
law byte_shrinks_descend:
  for b: Bytes.Bytes
  for +limit: Nat
  for size: N.lt(Nat.add(String.length(Bytes.to_string(b)),3n),limit)
  for fits: N.le(limit,L.pow2(32n))
  Order.Below(~Bytes.Bytes,~Packed.rank,Packed.rank(b),Shrink.bytes(b))
