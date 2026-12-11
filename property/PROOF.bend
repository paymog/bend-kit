import Base
import ./LAWS.bend as Laws
import ./trials-proof.bend as Trials
import ./soundness-proof.bend as Sound
import ./shrink-order-proof.bend as Order
import ./shrink-list-proof.bend as Lists
import ./shrink-scalar-proof.bend as Scalar
import ./shrink-text-proof.bend as Text
import ./shrink-bytes-proof.bend as Packed
import ./property.bend as Prop
import ./shrink.bend as Shrink
import bend-kit-random@0.1.0.1/random.bend as Rand

def Laws.reported_counterexample_fails(T,gen,copy,shrink,test,tested,copied,seed,trials):
  Sound.run(~T,~gen,~copy,~shrink,~test,~tested,~copied,seed,trials)

def Laws.minimizing_preserves_failure(T,copy,shrink,test,tested,copied,x,bad):
  Sound.minimize.start(~T,~copy,~shrink,~test,~tested,~copied,x,bad)

def Laws.success_iff_all_trials_pass(T,gen,copy,shrink,test,seed,trials):
  Trials.run(~T,~gen,~copy,~shrink,~test,seed,trials)

def Laws.nat_shrinks_descend(n): Order.nat(n)
def Laws.word_shrinks_descend(n): Order.word(n)
def Laws.char_shrinks_descend(c): Scalar.char(c)
def Laws.string_shrinks_descend(s): Text.run(s)
def Laws.byte_shrinks_descend(b,limit,size,fits): Packed.run(b,limit,size,fits)

def Laws.maybe_shrinks_descend(A,weight,shrink,value,less):
  Scalar.maybe(~A,~weight,~shrink,value,less)

def Laws.list_shrinks_descend(A,weight,shrink,xs,less):
  Lists.run(~A,~weight,~shrink,xs,less)

# Concrete models for BendTT's callback templates, not restrictions on the laws.
def model.draw(r: Rand.Rng) -> Bool & Rand.Rng: (False{},r)
def model.shrink(x: Bool) -> List<&1,Bool>:
  match x:
    case False{}: Nil{}
    case True{}: [False{}]

def model.pair(x: Bool) -> Bool & Bool:
  match x:
    case False{}: (False{},False{})
    case True{}: (True{},True{})

def model.tested(x: Bool) -> Sound.TestResult(~Bool,~model.pair,x):
  match x:
    case False{}: ((False{},False{}),{==},{==})
    case True{}: ((True{},True{}),{==},{==})

def model.copied(x: Bool) -> Sound.CopyResult(~Bool,~model.pair,x):
  match x:
    case False{}: ((False{},False{}),{==},{==})
    case True{}: ((True{},True{}),{==},{==})

def model.run(+seed: U32,trials: Nat) -> Sound.CheckOK(~Bool,~model.pair,Prop.check(~Bool,~model.draw,~model.pair,~model.shrink,~model.pair,seed,trials)):
  Laws.reported_counterexample_fails(~Bool,~model.draw,~model.pair,~model.shrink,~model.pair,~model.tested,~model.copied,seed,trials)

def model.minimize(x: Bool,bad: Sound.Fails(~Bool,~model.pair,x)) ->
  Sound.Fails(~Bool,~model.pair,Prop.minimize.start(~Bool,~model.pair,~model.shrink,~model.pair,x)):
  Laws.minimizing_preserves_failure(~Bool,~model.pair,~model.shrink,~model.pair,~model.tested,~model.copied,x,bad)
