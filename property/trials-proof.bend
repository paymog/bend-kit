import Base
import ./property.bend as P
import bend-kit-random@0.1.0.1/random.bend as Rand

def passed(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~test: T -> T & Bool,remaining: Nat,state: (T & Bool) & Rand.Rng) -> Bool:
  match remaining:
    case 0n: True{}
    case 1n+p:
      ((sample,ok),rng) = state
      match ok:
        case False{}: False{}
        case True{}: passed(~T,~gen,~test,p,P.draw(~T,~gen,~test,rng))

def trials(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~test: T -> T & Bool,remaining: Nat,rng: Rand.Rng) -> Bool:
  match remaining:
    case 0n: True{}
    case 1n+p: passed(~T,~gen,~test,1n+p,P.draw(~T,~gen,~test,rng))

def no_failure(-T: Type,m: Maybe<&1,P.Failure<T>>) -> Bool:
  match m:
    case None{}: True{}
    case Some{x}: False{}

def go(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  remaining: Nat,+seed: U32,+i: Nat,state: (T & Bool) & Rand.Rng) ->
  {no_failure(T,P.check.go(~T,~gen,~copy,~shrink,~test,remaining,seed,i,state)) == passed(~T,~gen,~test,remaining,state) : Bool}:
  match remaining:
    case 0n: {==}
    case 1n+p:
      match p:
        case 0n:
          ((value,ok),rng) = state
          match ok:
            case False{}: {==}
            case True{}: {==}
        case 1n+ +q:
          ((value,ok),rng) = state
          match ok:
            case False{}: {==}
            case True{}: go(~T,~gen,~copy,~shrink,~test,1n+q,seed,1n+i,P.draw(~T,~gen,~test,rng))

def start(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  remaining: Nat,+seed: U32,rng: Rand.Rng) ->
  {no_failure(T,P.check.start(~T,~gen,~copy,~shrink,~test,remaining,seed,rng)) == trials(~T,~gen,~test,remaining,rng) : Bool}:
  match remaining:
    case 0n: {==}
    case 1n+ +p: go(~T,~gen,~copy,~shrink,~test,1n+p,seed,0n,P.draw(~T,~gen,~test,rng))

def run(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  +seed: U32,remaining: Nat) ->
  {no_failure(T,P.check(~T,~gen,~copy,~shrink,~test,seed,remaining)) == trials(~T,~gen,~test,remaining,Rand.seed(seed)) : Bool}:
  start(~T,~gen,~copy,~shrink,~test,remaining,seed,Rand.seed(seed))
