import Base
import ./property.bend as P
import bend-kit-random@0.1.0.1/random.bend as Rand

def verdict(-T: Type,r: T & Bool) -> Bool:
  (v,ok) = r
  ok

def first(-T: Type,r: T & T) -> T:
  (x,y) = r
  x

def Fails(~T: Type,~test: T -> T & Bool,-x: T) -> Data:
  {verdict(T,test(x)) == False{} : Bool}

def Tested(~T: Type,~test: T -> T & Bool,r: T & Bool) -> Data:
  (x,ok) = r
  {verdict(T,test(x)) == ok : Bool}

# These affine witnesses return the actual callback result beside its contract.
# The tester's returned sample keeps its verdict; copying preserves the original.
def TestResult(~T: Type,~test: T -> T & Bool,-x: T) -> Type:
  &r: (T & Bool) -> {test(x) == r : T & Bool} & Tested(~T,~test,r)

def CopyResult(~T: Type,~copy: T -> T & T,-x: T) -> Type:
  &r: (T & T) -> {copy(x) == r : T & T} & {first(T,r) == x : T}

def ChoiceOK(~T: Type,~test: T -> T & Bool,m: Maybe<&1,T>) -> Data:
  match m:
    case None{}: Unit
    case Some{x}: Fails(~T,~test,x)

def Choice(~T: Type,~test: T -> T & Bool,-m: Maybe<&1,T>) -> Type:
  &seen: Maybe<&1,T> -> {m == seen : Maybe<&1,T>} & ChoiceOK(~T,~test,seen)

def checked.scan(~T: Type,~test: T -> T & Bool,-x: T,-xs: List<&1,T>,w: TestResult(~T,~test,x),
  k: @tested: (T & Bool) -> Tested(~T,~test,tested) -> Choice(~T,~test,P.smaller(~T,~test,xs,tested))) ->
  Choice(~T,~test,P.smaller(~T,~test,xs,test(x))):
  match w:
    case Tuple{r,Tuple{eq,h}}:
      %Equal.sym(T & Bool,test(x),r,eq) : Choice(~T,~test,P.smaller(~T,~test,xs,_))
      k(r,h)

def smaller(~T: Type,~test: T -> T & Bool,~cert: @x:T -> TestResult(~T,~test,x),xs: List<&1,T>,r: T & Bool, h: Tested(~T,~test,r)) ->
  Choice(~T,~test,P.smaller(~T,~test,xs,r)):
  match xs:
    case Nil{}:
      (x,ok) = r
      match ok:
        case False{}: (Some{x},{==},h)
        case True{}: (None{},{==},Unit{})
    case x <> tail:
      (y,ok) = r
      match ok:
        case False{}: (Some{y},{==},h)
        case True{}: checked.scan(~T,~test,x,tail,cert(x),(r => h => smaller(~T,~test,~cert,tail,r,h)))

def smaller.start(~T: Type,~test: T -> T & Bool,~cert: @x:T -> TestResult(~T,~test,x),xs: List<&1,T>) ->
  Choice(~T,~test,P.smaller.start(~T,~test,xs)):
  match xs:
    case Nil{}: (None{},{==},Unit{})
    case x <> tail: checked.scan(~T,~test,x,tail,cert(x),(r => h => smaller(~T,~test,~cert,tail,r,h)))

def AttemptOK(~T: Type,~test: T -> T & Bool,r: T & Maybe<&1,T>) -> Data:
  (x,m) = r
  +Sigma<Fails(~T,~test,x), _ => ChoiceOK(~T,~test,m)>

def Attempt(~T: Type,~test: T -> T & Bool,-r: T & Maybe<&1,T>) -> Type:
  &seen: (T & Maybe<&1,T>) -> {r == seen : T & Maybe<&1,T>} & AttemptOK(~T,~test,seen)

def keep.choice(~T: Type,~test: T -> T & Bool,x: T,-m: Maybe<&1,T>,h: Fails(~T,~test,x),w: Choice(~T,~test,m)) -> Attempt(~T,~test,(x,m)):
  match w:
    case Tuple{sm,Tuple{eq,good}}:
      ((x,sm),Equal.cong(Maybe<&1,T>,T & Maybe<&1,T>,y => (x,y),m,sm,eq),(h,good))

def copied(~T: Type,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,~cert: @x:T -> TestResult(~T,~test,x),
  -value: T,h: Fails(~T,~test,value),w: CopyResult(~T,~copy,value)) -> Attempt(~T,~test,P.attempt(~T,~copy,~shrink,~test,value)):
  match w:
    case Tuple{Tuple{original,probe},Tuple{eq,keep}}:
      %Equal.sym(T & T,copy(value),(original,probe),eq) : Attempt(~T,~test,P.attempt.pair(~T,~shrink,~test,_))
      keep.choice(~T,~test,original,P.smaller.start(~T,~test,shrink(probe)),
        (%Equal.sym(T,original,value,keep) : Fails(~T,~test,_); h),smaller.start(~T,~test,~cert,shrink(probe)))

def attempt(~T: Type,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  ~cert: @x:T -> TestResult(~T,~test,x),~clone: @x:T -> CopyResult(~T,~copy,x),x: T,h: Fails(~T,~test,x)) ->
  Attempt(~T,~test,P.attempt(~T,~copy,~shrink,~test,x)):
  copied(~T,~copy,~shrink,~test,~cert,x,h,clone(x))

def min.step(~T: Type,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,+f: Nat,-r: T & Maybe<&1,T>,w: Attempt(~T,~test,r),
  k: @seen:(T & Maybe<&1,T>) -> AttemptOK(~T,~test,seen) -> Fails(~T,~test,P.minimize(~T,~copy,~shrink,~test,f,seen))) ->
  Fails(~T,~test,P.minimize(~T,~copy,~shrink,~test,f,r)):
  match w:
    case Tuple{seen,Tuple{eq,good}}:
      %Equal.sym(T & Maybe<&1,T>,r,seen,eq) : Fails(~T,~test,P.minimize(~T,~copy,~shrink,~test,f,_))
      k(seen,good)

def minimize(~T: Type,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  ~cert: @x:T -> TestResult(~T,~test,x),~clone: @x:T -> CopyResult(~T,~copy,x),f: Nat,r: T & Maybe<&1,T>,h: AttemptOK(~T,~test,r)) ->
  Fails(~T,~test,P.minimize(~T,~copy,~shrink,~test,f,r)):
  match f:
    case 0n:
      (original,m) = r
      match m:
        case None{}:
          (bad,ok) = h
          bad
        case Some{x}:
          (bad,ok) = h
          ok
    case 1n+ +p:
      (original,m) = r
      match m:
        case None{}:
          (bad,ok) = h
          bad
        case Some{x}:
          (bad,ok) = h
          min.step(~T,~copy,~shrink,~test,p,P.attempt(~T,~copy,~shrink,~test,x),attempt(~T,~copy,~shrink,~test,~cert,~clone,x,ok),
            minimize(~T,~copy,~shrink,~test,~cert,~clone,p))

def minimize.start(~T: Type,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  ~cert: @x:T -> TestResult(~T,~test,x),~clone: @x:T -> CopyResult(~T,~copy,x),x: T,h: Fails(~T,~test,x)) ->
  Fails(~T,~test,P.minimize.start(~T,~copy,~shrink,~test,x)):
  min.step(~T,~copy,~shrink,~test,1024n,P.attempt(~T,~copy,~shrink,~test,x),attempt(~T,~copy,~shrink,~test,~cert,~clone,x,h),
    minimize(~T,~copy,~shrink,~test,~cert,~clone,1024n))

def CheckOK(~T: Type,~test: T -> T & Bool,m: Maybe<&1,P.Failure<T>>) -> Data:
  match m:
    case None{}: Unit
    case Some{P.Failure{seed,i,value}}: Fails(~T,~test,value)

def DrawOK(~T: Type,~test: T -> T & Bool,r: (T & Bool) & Rand.Rng) -> Data:
  (tested,rng) = r
  Tested(~T,~test,tested)

def Draw(~T: Type,~test: T -> T & Bool,-r: (T & Bool) & Rand.Rng) -> Type:
  &seen: ((T & Bool) & Rand.Rng) -> {r == seen : (T & Bool) & Rand.Rng} & DrawOK(~T,~test,seen)

def draw.sample(~T: Type,~test: T -> T & Bool,-sample: T,rng: Rand.Rng,w: TestResult(~T,~test,sample)) ->
  Draw(~T,~test,(test(sample),rng)):
  match w:
    case Tuple{r,Tuple{eq,h}}:
      ((r,rng),Equal.cong(T & Bool,(T & Bool) & Rand.Rng,s => (s,rng),test(sample),r,eq),h)

def draw.pair(~T: Type,~test: T -> T & Bool,~cert: @x:T -> TestResult(~T,~test,x),sampled: T & Rand.Rng) ->
  Draw(~T,~test,P.draw.pair(~T,~test,sampled)):
  (sample,rng) = sampled
  draw.sample(~T,~test,sample,rng,cert(sample))

def draw(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~test: T -> T & Bool,~cert: @x:T -> TestResult(~T,~test,x),rng: Rand.Rng) ->
  Draw(~T,~test,P.draw(~T,~gen,~test,rng)):
  draw.pair(~T,~test,~cert,gen(rng))

def check.step(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  +f: Nat,+seed: U32,+i: Nat,-r: (T & Bool) & Rand.Rng,w: Draw(~T,~test,r),
  k: @seen:((T & Bool) & Rand.Rng) -> DrawOK(~T,~test,seen) -> CheckOK(~T,~test,P.check.go(~T,~gen,~copy,~shrink,~test,f,seed,i,seen))) ->
  CheckOK(~T,~test,P.check.go(~T,~gen,~copy,~shrink,~test,f,seed,i,r)):
  match w:
    case Tuple{seen,Tuple{eq,h}}:
      %Equal.sym((T & Bool) & Rand.Rng,r,seen,eq) : CheckOK(~T,~test,P.check.go(~T,~gen,~copy,~shrink,~test,f,seed,i,_))
      k(seen,h)

def check.go(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  ~cert: @x:T -> TestResult(~T,~test,x),~clone: @x:T -> CopyResult(~T,~copy,x),f: Nat,+seed: U32,+i: Nat,r: (T & Bool) & Rand.Rng,
  h: DrawOK(~T,~test,r)) -> CheckOK(~T,~test,P.check.go(~T,~gen,~copy,~shrink,~test,f,seed,i,r)):
  match f:
    case 0n: Unit{}
    case 1n+p:
      match p:
        case 0n:
          ((x,ok),rng) = r
          match ok:
            case False{}: minimize.start(~T,~copy,~shrink,~test,~cert,~clone,x,h)
            case True{}: Unit{}
        case 1n+ +q:
          ((x,ok),rng) = r
          match ok:
            case False{}: minimize.start(~T,~copy,~shrink,~test,~cert,~clone,x,h)
            case True{}:
              check.step(~T,~gen,~copy,~shrink,~test,1n+q,seed,1n+i,P.draw(~T,~gen,~test,rng),draw(~T,~gen,~test,~cert,rng),
                check.go(~T,~gen,~copy,~shrink,~test,~cert,~clone,1n+q,seed,1n+i))

def run(~T: Type,~gen: Rand.Rng -> T & Rand.Rng,~copy: T -> T & T,~shrink: T -> List<&1,T>,~test: T -> T & Bool,
  ~cert: @x:T -> TestResult(~T,~test,x),~clone: @x:T -> CopyResult(~T,~copy,x),+seed: U32,f: Nat) ->
  CheckOK(~T,~test,P.check(~T,~gen,~copy,~shrink,~test,seed,f)):
  match f:
    case 0n: Unit{}
    case 1n+ +p:
      +rng = Rand.seed(seed)
      check.step(~T,~gen,~copy,~shrink,~test,1n+p,seed,0n,P.draw(~T,~gen,~test,rng),draw(~T,~gen,~test,~cert,rng),
        check.go(~T,~gen,~copy,~shrink,~test,~cert,~clone,1n+p,seed,0n))
