import Base
import ./random.bend as Rand

# 16 bytes from the OS (getentropy, or crypto.getRandomValues in JS).
def entropy() -> IO(Result<&1, &1, U32 & String, U32 & U32 & U32 & U32>):
  import "./effs/random.c"
  import "./effs/random.js"

def from_os.fin(e: Result<&1, &1, U32 & String, U32 & U32 & U32 & U32>) ->
  Result<&1, &1, U32 & String, Rand.Rng>:
  match e:
    case Fail{err}:
      Fail{err}
    case Done{(a, b, c, d)}:
      Done{Rand.from_state(a, b, c, d)}

# A generator seeded from OS entropy, for when runs need not repeat.
def from_os() -> IO(Result<&1, &1, U32 & String, Rand.Rng>):
  do IO<Result<&1, &1, U32 & String, Rand.Rng>>:
    e : Result<&1, &1, U32 & String, U32 & U32 & U32 & U32> <- entropy()
    return from_os.fin(e)
