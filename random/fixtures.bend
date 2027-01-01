# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./random.bend as Rand

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

# n draws of f, where xr is the next draw.
def draws.go(~f: Rand.Rng -> U32 & Rand.Rng, n: Nat, xr: U32 & Rand.Rng) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      (x, r) = xr
      x <> draws.go(~f, p, f(r))

def draws(~f: Rand.Rng -> U32 & Rand.Rng, n: Nat, r: Rand.Rng) -> List<&2, U32>:
  draws.go(~f, n, f(r))

def perm(xr: List<&2, U32> & Rand.Rng) -> List<&2, U32>:
  (xs, r) = xr
  xs

def show.t1.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t1.go(t)

def show.t1(xs: List<&2, U32>) -> String:
  "[" ++ show.t1.go(xs)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("next_reference", show.t1(draws(~Rand.next, 4n, Rand.from_state(1, 2, 3, 4))), show.t1([11520, 0, 5927040, 70819200]))
    fx("seed_stream", show.t1(draws(~Rand.next, 4n, Rand.seed(42))), show.t1([660444221, 3652823732, 77672526, 910233633]))
    # 2^32 mod 3e9 is 1294967296, so this bound rejects draws below it.
    fx("below_large", show.t1(draws(~(r => Rand.below(3000000000, r)), 4n, Rand.seed(7))), show.t1([993689120, 1089369890, 1706118055, 2746022466]))
    fx("shuffle_eight", show.t1(perm(Rand.shuffle(~U32, [1, 2, 3, 4, 5, 6, 7, 8], Rand.seed(42)))), show.t1([2, 5, 3, 7, 4, 1, 8, 6]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 4 fixtures")
