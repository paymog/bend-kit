# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./retry.bend as Retry

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def circ() -> Retry.Circuit:
  Retry.Circuit{2n, 100n, 50n, 1n}

def show.t3.go(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      Nat.show(h) ++ " " ++ show.t3.go(t)

def show.t3(xs: List<&2, Nat>) -> String:
  "[" ++ show.t3.go(xs)

def show.t2(v: Retry.State) -> String:
  match v:
    case Retry.CircuitClosed{x0}:
      "CircuitClosed{" ++ show.t3(x0) ++ "}"
    case Retry.CircuitOpen{x0}:
      "CircuitOpen{" ++ Nat.show(x0) ++ "}"
    case Retry.CircuitHalf{x0}:
      "CircuitHalf{" ++ Nat.show(x0) ++ "}"

def show.t1(p: Retry.State & Bool) -> String:
  (a, b) = p
  "(" ++ show.t2(a) ++ ", " ++ Bool.show(b) ++ ")"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # A full half-open circuit denies a second probe.
    fx("half_full_denies", show.t1(Retry.State.admit(circ(), Retry.CircuitHalf{1n}, 500n)), show.t1((Retry.CircuitHalf{1n}, False{})))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 1 fixtures")
