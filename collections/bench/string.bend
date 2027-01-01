# OMap with String keys: put, then get, N keys that share a prefix (see README.md).
import Base
import ../../time/time.bend as Time
import ../omap.bend as O
import ../order.bend as Order

def names(n: Nat, +x: U32, acc: List<&2, String>) -> List<&2, String>:
  match n:
    case 0n:
      acc
    case 1n+p:
      +y = (x * 1664525 + 1013904223 : U32)
      names(p, y, Con{"object/" ++ U32.show(y), acc})

def fill(ks: List<&2, String>, m: O.OMap<String, U32>, +i: U32) -> O.OMap<String, U32>:
  match ks:
    case Nil{}:
      m
    case Con{k, t}:
      fill(t, O.OMap.put(~String, ~U32, ~Order.string, m, k, i), (i + 1 : U32))

def sum(ks: List<&2, String>, +m: O.OMap<String, U32>, +acc: U32) -> U32:
  match ks:
    case Nil{}:
      acc
    case Con{k, t}:
      sum(t, m, (acc + Maybe.default(&2, U32, O.OMap.get(~String, ~U32, ~Order.string, m, k), 0) : U32))

def count(ks: List<&2, String>, +n: U32) -> U32:
  match ks:
    case Nil{}:
      n
    case Con{k, t}:
      count(t, (n + 1 : U32))

def lap(op: String, t0: Time.Duration, t1: Time.Duration, +c: U32) -> IO(Unit):
  IO.print(op ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ U32.show(c))

def finish(get: Bool, t0: Time.Duration, ks: List<&2, String>, +m: O.OMap<String, U32>) -> IO(Unit):
  match get:
    case False{}:
      do IO<Unit>:
        +n : U32 = O.OMap.size(String, U32, m)
        IO.print("size\t0\t" ++ U32.show(n))
        t1 : Time.Duration <- Time.mono()
        lap("omap_put_string", t0, t1, n)
    case True{}:
      do IO<Unit>:
        IO.print("size\t0\t" ++ U32.show(O.OMap.size(String, U32, m)))
        t1 : Time.Duration <- Time.mono()
        +s : U32 = sum(ks, m, 0)
        IO.print("sum\t0\t" ++ U32.show(s))
        t2 : Time.Duration <- Time.mono()
        lap("omap_get_string", t1, t2, s)

def run(get: Bool) -> IO(Unit):
  +ks = names(65536n, 1, Nil{})
  do IO<Unit>:
    IO.print("keys\t0\t" ++ U32.show(count(ks, 0)))
    t0 : Time.Duration <- Time.mono()
    finish(get, t0, ks, fill(ks, O.OMap.new(String, U32), 0))

def choose(put: Bool, get: Bool) -> IO(Unit):
  match put get:
    case True{} _:
      run(False{})
    case False{} True{}:
      run(True{})
    case False{} False{}:
      IO.print("expected put or get")

def select(args: List<&1, String>) -> IO(Unit):
  match args:
    case program <> +op <> Nil{}:
      choose(String.eq(op, "put"), String.eq(op, "get"))
    case _:
      IO.print("expected put or get")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    select(args)
