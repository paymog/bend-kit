# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-collections@0.4.2.0/order.bend as Order
import ./pure.bend as P

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

# The run of plan p: no command has run before, and rs holds each command's result.
def exec(~K: Data, ~eq: K -> K -> Bool, p: List<&2, K>, +g: List<&2, P.Node<K>>, +stale: List<&2, K>, +rs: List<&2, Bool>) -> List<&2, P.Entry<K>>:
  P.exec(~K, ~eq, p, g, stale, Nil{}, rs)

# Parallel execution
# ------------------
# These hold for every node list p, stale set, limit, and order of finishes es.
# They take eq as sound and reflexive.

def prun(~K: Data, ~eq: K -> K -> Bool, es: List<&2, P.Fin<K>>, p: List<&2, K>, +g: List<&2, P.Node<K>>, +stale: List<&2, K>, +limit: Nat) -> P.Pool<K>:
  P.par(~K, ~eq, es, p, g, stale, limit, P.Pool{Nil{}, Nil{}, Nil{}})

# Fixtures
# --------
# A diamond: app requires lib and gen, and both require base.

def diamond() -> List<&2, P.Node<String>>:
  [P.Node{"app", ["lib", "gen"]}, P.Node{"lib", ["base"]}, P.Node{"gen", ["base"]}, P.Node{"base", []},
   P.Node{"a", ["b"]}, P.Node{"b", ["c"]}, P.Node{"c", ["a"]}, P.Node{"bad", ["nope"]}]

def order() -> List<&2, String>:
  ["base", "lib", "gen", "app"]

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t4(v: P.Status) -> String:
  match v:
    case P.Built{}:
      "Built"
    case P.Fresh{}:
      "Fresh"
    case P.Failed{}:
      "Failed"
    case P.Skipped{}:
      "Skipped"

def show.t3(v: P.Entry<String>) -> String:
  match v:
    case P.Entry{x0, x1}:
      "Entry{" ++ show.str(x0) ++ ", " ++ show.t4(x1) ++ "}"

def show.t2.go(xs: List<&2, P.Entry<String>>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t3(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, P.Entry<String>>) -> String:
  "[" ++ show.t2.go(xs)

def show.t5.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t5.go(t)

def show.t5(xs: List<&2, String>) -> String:
  "[" ++ show.t5.go(xs)

def show.t1(v: P.Pool<String>) -> String:
  match v:
    case P.Pool{x0, x1, x2}:
      "Pool{" ++ show.t2(x0) ++ ", " ++ show.t5(x1) ++ ", " ++ show.t5(x2) ++ "}"

def show.t7(v: P.Error<String>) -> String:
  match v:
    case P.Missing{x0, x1}:
      "Missing{" ++ show.str(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case P.Cycle{x0}:
      "Cycle{" ++ show.t5(x0) ++ "}"
    case P.Refused{}:
      "Refused"

def show.t6(r: Result<&2, &2, P.Error<String>, List<&2, String>>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t7(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t5(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # The diamond with room for two: base runs alone, lib and gen run together, then app.
    fx("fixture_par", show.t1(prun(~String, ~String.eq, [P.Fin{"base", True{}}, P.Fin{"gen", True{}}, P.Fin{"lib", True{}}, P.Fin{"app", True{}}], ["base", "lib", "gen", "app"], [P.Node{"app", ["lib", "gen"]}, P.Node{"lib", ["base"]}, P.Node{"gen", ["base"]}, P.Node{"base", []}], ["base", "lib", "gen", "app"], 2n)), show.t1(P.Pool{[P.Entry{"app", P.Built{}}, P.Entry{"lib", P.Built{}}, P.Entry{"gen", P.Built{}}, P.Entry{"base", P.Built{}}], Nil{}, ["app", "gen", "lib", "base"]}))
    fx("fixture_plan", show.t6(P.plan(~String, ~String.eq, diamond(), ["app"])), show.t6(Done{order()}))
    # A target that another target requires comes once.
    fx("fixture_plan_shared", show.t6(P.plan(~String, ~String.eq, diamond(), ["lib", "app", "base"])), show.t6(Done{order()}))
    fx("indexed_plan_shared", show.t6(P.plan.fast(~String, ~String.eq, ~Order.string, diamond(), ["lib", "app", "base"])), show.t6(Done{order()}))
    fx("first_definition", show.t6(P.plan.fast(~String, ~String.eq, ~Order.string, [P.Node{"a", ["b"]}, P.Node{"b", []}, P.Node{"a", ["a"]}], ["a", "b"])), show.t6(Done{["b", "a"]}))
    fx("fixture_cycle", show.t6(P.plan(~String, ~String.eq, diamond(), ["app", "b"])), show.t6(Fail{P.Cycle{["b", "c", "a", "b"]}}))
    fx("indexed_cycle", show.t6(P.plan.fast(~String, ~String.eq, ~Order.string, diamond(), ["app", "b"])), show.t6(Fail{P.Cycle{["b", "c", "a", "b"]}}))
    fx("fixture_missing", show.t6(P.plan(~String, ~String.eq, diamond(), ["bad"])), show.t6(Fail{P.Missing{"nope", ["bad"]}}))
    fx("indexed_missing", show.t6(P.plan.fast(~String, ~String.eq, ~Order.string, diamond(), ["bad"])), show.t6(Fail{P.Missing{"nope", ["bad"]}}))
    # A change to gen makes gen and app stale, not lib or base.
    fx("fixture_stale", show.t5(P.invalidate(~String, ~String.eq, order(), diamond(), ["gen"])), show.t5(["app", "gen"]))
    fx("fixture_reuse", show.t2(exec(~String, ~String.eq, order(), diamond(), ["app", "gen"], [True{}, True{}])), show.t2([P.Entry{"app", P.Built{}}, P.Entry{"gen", P.Built{}}, P.Entry{"lib", P.Fresh{}}, P.Entry{"base", P.Fresh{}}]))
    # gen fails, so app does not run.
    fx("fixture_failure", show.t2(exec(~String, ~String.eq, order(), diamond(), order(), [True{}, True{}, False{}, True{}])), show.t2([P.Entry{"app", P.Skipped{}}, P.Entry{"gen", P.Failed{}}, P.Entry{"lib", P.Built{}}, P.Entry{"base", P.Built{}}]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 12 fixtures")
