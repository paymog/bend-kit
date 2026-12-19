# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./parse.bend as P

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def cur(s: String, +o: U32, n: Nat) -> P.Cur:
  P.Cur{s, o, n}

def is_a(+c: U32) -> Bool:
  U32.is_eq(c, 97)

def a(c: P.Cur) -> P.Res<U32>:
  P.char(97, c)

def b(c: P.Cur) -> P.Res<U32>:
  P.char(98, c)

def comma(c: P.Cur) -> P.Res<U32>:
  P.char(44, c)

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t2(v: P.Cur) -> String:
  match v:
    case P.Cur{x0, x1, x2}:
      "Cur{" ++ show.str(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ Nat.show(x2) ++ "}"

def show.t1(v: P.Res<U32>) -> String:
  match v:
    case P.Ok{x0, x1}:
      "Ok{" ++ U32.show(x0) ++ ", " ++ show.t2(x1) ++ "}"
    case P.Err{x0, x1}:
      "Err{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def show.t3(v: P.Res<String>) -> String:
  match v:
    case P.Ok{x0, x1}:
      "Ok{" ++ show.str(x0) ++ ", " ++ show.t2(x1) ++ "}"
    case P.Err{x0, x1}:
      "Err{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def show.t5(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t4(v: P.Res<Maybe<&2, U32>>) -> String:
  match v:
    case P.Ok{x0, x1}:
      "Ok{" ++ show.t5(x0) ++ ", " ++ show.t2(x1) ++ "}"
    case P.Err{x0, x1}:
      "Err{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def show.t7.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t7.go(t)

def show.t7(xs: List<&2, U32>) -> String:
  "[" ++ show.t7.go(xs)

def show.t6(v: P.Res<List<&2, U32>>) -> String:
  match v:
    case P.Ok{x0, x1}:
      "Ok{" ++ show.t7(x0) ++ ", " ++ show.t2(x1) ++ "}"
    case P.Err{x0, x1}:
      "Err{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # Primitives
    # ----------
    fx("satisfy_ok", show.t1(P.satisfy(~is_a, "a", P.start("ax"))), show.t1(P.Ok{97, cur("x", 1, 1n)}))
    fx("satisfy_err", show.t1(P.satisfy(~is_a, "an a", P.start("x"))), show.t1(P.Err{0, "an a"}))
    fx("lit_err", show.t3(P.lit("nx", P.start("null"))), show.t3(P.Err{0, "\"nx\""}))
    # Combinators
    # -----------
    fx("map_ok", show.t1(P.map(~U32, ~U32, ~(x => (x + 1 : U32)), ~a, P.start("a"))), show.t1(P.Ok{98, cur("", 1, 0n)}))
    fx("map_err", show.t1(P.map(~U32, ~U32, ~(x => (x + 1 : U32)), ~a, P.start("b"))), show.t1(P.Err{0, "\"a\""}))
    fx("bind_ok", show.t1(P.bind(~U32, ~U32, ~a, ~(x => c => P.char((x + 1 : U32), c)), P.start("ab"))), show.t1(P.Ok{98, cur("", 2, 0n)}))
    fx("bind_err", show.t1(P.bind(~U32, ~U32, ~a, ~(x => c => P.char((x + 1 : U32), c)), P.start("aa"))), show.t1(P.Err{1, "\"b\""}))
    fx("left_ok", show.t1(P.left(~U32, ~U32, ~a, ~b, P.start("ab"))), show.t1(P.Ok{97, cur("", 2, 0n)}))
    fx("right_ok", show.t1(P.right(~U32, ~U32, ~a, ~b, P.start("ab"))), show.t1(P.Ok{98, cur("", 2, 0n)}))
    fx("alt_first", show.t1(P.alt(~U32, ~a, ~b, P.start("a"))), show.t1(P.Ok{97, cur("", 1, 0n)}))
    fx("alt_second", show.t1(P.alt(~U32, ~a, ~b, P.start("b"))), show.t1(P.Ok{98, cur("", 1, 0n)}))
    # Both fail at the same offset: both wants.
    fx("alt_err_join", show.t1(P.alt(~U32, ~a, ~b, P.start("c"))), show.t1(P.Err{0, "\"a\" or \"b\""}))
    # The branch that got further names the error.
    fx("alt_err_further", show.t1(P.alt(~U32, ~(c => P.right(~U32, ~U32, ~a, ~a, c)), ~b, P.start("ac"))), show.t1(P.Err{1, "\"a\""}))
    fx("opt_some", show.t4(P.opt(~U32, ~a, P.start("a"))), show.t4(P.Ok{Some{97}, cur("", 1, 0n)}))
    fx("opt_none", show.t4(P.opt(~U32, ~a, P.start("b"))), show.t4(P.Ok{None{}, cur("b", 0, 1n)}))
    fx("many_run", show.t6(P.many(~U32, ~a, P.start("aab"))), show.t6(P.Ok{[97, 97], cur("b", 2, 1n)}))
    fx("many_zero", show.t6(P.many(~U32, ~a, P.start("b"))), show.t6(P.Ok{Nil{}, cur("b", 0, 1n)}))
    fx("many1_run", show.t6(P.many1(~U32, ~a, P.start("aa"))), show.t6(P.Ok{[97, 97], cur("", 2, 0n)}))
    fx("many1_err", show.t6(P.many1(~U32, ~a, P.start("b"))), show.t6(P.Err{0, "\"a\""}))
    fx("text_ok", show.t3(P.text(~List<&2, U32>, ~(c => P.many(~U32, ~a, c)), P.start("aab"))), show.t3(P.Ok{"aa", cur("b", 2, 1n)}))
    fx("sep_by1_run", show.t6(P.sep_by1(~U32, ~U32, ~a, ~comma, P.start("a,a"))), show.t6(P.Ok{[97, 97], cur("", 3, 0n)}))
    # A trailing separator is left in the input.
    fx("sep_by1_trailing", show.t6(P.sep_by1(~U32, ~U32, ~a, ~comma, P.start("a,"))), show.t6(P.Ok{[97], cur(",", 1, 1n)}))
    fx("sep_by_zero", show.t6(P.sep_by(~U32, ~U32, ~a, ~comma, P.start("b"))), show.t6(P.Ok{Nil{}, cur("b", 0, 1n)}))
    fx("run_ok", show.t1(P.run(~U32, ~a, "a")), show.t1(P.Ok{97, cur("", 1, 0n)}))
    fx("run_extra", show.t1(P.run(~U32, ~a, "ab")), show.t1(P.Err{1, "end of input"}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 25 fixtures")
