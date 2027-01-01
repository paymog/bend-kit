# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./notch.bend as Notch

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # A logfmt value is quoted when empty or when it has whitespace, control, '=', quote or DEL.
    fx("text_quote", Notch.render(Notch.text(Notch.Debug{}), None{}, Notch.Debug{}, "hi", [Notch.str("a", ""), Notch.str("b", "x=y"), Notch.str("c", "é/ok"), Notch.str("d e", "q\""), Notch.str("f", "x\u{a0}y"), Notch.str("g", "x\u{2003}y")]), "level=DEBUG msg=hi a=\"\" b=\"x=y\" c=é/ok \"d e\"=\"q\\\"\" f=\"x\u{a0}y\" g=\"x\u{2003}y\"")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 1 fixtures")
