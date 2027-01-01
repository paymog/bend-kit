# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./tty.bend as Tty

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
    fx("wide", U32.show(Tty.width("A界")), U32.show(3))
    fx("combining", U32.show(Tty.width("e\u{301}")), U32.show(1))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 2 fixtures")
