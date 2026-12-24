# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./archive.bend as Archive
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

def empty_headers(r: Bytes.Bytes & Result<&1, &1, U32 & String, List<&2, Archive.Header>>) -> Bool:
  (b, out) = r
  match out:
    case Fail{e}:
      False{}
    case Done{xs}:
      match xs:
        case Nil{}:
          True{}
        case Con{h, t}:
          False{}

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("empty_zip", Bool.show(empty_headers(Archive.headers(Bytes.from_string(octets([80, 75, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))), Bool.show(True{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 1 fixtures")
