# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Process
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t2(p: U32 & String) -> String:
  (a, b) = p
  "(" ++ U32.show(a) ++ ", " ++ show.str(b) ++ ")"

def packed.of(b: Bytes.Bytes) -> U32 & Array<U32>:
  Bytes.Bytes{n, words} = b
  (n, words)

def packed(s: String) -> U32 & Array<U32>:
  packed.of(Bytes.from_string(s))

def show.t5(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t4(p: Bytes.Bytes & Bytes.Bytes) -> String:
  (a, b) = p
  "(" ++ show.t5(a) ++ ", " ++ show.t5(b) ++ ")"

def show.t3(p: U32 & Bytes.Bytes & Bytes.Bytes) -> String:
  (a, b) = p
  "(" ++ U32.show(a) ++ ", " ++ show.t4(b) ++ ")"

def show.t1(r: Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t3(v) ++ "}"

def show.t6(p: Bool & Bool) -> String:
  (a, b) = p
  "(" ++ Bool.show(a) ++ ", " ++ Bool.show(b) ++ ")"

def show.t8(p: Bool & Bool & Bool) -> String:
  (a, b) = p
  "(" ++ Bool.show(a) ++ ", " ++ show.t6(b) ++ ")"

def show.t7(p: Bool & Bool & Bool & Bool) -> String:
  (a, b) = p
  "(" ++ Bool.show(a) ++ ", " ++ show.t8(b) ++ ")"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("run.failure", show.t1(Process.run.result(Fail{(2, "missing")})), show.t1(Fail{(2, "missing")}))
    fx("run.output", show.t1(Process.run.result(Done{(7, packed("ok"), packed("bad"))})), show.t1(Done{(7, Bytes.from_string("ok"), Bytes.from_string("bad"))}))
    # A deadline miss is the host's ETIMEDOUT, passed as timeout: 110 on Linux,
    # 60 on macOS.
    fx("timed_out.host", show.t6((Process.timed_out(110, 110), Process.timed_out(60, 60))), show.t6((True{}, True{})))
    # The other system's number is not a miss: on Linux 60 is ENOSTR. Nor are
    # EFBIG or success.
    fx("timed_out.other", show.t7((Process.timed_out(110, 60), Process.timed_out(60, 110), Process.timed_out(110, 27), Process.timed_out(110, 0))), show.t7((False{}, False{}, False{}, False{})))
    fx("too_big.efbig", Bool.show(Process.too_big(27)), Bool.show(True{}))
    fx("too_big.other", show.t8((Process.too_big(110), Process.too_big(60), Process.too_big(0))), show.t8((False{}, False{}, False{})))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 6 fixtures")
