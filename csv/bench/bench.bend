# CSV benchmark: run one operation per process (see README.md).
import Base
import ../../time/time.bend as Time
import ../csv.bend as Csv
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

def hash(s: String, h: U32) -> U32:
  match s:
    case SNil{}: h
    case SCon{Chr{c}, t}: hash(t, (h * 31 + c : U32))

def fields(fs: List<&1, Bytes.Bytes>, h: U32) -> U32:
  match fs:
    case Nil{}: (h * 31 + 30 : U32)
    case Con{f, t}: fields(t, (hash(Bytes.to_string(f), h) * 31 + 31 : U32))

def rows(rs: List<&1, List<&1, Bytes.Bytes>>, h: U32) -> U32:
  match rs:
    case Nil{}: h
    case Con{r, t}: rows(t, fields(r, h))

def lap(name: String, t0: Time.Duration, t1: Time.Duration, sum: U32) -> IO(Unit):
  IO.print(name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ U32.show(sum))

def parsed(t0: Time.Duration, r: Result<&1, &1, U32, List<&1, List<&1, Bytes.Bytes>>>) -> IO(Unit):
  match r:
    case Fail{at}: IO.print("failed at " ++ U32.show(at))
    case Done{rs}:
      do IO<Unit>:
        t1 : Time.Duration <- Time.mono()
        lap("parse", t0, t1, rows(rs, 0))

def encoded(t0: Time.Duration, out: Bytes.Bytes) -> IO(Unit):
  do IO<Unit>:
    t1 : Time.Duration <- Time.mono()
    lap("encode", t0, t1, hash(Bytes.to_string(out), 0))

# The input uses control characters absent from all fields, so no CSV parse is needed.
def unpack(xs: List<&1, Bytes.Bytes>, acc: List<&1, List<&1, Bytes.Bytes>>) -> List<&1, List<&1, Bytes.Bytes>>:
  match xs:
    case Nil{}: List.reverse(&1, List<&1, Bytes.Bytes>, acc)
    case Con{h, t}: unpack(t, Bytes.split(h, SCon{Chr{31}, SNil{}}) <> acc)

def run(parse: Bool, b: Bytes.Bytes) -> IO(Unit):
  match parse:
    case True{}:
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        parsed(t0, Csv.parse(b))
    case False{}:
      rs = unpack(Bytes.split(b, SCon{Chr{30}, SNil{}}), Nil{})
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        encoded(t0, Csv.encode(rs))

def read(parse: Bool, m: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f, r) = m
  match r:
    case Fail{e}: File.close(f)
    case Done{s}:
      do IO<Unit>:
        File.close(f)
        run(parse, Bytes.from_string(s))

def opened(parse: Bool, r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{e}: IO.print("open failed")
    case Done{f}:
      do IO<Unit>:
        m : File & Result<&1, &1, U32 & String, String> <- File.read(f, 16777216)
        read(parse, m)

def start(+parse: Bool) -> IO(Unit):
  do IO<Unit>:
    f : Result<&1, &1, U32 & String, File> <- File.open(Bool.pick(String, parse, "out/doc.csv", "out/rows"), "r")
    opened(parse, f)

def select(args: List<&1, String>) -> IO(Unit):
  match args:
    case program <> op <> Nil{}: start(String.eq(op, "parse"))
    case _: IO.print("expected parse or encode")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    select(args)
