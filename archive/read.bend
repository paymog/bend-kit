import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-kit-zlib@0.8.0.0/native.bend as Zlib
import ./archive.bend as Archive

# One member: its name and contents as raw bytes, its method (0 stored, 8 DEFLATE), and its CRC-32.
type Entry is Type:
  Entry{name: Bytes.Bytes, data: Bytes.Bytes, method: U32, crc: U32}

def inflated(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r:
    case Fail{e}:
      (+code, msg) = e
      Fail{Bool.pick(U32 & String, U32.is_eq(code, 27), (22, "entry size differs from the central directory"), (code, "DEFLATE entry: " ++ msg))}
    case Done{b}:
      Done{b}

# Output past size is refused inside libz, so a bomb never grows beyond its declared size.
def inflate.of(+size: U32, b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
    r : Result<&1, &1, U32 & String, Bytes.Bytes> <- Zlib.libz.inflate.raw(size, b)
    return inflated(r)

def decode(stored: Bool, +size: U32, raw: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  match stored:
    case True{}:
      IO.pure(Result<&1, &1, U32 & String, Bytes.Bytes>, Done{raw})
    case False{}:
      inflate.of(size, raw)

def one.put(r: Result<&1, &1, U32 & String, Bytes.Bytes>, nm: Bytes.Bytes, +method: U32, +crc: U32, +left: U32, +size: U32, acc: List<&1, Entry>) -> Result<&1, &1, U32 & String, U32 & List<&1, Entry>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{b}:
      Done{((left - size : U32), Con{Entry{nm, b, method, crc}, acc})}

def one.data(r: Bytes.Bytes & Bytes.Bytes, nm: Bytes.Bytes, +method: U32, +crc: U32, +size: U32, +left: U32, acc: List<&1, Entry>) -> IO(Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>):
  (input, raw) = r
  do IO<Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>>:
    out : Result<&1, &1, U32 & String, Bytes.Bytes> <- decode(U32.is_eq(method, 0), size, raw)
    return (input, one.put(Archive.check(size, crc, out), nm, method, crc, left, size, acc))

def one.name(r: Bytes.Bytes & Bytes.Bytes, +method: U32, +crc: U32, +packed: U32, +size: U32, +data: U32, +left: U32, acc: List<&1, Entry>) -> IO(Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>):
  (input, nm) = r
  one.data(Bytes.slice(input, data, packed), nm, method, crc, size, left, acc)

# left: the output still allowed under the caller's max.
def one.cap(over: Bool, input: Bytes.Bytes, +hd: Archive.Header, +left: U32, acc: List<&1, Entry>) -> IO(Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>):
  match over:
    case True{}:
      IO.pure(Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>, (input, Fail{(27, "archive output is larger than max")}))
    case False{}:
      Archive.Header{+name, +nlen, +method, +crc, +packed, +size, +data} = hd
      one.name(Bytes.slice(input, name, nlen), method, crc, packed, size, data, left, acc)

def one(+hd: Archive.Header, input: Bytes.Bytes, +left: U32, acc: List<&1, Entry>) -> IO(Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>):
  Archive.Header{name, nlen, method, crc, packed, +size, data} = hd
  one.cap(U32.is_lt(left, size), input, hd, left, acc)

def run.fin(res: Result<&1, &1, U32 & String, U32 & List<&1, Entry>>) -> Result<&1, &1, U32 & String, List<&1, Entry>>:
  match res:
    case Fail{e}:
      Fail{e}
    case Done{(left, acc)}:
      Done{List.reverse(&1, Entry, acc)}

def run(xs: List<&2, Archive.Header>, st: Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>>) -> IO(Result<&1, &1, U32 & String, List<&1, Entry>>):
  match xs:
    case Nil{}:
      (input, res) = st
      IO.pure(Result<&1, &1, U32 & String, List<&1, Entry>>, run.fin(res))
    case Con{hd, t}:
      (input, res) = st
      match res:
        case Fail{e}:
          IO.pure(Result<&1, &1, U32 & String, List<&1, Entry>>, Fail{e})
        case Done{(+left, acc)}:
          do IO<Result<&1, &1, U32 & String, List<&1, Entry>>>:
            next : Bytes.Bytes & Result<&1, &1, U32 & String, U32 & List<&1, Entry>> <- one(hd, input, left, acc)
            run(t, next)

def read.of(r: Bytes.Bytes & Result<&1, &1, U32 & String, List<&2, Archive.Header>>, +max: U32) -> IO(Result<&1, &1, U32 & String, List<&1, Entry>>):
  (input, res) = r
  match res:
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, List<&1, Entry>>, Fail{e})
    case Done{xs}:
      run(xs, (input, Done{(max, Nil{})}))

# Every entry of a ZIP archive, in central directory order, or the first problem found.
# Stored (0) and DEFLATE (8) entries only; no ZIP64, encryption, or multi-disk archives.
# Output past max bytes in total fails with 27 (EFBIG). Malformed ZIP fails with 22 (EINVAL); libz load and allocation errors keep their host codes.
def read(max: U32, input: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&1, Entry>>):
  read.of(Archive.headers(input), max)
