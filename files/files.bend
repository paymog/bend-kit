# POSIX paths plus directory and metadata effects. Source: https://github.com/paymog/bend-kit/tree/main/files
import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./pure.bend as Path

# The effects are thin OS calls; each failure is (errno, text).
#   import ./files/files.bend as Fs

type FileType is Data:
  Regular{}
  Directory{}
  Other{}

# size and whole Unix seconds are (hi, lo), each with 64 bits.
type Info is Data:
  Info{kind: FileType, size: Sigma<&2, &2, U32, _ => U32>, mtime: Sigma<&2, &2, U32, _ => U32>}

# Entry names, NUL-separated, in the order the OS gives them.
def list_dir.raw(path: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./effs/files.c"
  import "./effs/files.js"

# (kind, size, mtime); kind 0 is a regular file, 1 a directory, 2 other.
# Symbolic links are followed.
def stat.raw(path: String) ->
  IO(Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)>):
  import "./effs/files.c"
  import "./effs/files.js"

def mkdir(path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

# Removes a file or an empty directory.
def remove(path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

def rename(from: String, to: String) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

# Creates a new, empty, private directory under the system temp dir.
def temp_dir() -> IO(Result<&1, &1, U32 & String, String>):
  import "./effs/files.c"
  import "./effs/files.js"

# A successful zero-length read is EOF (or max = 0). Reads at most 1 MiB
# per call; a short read is not necessarily EOF. Errors retain the File.
def read.words(file: File, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/files.c"
  import "./effs/files.js"

# The size of an open file as (hi, lo): hi * 2^32 + lo bytes. Errors retain the File.
def size64(file: File) ->
  IO(File & Result<&1, &1, U32 & String, U32 & U32>):
  import "./effs/files.c"
  import "./effs/files.js"

# read.words at byte offset hi * 2^32 + lo. The file position does not move.
def read.words.at(file: File, hi: U32, lo: U32, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/files.c"
  import "./effs/files.js"

def read_bytes.wrap(result: Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  Result<&1, &1, U32 & String, Bytes.Bytes>:
  match result:
    case Fail{err}:
      Fail{err}
    case Done{(len, words)}:
      Done{Bytes.Bytes{len, words}}

def read_bytes.pair(pair: File & Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  File & Result<&1, &1, U32 & String, Bytes.Bytes>:
  match pair:
    case (handle, result):
      (handle, read_bytes.wrap(result))

# The existing Bytes layout, without an octet List or String.
def read_bytes(file: File, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, Bytes.Bytes>):
  do IO<File & Result<&1, &1, U32 & String, Bytes.Bytes>>:
    pair : File & Result<&1, &1, U32 & String, U32 & Array<U32>> <- read.words(file, max)
    return read_bytes.pair(pair)

# Writes the entire buffer or fails. Errors retain the File; writes before
# an error are not rolled back. A len beyond the word array fails EINVAL.
def write.words(file: File, len: U32, words: Array<U32>) ->
  IO(File & Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

def write_bytes(file: File, data: Bytes.Bytes) ->
  IO(File & Result<&1, &1, U32 & String, Unit>):
  Bytes.Bytes{len, buf} = data
  write.words(file, len, buf)

def list_dir.fin(r: Result<&1, &1, U32 & String, String>) ->
  Result<&1, &1, U32 & String, List<&2, String>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{s}:
      Done{List.sort(~String, ~String.is_le,
        List.filter(~String, ~(n => Bool.not(String.is_empty(n))),
          String.split(s, Chr{0})))}

# Entry names, without "." and "..", sorted.
def list_dir(path: String) ->
  IO(Result<&1, &1, U32 & String, List<&2, String>>):
  do IO<Result<&1, &1, U32 & String, List<&2, String>>>:
    r : Result<&1, &1, U32 & String, String> <- list_dir.raw(path)
    return list_dir.fin(r)

def stat.kind(+k: U32) -> FileType:
  Bool.pick(FileType, U32.is_eq(k, 0), Regular{},
    Bool.pick(FileType, U32.is_eq(k, 1), Directory{}, Other{}))

def stat.fin(r: Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)>) ->
  Result<&1, &1, U32 & String, Info>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(k, (size_hi, size_lo), (mtime_hi, mtime_lo))}:
      Done{Info{stat.kind(k), (size_hi, size_lo), (mtime_hi, mtime_lo)}}

def stat(path: String) -> IO(Result<&1, &1, U32 & String, Info>):
  do IO<Result<&1, &1, U32 & String, Info>>:
    r : Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)> <- stat.raw(path)
    return stat.fin(r)

def exists(path: String) -> IO(Bool):
  do IO<Bool>:
    r : Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)> <- stat.raw(path)
    return Result.is_done(&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32), r)

def mkdir_all.dir(r: Result<&1, &1, U32 & String, Info>) ->
  Result<&1, &1, U32 & String, Unit>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{Info{Directory{}, size, mtime}}:
      Done{Unit{}}
    case Done{i}:
      Fail{(17, "File exists")}

def mkdir_all.fail(exists: Bool, e: U32 & String,
  k: IO(Result<&1, &1, U32 & String, Unit>)) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match exists:
    case True{}:
      k
    case False{}:
      IO.pure(Result<&1, &1, U32 & String, Unit>, Fail{e})

def mkdir_all.step(r: Result<&1, &1, U32 & String, Unit>,
  k: IO(Result<&1, &1, U32 & String, Unit>)) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match r:
    case Fail{(+code, text)}:
      mkdir_all.fail(U32.is_eq(code, 17), (code, text), k)
    case Done{u}:
      k

def mkdir_all.go(segs: List<&2, String>, +at: String) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match segs:
    case Nil{}:
      do IO<Result<&1, &1, U32 & String, Unit>>:
        r : Result<&1, &1, U32 & String, Info> <- stat(at)
        return mkdir_all.dir(r)
    case Con{s, t}:
      +next = Path.path.join(at, s)
      do IO<Result<&1, &1, U32 & String, Unit>>:
        r : Result<&1, &1, U32 & String, Unit> <- mkdir(next)
        mkdir_all.step(r, mkdir_all.go(t, next))

# Creates the directory and any missing parents. Succeeds when it is
# already a directory; fails if a component is not a directory.
def mkdir_all(+path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  mkdir_all.go(
    List.filter(~String, ~(n => Bool.not(String.eq(n, ""))),
      String.split(path, '/')),
    Bool.pick(String, Path.path.is_absolute(path), "/", "."))
