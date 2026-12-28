# Pure result conversion and error classification for subprocesses.
import Base
import bend-kit-bytes@0.4.1.0/bytes.bend as Bytes

def run.result(r: Result<&1, &1, U32 & String, U32 & (U32 & Array<U32>) & (U32 & Array<U32>)>) ->
  Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{(code, (n, out), (m, err))}:
      Done{(code, Bytes.Bytes{n, out}, Bytes.Bytes{m, err})}

def stdin.result(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{(n, words)}:
      Done{Bytes.Bytes{n, words}}

# A deadline miss: code is the host's ETIMEDOUT, passed as timeout (from
# etimedout()), since ETIMEDOUT differs between systems.
def timed_out(timeout: U32, code: U32) -> Bool:
  U32.is_eq(code, timeout)

# Output past max_out: EFBIG is 27 on Linux and macOS.
def too_big(code: U32) -> Bool:
  U32.is_eq(code, 27)
