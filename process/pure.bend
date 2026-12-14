# Pure result conversion and error classification for subprocesses.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def run.result(r: Result<&1, &1, U32 & String, U32 & String & String>) ->
  Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{(code, out, err)}:
      Done{(code, Bytes.from_string(out), Bytes.from_string(err))}

# A deadline miss: code is the host's ETIMEDOUT, passed as timeout (from
# etimedout()), since ETIMEDOUT differs between systems.
def timed_out(timeout: U32, code: U32) -> Bool:
  U32.is_eq(code, timeout)

# Output past max_out: EFBIG is 27 on Linux and macOS.
def too_big(code: U32) -> Bool:
  U32.is_eq(code, 27)
