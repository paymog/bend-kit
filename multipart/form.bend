import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-crypto@0.2.2.2/crypto.bend as Crypto
import ./multipart.bend as Mp

def boundary.words(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, String>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(+n, w)}:
      Done{"bend-kit-" ++ Bytes.to_hex(Bytes.Bytes{n, w})}

# "bend-kit-" and 128 bits from the OS secure random source, as hex: 41 bchars.
def boundary.new() -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.random.words(16)
    return boundary.words(r)

def form.enc(+b: String, r: Result<&1, &1, String, Bytes.Bytes>) -> Result<&1, &1, U32 & String, String & Bytes.Bytes>:
  match r:
    case Fail{m}:
      Fail{(22, m)}
    case Done{body}:
      Done{(Mp.content_type(b), body)}

def form.of(r: Result<&1, &1, U32 & String, String>, parts: List<&1, Mp.Part>) -> Result<&1, &1, U32 & String, String & Bytes.Bytes>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+b}:
      form.enc(b, Mp.encode(b, parts))

# The Content-Type value and body for parts, under a fresh random boundary.
# Fails with the random source's error, or EINVAL (22) when encode fails.
def form(parts: List<&1, Mp.Part>) -> IO(Result<&1, &1, U32 & String, String & Bytes.Bytes>):
  do IO<Result<&1, &1, U32 & String, String & Bytes.Bytes>>:
    r : Result<&1, &1, U32 & String, String> <- boundary.new()
    return form.of(r, parts)
