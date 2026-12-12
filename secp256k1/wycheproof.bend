# Wycheproof ecdsa_secp256k1_sha256_bitcoin_test.json (wycheproof.txt): DER signatures over SHA-256, where Bitcoin accepts only strict DER and low S.
import Base
import ./secp256k1.bend as S
import ../bytes/bytes.bend as Bytes
import ../crypto/crypto.bend as C

def B.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.from_string("")
    case Some{b}:
      b

def B(+s: String) -> Bytes.Bytes:
  B.of(Bytes.from_hex(s))

def verdict(r: Result<&1, &1, U32 & String, Bool>) -> String:
  match r:
    case Fail{(+code, why)}:
      "fail " ++ why
    case Done{True{}}:
      "true"
    case Done{False{}}:
      "false"

def verify.b(p: Bytes.Bytes, h: Bytes.Bytes, s: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+pn, pa} = p
  Bytes.Bytes{+hn, ha} = h
  Bytes.Bytes{+sn, sa} = s
  do IO<String>:
    r : Result<&1, &1, U32 & String, Bool> <- S.ecdsa.verify.words(pn, pa, hn, ha, sn, sa)
    return verdict(r)

def verify.r(+pub: String, h: Result<&1, &1, U32 & String, U32 & Array<U32>>, c: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(String):
  match h c:
    case Done{(+hn, ha)} Done{(+cn, ca)}:
      verify.b(B(pub), Bytes.Bytes{hn, ha}, Bytes.Bytes{cn, ca})
    case Fail{(+code, why)} _:
      do IO<String>:
        return "hash fail " ++ why
    case Done{x} Fail{(+code, why)}:
      do IO<String>:
        return "der refused: " ++ why

def sha256.b(m: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+mn, ma} = m
  C.sha256.words(mn, ma)

def from_der.b(s: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+sn, sa} = s
  S.ecdsa.from_der.words(sn, sa)

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

# A valid case must parse from DER and verify; an invalid case must not.
def vector(+id: String, +valid: Bool, +pub: String, +msg: String, +sig: String) -> IO(Unit):
  do IO<Unit>:
    h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256.b(B(msg))
    c : Result<&1, &1, U32 & String, U32 & Array<U32>> <- from_der.b(B(sig))
    +v : String <- verify.r(pub, h, c)
    ok(Bool.pick(Bool, valid, String.eq(v, "true"), Bool.not(String.eq(v, "true"))), "wycheproof " ++ id, v)

def field(+s: String) -> String:
  Bool.pick(String, String.eq(s, "-"), "", s)

# Each line is: id, valid or invalid, public key, message ("-" when empty), DER signature, then "." so a newline cannot touch the signature.
def row(fs: List<&2, String>) -> IO(Unit):
  match fs:
    case Con{+id, Con{+v, Con{+p, Con{+m, Con{+s, Con{+e, Nil{}}}}}}}:
      vector(id, String.eq(v, "valid"), p, field(m), s)
    case _:
      IO.die(Unit, 1, "wycheproof.txt: a line must have six fields")

def fin(f: File, +n: Nat) -> IO(Nat):
  do IO<Nat>:
    File.close(f)
    return n

def step(fuel: Nat, +n: Nat, p: File & Result<&1, &1, U32 & String, String>) -> IO(Nat):
  match fuel:
    case 0n:
      match p:
        case (f, r):
          fin(f, n)
    case 1n+k:
      match p:
        case (f, Fail{(+c, why)}):
          do IO<Nat>:
            File.close(f)
            IO.die(Nat, 1, "wycheproof.txt: " ++ why)
        case (f, Done{s}):
          match s:
            case SNil{}:
              fin(f, n)
            case SCon{+h, +t}:
              do IO<Nat>:
                row(String.split(SCon{h, t}, ' '))
                q : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 16384)
                step(k, Nat.add(n, 1n), q)

def opened(r: Result<&1, &1, U32 & String, File>) -> IO(Nat):
  match r:
    case Fail{(+c, why)}:
      IO.die(Nat, 1, "wycheproof.txt: " ++ why)
    case Done{f}:
      do IO<Nat>:
        q : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 16384)
        step(1000n, 0n, q)

# Every case of the set, read from wycheproof.txt so the native emitter does not meet one huge literal.
def all() -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, File> <- File.open("wycheproof.txt", "r")
    +n : Nat <- opened(r)
    ok(Nat.is_eq(n, 464n), "wycheproof all 464 vectors", Nat.show(n))
