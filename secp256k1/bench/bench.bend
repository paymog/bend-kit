# secp256k1 benchmark: N chained ECDSA and BIP340 sign-and-verify rounds (see README.md).
import Base
import ../../time/time.bend as Time
import ../secp256k1.bend as S
import ../../bytes/bytes.bend as Bytes

def die(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Bytes.Bytes):
  match r:
    case Fail{(+code, why)}:
      IO.die(Bytes.Bytes, 1, why)
    case Done{(+len, buf)}:
      do IO<Bytes.Bytes>:
        return Bytes.Bytes{len, buf}

def check(r: Result<&1, &1, U32 & String, Bool>) -> IO(Unit):
  match r:
    case Done{True{}}:
      do IO<Unit>:
        return Unit{}
    case _:
      IO.die(Unit, 1, "verify failed")

def ecdsa.sign(k: Bytes.Bytes, h: Bytes.Bytes) -> IO(Bytes.Bytes):
  Bytes.Bytes{+kn, kb} = k
  Bytes.Bytes{+hn, hb} = h
  do IO<Bytes.Bytes>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- S.ecdsa.sign.words(kn, kb, hn, hb)
    die(r)

def ecdsa.verify(p: Bytes.Bytes, h: Bytes.Bytes, s: Bytes.Bytes) -> IO(Unit):
  Bytes.Bytes{+pn, pb} = p
  Bytes.Bytes{+hn, hb} = h
  Bytes.Bytes{+sn, sb} = s
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, Bool> <- S.ecdsa.verify.words(pn, pb, hn, hb, sn, sb)
    check(r)

def schnorr.sign.go(k: Bytes.Bytes, m: Bytes.Bytes, a: Bytes.Bytes) -> IO(Bytes.Bytes):
  Bytes.Bytes{+kn, kb} = k
  Bytes.Bytes{+mn, mb} = m
  Bytes.Bytes{+an, ab} = a
  do IO<Bytes.Bytes>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- S.schnorr.sign.words(kn, kb, mn, mb, an, ab)
    die(r)

def schnorr.sign(k: Bytes.Bytes, m: Bytes.Bytes) -> IO(Bytes.Bytes):
  schnorr.sign.go(k, m, Bytes.new(32))

def schnorr.verify(x: Bytes.Bytes, m: Bytes.Bytes, s: Bytes.Bytes) -> IO(Unit):
  Bytes.Bytes{+xn, xb} = x
  Bytes.Bytes{+mn, mb} = m
  Bytes.Bytes{+sn, sb} = s
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, Bool> <- S.schnorr.verify.words(xn, xb, mn, mb, sn, sb)
    check(r)

def key.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def key() -> Bytes.Bytes:
  key.of(Bytes.from_hex(String.repeat("01", 32n)))

# A round signs h, verifies, and returns the key and the signature. The next h is its first 32 octets.
def ecdsa.round.c(pp: Bytes.Bytes & Bytes.Bytes, h: Bytes.Bytes, s1: Bytes.Bytes, s2: Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (p1, p2) = pp
  do IO<Bytes.Bytes & Bytes.Bytes>:
    ecdsa.verify(p1, h, s1)
    return (p2, s2)

def ecdsa.round.b(p: Bytes.Bytes, h: Bytes.Bytes, ss: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (s1, s2) = ss
  ecdsa.round.c(Bytes.clone(p), h, s1, s2)

def ecdsa.round.a(p: Bytes.Bytes, hh: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (h1, h2) = hh
  do IO<Bytes.Bytes & Bytes.Bytes>:
    s : Bytes.Bytes <- ecdsa.sign(key(), h1)
    ecdsa.round.b(p, h2, Bytes.clone(s))

def ecdsa.loop(n: Nat, st: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  match n:
    case 0n:
      (p, s) = st
      do IO<Bytes.Bytes & Bytes.Bytes>:
        return (p, s)
    case 1n+m:
      (p, s) = st
      Bytes.Bytes{+sn, sw} = s
      do IO<Bytes.Bytes & Bytes.Bytes>:
        r : Bytes.Bytes & Bytes.Bytes <- ecdsa.round.a(p, Bytes.clone(Bytes.Bytes{32, sw}))
        ecdsa.loop(m, r)

def schnorr.round.c(pp: Bytes.Bytes & Bytes.Bytes, h: Bytes.Bytes, s1: Bytes.Bytes, s2: Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (p1, p2) = pp
  do IO<Bytes.Bytes & Bytes.Bytes>:
    schnorr.verify(p1, h, s1)
    return (p2, s2)

def schnorr.round.b(p: Bytes.Bytes, h: Bytes.Bytes, ss: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (s1, s2) = ss
  schnorr.round.c(Bytes.clone(p), h, s1, s2)

def schnorr.round.a(p: Bytes.Bytes, hh: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  (h1, h2) = hh
  do IO<Bytes.Bytes & Bytes.Bytes>:
    s : Bytes.Bytes <- schnorr.sign(key(), h1)
    schnorr.round.b(p, h2, Bytes.clone(s))

def schnorr.loop(n: Nat, st: Bytes.Bytes & Bytes.Bytes) -> IO(Bytes.Bytes & Bytes.Bytes):
  match n:
    case 0n:
      (p, s) = st
      do IO<Bytes.Bytes & Bytes.Bytes>:
        return (p, s)
    case 1n+m:
      (p, s) = st
      Bytes.Bytes{+sn, sw} = s
      do IO<Bytes.Bytes & Bytes.Bytes>:
        r : Bytes.Bytes & Bytes.Bytes <- schnorr.round.a(p, Bytes.clone(Bytes.Bytes{32, sw}))
        schnorr.loop(m, r)

def lap(+op: String, t0: Time.Duration, t1: Time.Duration, st: Bytes.Bytes & Bytes.Bytes) -> IO(Unit):
  (p, s) = st
  IO.print(op ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ Bytes.to_hex(s))

def pub.of(~eff: U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), k: Bytes.Bytes) -> IO(Bytes.Bytes):
  Bytes.Bytes{+kn, kb} = k
  do IO<Bytes.Bytes>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- eff(kn, kb)
    die(r)

def main() -> IO(Unit):
  do IO<Unit>:
    p : Bytes.Bytes <- pub.of(~S.pubkey.create.words, key())
    t0 : Time.Duration <- Time.mono()
    e : Bytes.Bytes & Bytes.Bytes <- ecdsa.loop(1000n, (p, Bytes.new(32)))
    t1 : Time.Duration <- Time.mono()
    lap("ecdsa", t0, t1, e)
    x : Bytes.Bytes <- pub.of(~S.xonly.create.words, key())
    t2 : Time.Duration <- Time.mono()
    s : Bytes.Bytes & Bytes.Bytes <- schnorr.loop(1000n, (x, Bytes.new(32)))
    t3 : Time.Duration <- Time.mono()
    lap("schnorr", t2, t3, s)
