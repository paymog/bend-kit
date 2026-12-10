# Bitcoin transactions: legacy and SegWit (BIP144) serialization with proven round trip and canonical parse, txid, wtxid, BIP143/BIP341 sighashes, PSBT, and addresses. Source: https://github.com/paymog/bend-kit/tree/main/bitcoin
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.2.2/crypto.bend as Crypto
import ./tx.bend as Tx
import ./sighash.bend as Sig
import ./psbt.bend as Psbt
import ./address.bend as Addr

def hash.of(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{(+n, a)}:
      Crypto.sha256.words(n, a)

# Double SHA-256, as Bitcoin hashes transactions and blocks.
def hash256(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+n, a} = b
  do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.sha256.words(n, a)
    hash.of(r)

# The txid in internal byte order: hash256 of the legacy form. Block explorers show it reversed.
def txid(+tx: Tx.Tx) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  hash256(Tx.to_bytes(Tx.serialize.legacy(tx)))

# The wtxid: hash256 of the full serialization (BIP141).
def wtxid(+tx: Tx.Tx) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  hash256(Tx.to_bytes(Tx.serialize(tx)))

def sha256(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+n, a} = b
  Crypto.sha256.words(n, a)

def joined(r: Result<&1, &1, U32 & String, Bytes.Bytes>, h: Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r h:
    case Done{b} Done{(+n, a)}:
      Done{Bytes.append(Bytes.Bytes{n, a}, b)}
    case Fail{e} _:
      Fail{e}
    case Done{b} Fail{e}:
      Fail{e}

def raw(+xs: List<&2, Nat>, r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r:
    case Done{b}:
      Done{Bytes.append(Tx.to_bytes(xs), b)}
    case Fail{e}:
      Fail{e}

# The octets of a signature message: each hashed piece becomes its SHA-256 or double SHA-256.
def message(ps: List<&2, Sig.Piece>) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  match ps:
    case Nil{}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        return Done{Bytes.new(0)}
    case Con{Sig.Raw{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        return raw(xs, r)
    case Con{Sig.Hashed{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(xs))
        return joined(r, h)
    case Con{Sig.Hashed2{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- hash256(Tx.to_bytes(xs))
        return joined(r, h)

def missing() -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
    return Fail{(22, "no signature message for this input and type")}

def hash.msg(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{b}:
      hash256(b)

def sighash.v0(m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match m:
    case None{}:
      missing()
    case Some{+ps}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(ps)
        hash.msg(r)

# The BIP143 sighash of input i, which spends script code sc holding amount a, with type t.
# Fails when input i is missing, or for SINGLE when output i is missing.
def sighash.bip143(+tx: Tx.Tx, +i: Nat, +sc: List<&2, Nat>, +a: Tx.Sats, +t: Nat) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  sighash.v0(Sig.bip143(tx, i, sc, a, t))

# SHA-256("TapSighash"), which BIP341 puts twice before the message.
def tag.half() -> List<&2, Nat>:
  [244n, 10n, 72n, 223n, 75n, 42n, 112n, 200n, 180n, 146n, 75n, 242n, 101n, 70n, 97n, 237n, 61n, 149n, 253n, 102n, 163n, 19n, 235n, 135n, 35n, 117n, 151n, 198n, 40n, 228n, 160n, 49n]

def tag() -> List<&2, Nat>:
  Tx.cat(tag.half(), tag.half())

def hash.tap(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{b}:
      sha256(Bytes.append(Tx.to_bytes(tag()), b))

def sighash.v1(m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match m:
    case None{}:
      missing()
    case Some{+ps}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(ps)
        hash.tap(r)

# The BIP341 key path sighash of input i with type t and optional annex ax. prevs are the spent outputs, in input order.
def sighash.bip341(+tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +t: Nat, ax: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  sighash.v1(Sig.bip341(tx, i, prevs, t, ax))

def four(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(+n, a)}:
      Done{List.take(&2, Nat, Tx.of_bytes(Bytes.Bytes{n, a}), 4n)}

# The Base58Check checksum: the first four octets of hash256 of the payload.
def checksum(+payload: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- hash256(Tx.to_bytes(payload))
    return four(r)

def check.text(+payload: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, String>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+c}:
      Done{Addr.check.encode(payload, c)}

def base58check.encode(+payload: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    r : Result<&1, &1, U32 & String, List<&2, Nat>> <- checksum(payload)
    return check.text(payload, r)

def check.match(+payload: List<&2, Nat>, +c: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match r:
    case Fail{e}:
      None{}
    case Done{+want}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Addr.same(want, c), Some{payload}, None{})

def check.verify(m: Maybe<&2, Addr.Check>) -> IO(Maybe<&2, List<&2, Nat>>):
  match m:
    case None{}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        return None{}
    case Some{Addr.Check{+payload, +c}}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, List<&2, Nat>> <- checksum(payload)
        return check.match(payload, c, r)

# The payload of a Base58Check string whose checksum matches, or None.
def base58check.decode(+s: String) -> IO(Maybe<&2, List<&2, Nat>>):
  check.verify(Addr.check.split(s))

def ok.text(+s: String) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    return Done{s}

# The address of a scriptPubKey on network n.
def address(+n: Addr.Network, s: Addr.Script) -> IO(Result<&1, &1, U32 & String, String>):
  match s:
    case Addr.P2PKH{+h}:
      base58check.encode(Con{Addr.p2pkh.prefix(n), h})
    case Addr.P2WPKH{+h}:
      ok.text(Addr.segwit.encode(n, 0n, h))
    case Addr.P2TR{+k}:
      ok.text(Addr.segwit.encode(n, 1n, k))

def witness.script(m: Maybe<&2, Addr.Witness>) -> Maybe<&2, Addr.Script>:
  match m:
    case Some{Addr.Witness{0n, +p}}:
      Bool.pick(Maybe<&2, Addr.Script>, Nat.is_eq(Tx.len(p), 20n), Some{Addr.P2WPKH{p}}, None{})
    case Some{Addr.Witness{1n, +p}}:
      Bool.pick(Maybe<&2, Addr.Script>, Nat.is_eq(Tx.len(p), 32n), Some{Addr.P2TR{p}}, None{})
    case _:
      None{}

def p2pkh.of(+n: Addr.Network, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Addr.Script>:
  match m:
    case Some{Con{+p, +h}}:
      Bool.pick(Maybe<&2, Addr.Script>, Bool.and(Nat.is_eq(p, Addr.p2pkh.prefix(n)), Nat.is_eq(Tx.len(h), 20n)), Some{Addr.P2PKH{h}}, None{})
    case _:
      None{}

def p2pkh.read(+n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  do IO<Maybe<&2, Addr.Script>>:
    m : Maybe<&2, List<&2, Nat>> <- base58check.decode(a)
    return p2pkh.of(n, m)

def script.or(m: Maybe<&2, Addr.Script>, +n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  match m:
    case Some{+s}:
      do IO<Maybe<&2, Addr.Script>>:
        return Some{s}
    case None{}:
      p2pkh.read(n, a)

# The P2PKH, P2WPKH, or P2TR scriptPubKey of an address on network n, or None.
def address.script(+n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  script.or(witness.script(Addr.segwit.decode(n, a)), n, a)

# A WIF private key on network n, for a compressed public key.
def wif.encode(+n: Addr.Network, +key: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  base58check.encode(Con{Addr.wif.prefix(n), Tx.cat(key, [1n])})

def wif.of(+n: Addr.Network, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match m:
    case Some{Con{+p, +rest}}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(Nat.is_eq(p, Addr.wif.prefix(n)), Bool.and(Nat.is_eq(Tx.len(rest), 33n), Addr.same(List.drop(&2, Nat, rest, 32n), [1n]))),
        Some{List.take(&2, Nat, rest, 32n)}, None{})
    case _:
      None{}

# The 32-octet private key of a compressed WIF on network n, or None.
def wif.decode(+n: Addr.Network, +s: String) -> IO(Maybe<&2, List<&2, Nat>>):
  do IO<Maybe<&2, List<&2, Nat>>>:
    m : Maybe<&2, List<&2, Nat>> <- base58check.decode(s)
    return wif.of(n, m)
