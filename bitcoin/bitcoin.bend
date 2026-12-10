# Bitcoin transactions: legacy and SegWit (BIP144) serialization with proven round trip and canonical parse, txid, wtxid, BIP143/BIP341 sighashes, and PSBT. Source: https://github.com/paymog/bend-kit/tree/main/bitcoin
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.2.2/crypto.bend as Crypto
import ./tx.bend as Tx
import ./sighash.bend as Sig
import ./psbt.bend as Psbt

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
