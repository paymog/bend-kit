# Bitcoin transactions: legacy and SegWit (BIP144) serialization with proven round trip and canonical parse, txid and wtxid. Source: https://github.com/paymog/bend-kit/tree/main/bitcoin
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.2.2/crypto.bend as Crypto
import ./tx.bend as Tx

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
