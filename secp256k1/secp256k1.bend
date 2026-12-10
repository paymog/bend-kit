# ECDSA, BIP340 Schnorr signatures, and BIP32/BIP341 key tweaks on secp256k1 through libsecp256k1. Source: https://github.com/paymog/bend-kit/tree/main/secp256k1
import Base

# Bytes travel as (len, words): len octets, four to a U32 word, low byte first, as in the crypto package.
# Every def loads libsecp256k1 from BEND_LIBSECP256K1 or the system paths; without it, Fail ENOENT (2).
# Bad lengths, keys, points, and tweaks give Fail EINVAL (22) with a reason. Secret inputs are wiped after use.
# Public keys come out as 33-octet compressed SEC1 points; x-only keys (BIP340) are 32 octets.

# The 32 octets are a valid secret key: not zero and below the group order n.
def seckey.verify.words(klen: U32, key: Array<U32>) -> IO(Bool):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

def pubkey.create.words(klen: U32, key: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# The BIP340 x-only public key of a secret key.
def xonly.create.words(klen: U32, key: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# ECDSA over a 32-octet hash with an RFC 6979 nonce. Gives compact r || s (64 octets) with low S, as Bitcoin needs.
def ecdsa.sign.words(klen: U32, key: Array<U32>, hlen: U32, hash: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# The public key is 33 or 65 octets. Done False for a wrong, malformed, or high-S signature.
def ecdsa.verify.words(plen: U32, pub: Array<U32>, hlen: U32, hash: Array<U32>, slen: U32, sig: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, Bool>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# Compact r || s to strict DER, as in Bitcoin script signatures (BIP66).
def ecdsa.der.words(slen: U32, sig: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

def ecdsa.from_der.words(dlen: U32, der: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# BIP340 Schnorr signature (64 octets) of a message of any length. Pass 32 octets of fresh randomness as aux.
def schnorr.sign.words(klen: U32, key: Array<U32>, mlen: U32, msg: Array<U32>, alen: U32, aux: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# Done False for a wrong or malformed signature; Fail EINVAL when the x-only key is not on the curve.
def schnorr.verify.words(xlen: U32, xonly: Array<U32>, mlen: U32, msg: Array<U32>, slen: U32, sig: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, Bool>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# (key + tweak) mod n, for BIP32 private child keys. Fails when the tweak is not below n or the sum is zero.
def seckey.tweak_add.words(klen: U32, key: Array<U32>, tlen: U32, tweak: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# pub + tweak * G, for BIP32 public child keys.
def pubkey.tweak_add.words(plen: U32, pub: Array<U32>, tlen: U32, tweak: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# The BIP341 key-path secret: the key, negated when its point has odd y, plus the tweak.
# Its x-only key equals xonly.tweak_add of the key's x-only key and the same tweak.
def seckey.xonly_tweak_add.words(klen: U32, key: Array<U32>, tlen: U32, tweak: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"

# The BIP341 output key P + tweak * G, where P has the given x and even y. Gives it compressed:
# the first octet (2 or 3) is the parity that a script-path control block needs, and the rest is the x-only key.
def xonly.tweak_add.words(xlen: U32, xonly: Array<U32>, tlen: U32, tweak: Array<U32>) ->
  IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/secp256k1.c"
  import "./effs/secp256k1.js"
