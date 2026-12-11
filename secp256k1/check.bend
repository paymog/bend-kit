import Base
import ./secp256k1.bend as S
import ../bytes/bytes.bend as Bytes
import ../crypto/crypto.bend as C
import ./wycheproof.bend as Wy

def B.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.from_string("")
    case Some{b}:
      b

def B(+s: String) -> Bytes.Bytes:
  B.of(Bytes.from_hex(s))

def out(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> String:
  match r:
    case Fail{(+code, why)}:
      "fail " ++ U32.show(code)
    case Done{(+len, buf)}:
      Bytes.to_hex(Bytes.Bytes{len, buf})

def truth(b: Bool) -> String:
  match b:
    case True{}:
      "true"
    case False{}:
      "false"

def verdict(r: Result<&1, &1, U32 & String, Bool>) -> String:
  match r:
    case Fail{(+code, why)}:
      "fail " ++ U32.show(code)
    case Done{b}:
      truth(b)

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

def expect(+name: String, +want: String, +got: String) -> IO(Unit):
  ok(String.eq(got, want), name, got)

def o1.b(~eff: U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), a: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+an, ab} = a
  do IO<String>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- eff(an, ab)
    return out(r)

def o1(~eff: U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), +a: String) -> IO(String):
  o1.b(~eff, B(a))

def o2.b(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), a: Bytes.Bytes, b: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+an, ab} = a
  Bytes.Bytes{+bn, bb} = b
  do IO<String>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- eff(an, ab, bn, bb)
    return out(r)

def o2(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), +a: String, +b: String) -> IO(String):
  o2.b(~eff, B(a), B(b))

def o3.b(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), a: Bytes.Bytes, b: Bytes.Bytes, c: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+an, ab} = a
  Bytes.Bytes{+bn, bb} = b
  Bytes.Bytes{+cn, cb} = c
  do IO<String>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- eff(an, ab, bn, bb, cn, cb)
    return out(r)

def o3(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>), +a: String, +b: String, +c: String) -> IO(String):
  o3.b(~eff, B(a), B(b), B(c))

def v3.b(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, Bool>), a: Bytes.Bytes, b: Bytes.Bytes, c: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+an, ab} = a
  Bytes.Bytes{+bn, bb} = b
  Bytes.Bytes{+cn, cb} = c
  do IO<String>:
    r : Result<&1, &1, U32 & String, Bool> <- eff(an, ab, bn, bb, cn, cb)
    return verdict(r)

def v3(~eff: U32 -> Array<U32> -> U32 -> Array<U32> -> U32 -> Array<U32> -> IO(Result<&1, &1, U32 & String, Bool>), +a: String, +b: String, +c: String) -> IO(String):
  v3.b(~eff, B(a), B(b), B(c))

def seckey.ok.b(a: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{+an, ab} = a
  do IO<String>:
    r : Bool <- S.seckey.verify.words(an, ab)
    return truth(r)

def seckey.ok(+a: String) -> IO(String):
  seckey.ok.b(B(a))

def rand32() -> IO(String):
  do IO<String>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- C.random.words(32)
    return out(r)

# BIP340 test-vectors.csv rows that carry a secret key: key, x-only key, aux, message, signature.
def bip340.sign(+name: String, +key: String, +pub: String, +aux: String, +msg: String, +sig: String) -> IO(Unit):
  do IO<Unit>:
    p : String <- o1(~S.xonly.create.words, key)
    expect(name ++ " pub", pub, p)
    s : String <- o3(~S.schnorr.sign.words, key, msg, aux)
    expect(name ++ " sig", sig, s)
    v : String <- v3(~S.schnorr.verify.words, pub, msg, sig)
    expect(name ++ " verify", "true", v)

def bip340.verify(+name: String, +pub: String, +msg: String, +sig: String, +want: String) -> IO(Unit):
  do IO<Unit>:
    v : String <- v3(~S.schnorr.verify.words, pub, msg, sig)
    expect(name, want, v)

# Expected values come from python-ecdsa (RFC 6979, SHA-256, low S), not from libsecp256k1.
def ecdsa(+name: String, +key: String, +pub: String, +hash: String, +sig: String, +der: String, +high: String) -> IO(Unit):
  do IO<Unit>:
    p : String <- o1(~S.pubkey.create.words, key)
    expect(name ++ " pub", pub, p)
    s : String <- o2(~S.ecdsa.sign.words, key, hash)
    expect(name ++ " sig", sig, s)
    d : String <- o1(~S.ecdsa.der.words, sig)
    expect(name ++ " der", der, d)
    c : String <- o1(~S.ecdsa.from_der.words, der)
    expect(name ++ " from der", sig, c)
    v : String <- v3(~S.ecdsa.verify.words, pub, hash, sig)
    expect(name ++ " verify", "true", v)
    h : String <- v3(~S.ecdsa.verify.words, pub, hash, high)
    expect(name ++ " rejects high S", "false", h)
    w : String <- v3(~S.ecdsa.verify.words, pub, String.repeat("00", 32n), sig)
    expect(name ++ " rejects other hash", "false", w)

def tweak(+name: String, +key: String, +pub: String, +xonly: String, +t: String, +sec_t: String, +pub_t: String, +xsec_t: String, +xpub_t: String) -> IO(Unit):
  do IO<Unit>:
    a : String <- o2(~S.seckey.tweak_add.words, key, t)
    expect(name ++ " seckey tweak", sec_t, a)
    b : String <- o2(~S.pubkey.tweak_add.words, pub, t)
    expect(name ++ " pubkey tweak", pub_t, b)
    x : String <- o1(~S.xonly.create.words, key)
    expect(name ++ " xonly", xonly, x)
    c : String <- o2(~S.seckey.xonly_tweak_add.words, key, t)
    expect(name ++ " xonly seckey tweak", xsec_t, c)
    d : String <- o2(~S.xonly.tweak_add.words, xonly, t)
    expect(name ++ " xonly tweak", xpub_t, d)

def has.parity(+h: String, +x: String) -> Bool:
  Bool.or(String.eq(h, "02" ++ x), String.eq(h, "03" ++ x))

# One random key, tweak, and hash: signatures verify, and each secret-side tweak matches its public-side tweak.
def prop.one(+k: String, +t: String, +h: String) -> IO(Unit):
  do IO<Unit>:
    +p : String <- o1(~S.pubkey.create.words, k)
    +s : String <- o2(~S.ecdsa.sign.words, k, h)
    +v : String <- v3(~S.ecdsa.verify.words, p, h, s)
    expect("random ecdsa verifies", "true", v)
    +w : String <- v3(~S.ecdsa.verify.words, p, t, s)
    expect("random ecdsa rejects other hash", "false", w)
    +d : String <- o1(~S.ecdsa.der.words, s)
    +c : String <- o1(~S.ecdsa.from_der.words, d)
    expect("random der round trip", s, c)
    +x : String <- o1(~S.xonly.create.words, k)
    +z : String <- o3(~S.schnorr.sign.words, k, h, t)
    +y : String <- v3(~S.schnorr.verify.words, x, h, z)
    expect("random schnorr verifies", "true", y)
    +u : String <- v3(~S.schnorr.verify.words, x, t, z)
    expect("random schnorr rejects other message", "false", u)
    +a : String <- o2(~S.seckey.tweak_add.words, k, t)
    +ap : String <- o1(~S.pubkey.create.words, a)
    +b : String <- o2(~S.pubkey.tweak_add.words, p, t)
    expect("random tweak commutes", ap, b)
    +e : String <- o2(~S.seckey.xonly_tweak_add.words, k, t)
    +ex : String <- o1(~S.xonly.create.words, e)
    +f : String <- o2(~S.xonly.tweak_add.words, x, t)
    ok(has.parity(f, ex), "random xonly tweak commutes", f)

def prop(n: Nat) -> IO(Unit):
  match n:
    case 0n:
      do IO<Unit>:
        return Unit{}
    case 1n+m:
      do IO<Unit>:
        k : String <- rand32()
        t : String <- rand32()
        h : String <- rand32()
        prop.one(k, t, h)
        prop(m)

def main() -> IO(Unit):
  do IO<Unit>:
    # BIP340 test-vectors.csv, every row.
    bip340.sign("bip340 0", "0000000000000000000000000000000000000000000000000000000000000003", "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9", "0000000000000000000000000000000000000000000000000000000000000000", "0000000000000000000000000000000000000000000000000000000000000000", "e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca821525f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0")
    bip340.sign("bip340 1", "b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfef", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "0000000000000000000000000000000000000000000000000000000000000001", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "6896bd60eeae296db48a229ff71dfe071bde413e6d43f917dc8dcf8c78de33418906d11ac976abccb20b091292bff4ea897efcb639ea871cfa95f6de339e4b0a")
    bip340.sign("bip340 2", "c90fdaa22168c234c4c6628b80dc1cd129024e088a67cc74020bbea63b14e5c9", "dd308afec5777e13121fa72b9cc1b7cc0139715309b086c960e18fd969774eb8", "c87aa53824b4d7ae2eb035a2b5bbbccc080e76cdc6d1692c4b0b62d798e6d906", "7e2d58d8b3bcdf1abadec7829054f90dda9805aab56c77333024b9d0a508b75c", "5831aaeed7b44bb74e5eab94ba9d4294c49bcf2a60728d8b4c200f50dd313c1bab745879a5ad954a72c45a91c3a51d3c7adea98d82f8481e0e1e03674a6f3fb7")
    bip340.sign("bip340 3", "0b432b2677937381aef05bb02a66ecd012773062cf3fa2549e44f58ed2401710", "25d1dff95105f5253c4022f628a996ad3a0d95fbf21d468a1b33f8c160d8f517", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "7eb0509757e246f19449885651611cb965ecc1a187dd51b64fda1edc9637d5ec97582b9cb13db3933705b32ba982af5af25fd78881ebb32771fc5922efc66ea3")
    bip340.verify("bip340 4", "d69c3509bb99e412e68b0fe8544e72837dfa30746d8be2aa65975f29d22dc7b9", "4df3c3f68fcc83b27e9d42c90431a72499f17875c81a599b566c9889b9696703", "00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c6376afb1548af603b3eb45c9f8207dee1060cb71c04e80f593060b07d28308d7f4", "true")
    bip340.verify("bip340 5 key off curve", "eefdea4cdb677750a420fee807eacf21eb9898ae79b9768766e4faa04a2d4a34", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "6cff5c3ba86c69ea4b7376f31a9bcb4f74c1976089b2d9963da2e5543e17776969e89b4c5564d00349106b8497785dd7d1d713a8ae82b32fa79d5f7fc407d39b", "fail 22")
    bip340.verify("bip340 6", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "fff97bd5755eeea420453a14355235d382f6472f8568a18b2f057a14602975563cc27944640ac607cd107ae10923d9ef7a73c643e166be5ebeafa34b1ac553e2", "false")
    bip340.verify("bip340 7", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "1fa62e331edbc21c394792d2ab1100a7b432b013df3f6ff4f99fcb33e0e1515f28890b3edb6e7189b630448b515ce4f8622a954cfe545735aaea5134fccdb2bd", "false")
    bip340.verify("bip340 8", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "6cff5c3ba86c69ea4b7376f31a9bcb4f74c1976089b2d9963da2e5543e177769961764b3aa9b2ffcb6ef947b6887a226e8d7c93e00c5ed0c1834ff0d0c2e6da6", "false")
    bip340.verify("bip340 9", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "0000000000000000000000000000000000000000000000000000000000000000123dda8328af9c23a94c1feecfd123ba4fb73476f0d594dcb65c6425bd186051", "false")
    bip340.verify("bip340 10", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "00000000000000000000000000000000000000000000000000000000000000017615fbaf5ae28864013c099742deadb4dba87f11ac6754f93780d5a1837cf197", "false")
    bip340.verify("bip340 11", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "4a298dacae57395a15d0795ddbfd1dcb564da82b0f269bc70a74f8220429ba1d69e89b4c5564d00349106b8497785dd7d1d713a8ae82b32fa79d5f7fc407d39b", "false")
    bip340.verify("bip340 12", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f69e89b4c5564d00349106b8497785dd7d1d713a8ae82b32fa79d5f7fc407d39b", "false")
    bip340.verify("bip340 13", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "6cff5c3ba86c69ea4b7376f31a9bcb4f74c1976089b2d9963da2e5543e177769fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141", "false")
    bip340.verify("bip340 14 key above p", "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30", "243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89", "6cff5c3ba86c69ea4b7376f31a9bcb4f74c1976089b2d9963da2e5543e17776969e89b4c5564d00349106b8497785dd7d1d713a8ae82b32fa79d5f7fc407d39b", "fail 22")
    bip340.sign("bip340 15", "0340034003400340034003400340034003400340034003400340034003400340", "778caa53b4393ac467774d09497a87224bf9fab6f6e68b23086497324d6fd117", "0000000000000000000000000000000000000000000000000000000000000000", "", "71535db165ecd9fbbc046e5ffaea61186bb6ad436732fccc25291a55895464cf6069ce26bf03466228f19a3a62db8a649f2d560fac652827d1af0574e427ab63")
    bip340.sign("bip340 16", "0340034003400340034003400340034003400340034003400340034003400340", "778caa53b4393ac467774d09497a87224bf9fab6f6e68b23086497324d6fd117", "0000000000000000000000000000000000000000000000000000000000000000", "11", "08a20a0afef64124649232e0693c583ab1b9934ae63b4c3511f3ae1134c6a303ea3173bfea6683bd101fa5aa5dbc1996fe7cacfc5a577d33ec14564cec2bacbf")
    bip340.sign("bip340 17", "0340034003400340034003400340034003400340034003400340034003400340", "778caa53b4393ac467774d09497a87224bf9fab6f6e68b23086497324d6fd117", "0000000000000000000000000000000000000000000000000000000000000000", "0102030405060708090a0b0c0d0e0f1011", "5130f39a4059b43bc7cac09a19ece52b5d8699d1a71e3c52da9afdb6b50ac370c4a482b77bf960f8681540e25b6771ece1e5a37fd80e5a51897c5566a97ea5a5")
    bip340.sign("bip340 18", "0340034003400340034003400340034003400340034003400340034003400340", "778caa53b4393ac467774d09497a87224bf9fab6f6e68b23086497324d6fd117", "0000000000000000000000000000000000000000000000000000000000000000", String.repeat("99", 100n), "403b12b0d8555a344175ea7ec746566303321e5dbfa8be6f091635163eca79a8585ed3e3170807e7c03b720fc54c7b23897fcba0e9d0b4a06894cfd249f22367")
    # ECDSA over SHA-256("Satoshi Nakamoto") and SHA-256("abc") with keys 1, the BIP340 key 1, and n - 1.
    ecdsa("ecdsa k=1 satoshi", "0000000000000000000000000000000000000000000000000000000000000001", "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "a0dc65ffca799873cbea0ac274015b9526505daaaed385155425f7337704883e", "934b1ea10a4b3c1757e2b0c017d0b6143ce3c9a7e6a4a49860d7a6ab210ee3d82442ce9d2b916064108014783e923ec36b49743e2ffa1c4496f01a512aafd9e5", "3045022100934b1ea10a4b3c1757e2b0c017d0b6143ce3c9a7e6a4a49860d7a6ab210ee3d802202442ce9d2b916064108014783e923ec36b49743e2ffa1c4496f01a512aafd9e5", "934b1ea10a4b3c1757e2b0c017d0b6143ce3c9a7e6a4a49860d7a6ab210ee3d8dbbd3162d46e9f9bef7feb87c16dc13b4f6568a87f4e83f728e2443ba586675c")
    ecdsa("ecdsa k=1 abc", "0000000000000000000000000000000000000000000000000000000000000001", "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "75601b1385909ea698e3fd6e26e5fa5105127bd2299d3ab0b9d9f93df5b8b99c28ae7cc8f969e6b6fb1feac477818a75a46e8c364e88dfdc9880e1a5175c4bd1", "3044022075601b1385909ea698e3fd6e26e5fa5105127bd2299d3ab0b9d9f93df5b8b99c022028ae7cc8f969e6b6fb1feac477818a75a46e8c364e88dfdc9880e1a5175c4bd1", "75601b1385909ea698e3fd6e26e5fa5105127bd2299d3ab0b9d9f93df5b8b99cd75183370696194904e0153b887e7589164050b060bfc05f27517ce7b8d9f570")
    ecdsa("ecdsa bip340 key satoshi", "b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfef", "02dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "a0dc65ffca799873cbea0ac274015b9526505daaaed385155425f7337704883e", "cf7361a8d305cdeaa781318d1461d0757906612b049860a5f06bfb9f163441c170eeb0c2f6f48d3cf0d09aa65e8da27c636d36387df59c5b12c062943e1ad1fd", "3045022100cf7361a8d305cdeaa781318d1461d0757906612b049860a5f06bfb9f163441c1022070eeb0c2f6f48d3cf0d09aa65e8da27c636d36387df59c5b12c062943e1ad1fd", "cf7361a8d305cdeaa781318d1461d0757906612b049860a5f06bfb9f163441c18f114f3d090b72c30f2f6559a1725d825741a6ae315303e0ad11fbf8921b6f44")
    ecdsa("ecdsa k=n-1 abc", "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140", "0379be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "4a8f571b7915171905f88275618335cea401a8ace744d71789c9361901afd13e53a9847f0e51a8c2ec52c120db27476285baf27b2d97a0fb5b21174f6dc93ec5", "304402204a8f571b7915171905f88275618335cea401a8ace744d71789c9361901afd13e022053a9847f0e51a8c2ec52c120db27476285baf27b2d97a0fb5b21174f6dc93ec5", "4a8f571b7915171905f88275618335cea401a8ace744d71789c9361901afd13eac567b80f1ae573d13ad3edf24d8b89c34f3ea6b81b0ff4064b1473d626d027c")
    # Tweak by SHA-256("tweak"). Key n - 1 has odd y, so its x-only tweak negates it first.
    tweak("tweak k=1", "0000000000000000000000000000000000000000000000000000000000000001", "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c3", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c4", "02f57c5ad971a266771315b495bfeb0f19c032c427d90482f1597635987a7114d8", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c4", "02f57c5ad971a266771315b495bfeb0f19c032c427d90482f1597635987a7114d8")
    tweak("tweak bip340 key", "b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfef", "02dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "dff1d77f2a671c5f36183726db2341be58feae1da2deced843240f7b502ba659", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c3", "f16442fe7a0340278f2c5e63beb601e4afa1540020f69d3ac670391a860723b2", "023cdeb3ef0c93c5f67c0036d7847ee1564504b0d77a78f2444aab54fd349aae9a", "f16442fe7a0340278f2c5e63beb601e4afa1540020f69d3ac670391a860723b2", "023cdeb3ef0c93c5f67c0036d7847ee1564504b0d77a78f2444aab54fd349aae9a")
    tweak("tweak k=n-1", "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140", "0379be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c3", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c2", "0358c233641213433cd81bf42de4fb7bcf805551dd10b5418da37e6fbd54f72dac", "3982f19bef1615bccfbb05e321c10e1d4cba3df0e841c2e41eeb6016347653c4", "02f57c5ad971a266771315b495bfeb0f19c032c427d90482f1597635987a7114d8")
    # Invalid keys, tweaks, and lengths.
    a : String <- seckey.ok(String.repeat("00", 32n))
    expect("zero key invalid", "false", a)
    b : String <- seckey.ok("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141")
    expect("key n invalid", "false", b)
    c : String <- seckey.ok("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140")
    expect("key n - 1 valid", "true", c)
    d : String <- seckey.ok(String.repeat("01", 31n))
    expect("31-octet key invalid", "false", d)
    e : String <- o1(~S.pubkey.create.words, String.repeat("00", 32n))
    expect("pubkey of zero key", "fail 22", e)
    f : String <- o2(~S.ecdsa.sign.words, String.repeat("01", 32n), String.repeat("01", 31n))
    expect("sign 31-octet hash", "fail 22", f)
    g : String <- o2(~S.seckey.tweak_add.words, String.repeat("01", 32n), "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141")
    expect("tweak n", "fail 22", g)
    h : String <- o2(~S.seckey.tweak_add.words, "0000000000000000000000000000000000000000000000000000000000000001", "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140")
    expect("tweak to zero", "fail 22", h)
    i : String <- o2(~S.pubkey.tweak_add.words, "04" ++ String.repeat("00", 32n), String.repeat("01", 32n))
    expect("tweak bad pubkey", "fail 22", i)
    j : String <- v3(~S.ecdsa.verify.words, "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", "a0dc65ffca799873cbea0ac274015b9526505daaaed385155425f7337704883e", "0102")
    expect("short signature", "false", j)
    k : String <- o1(~S.ecdsa.from_der.words, "3006020101020101ff")
    expect("from der trailing octet", "fail 22", k)
    l : String <- o3(~S.schnorr.sign.words, String.repeat("01", 32n), "", String.repeat("00", 31n))
    expect("schnorr 31-octet aux", "fail 22", l)
    Wy.all()
    prop(64n)
    IO.print("all secp256k1 checks pass")
