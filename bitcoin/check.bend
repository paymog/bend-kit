import Base
import ./bitcoin.bend as Btc
import ./tx.bend as T
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ./sighash.bend as Sig

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

def hex.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def octs(+h: String) -> List<&2, Nat>:
  T.of_bytes(hex.of(Bytes.from_hex(h)))

def again(m: Maybe<&2, T.Tx>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+tx}:
      Bytes.to_hex(T.serialize.bytes(tx))

def shown(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{(+n, a)}:
      Bytes.to_hex(Bytes.Bytes{n, a})

def same(+name: String, +want: String, +got: String) -> IO(Unit):
  ok(String.eq(got, want), name, got)

def hashes(m: Maybe<&2, T.Tx>, +name: String, +txid: String, +wtxid: String) -> IO(Unit):
  match m:
    case None{}:
      IO.die(Unit, 1, name ++ " did not parse")
    case Some{+tx}:
      do IO<Unit>:
        a : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.txid(tx)
        same(name ++ " txid", txid, shown(a))
        b : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.wtxid(tx)
        same(name ++ " wtxid", wtxid, shown(b))

# Each serialization parses and serializes back to itself; txid and wtxid match python-bitcoinlib.
def vector(+name: String, +h: String, +txid: String, +wtxid: String) -> IO(Unit):
  do IO<Unit>:
    ok(String.eq(again(T.parse(octs(h))), h), name ++ " round trip", again(T.parse(octs(h))))
    hashes(T.parse(octs(h)), name, txid, wtxid)

def rejects(+name: String, +h: String) -> IO(Unit):
  ok(String.eq(again(T.parse(octs(h))), "none"), "rejects " ++ name, again(T.parse(octs(h))))

def pieces.hex(ps: List<&2, Sig.Piece>) -> String:
  match ps:
    case Nil{}:
      ""
    case Con{Sig.Raw{+xs}, t}:
      Bytes.to_hex(T.to_bytes(xs)) ++ "|" ++ pieces.hex(t)
    case Con{Sig.Hashed{+xs}, t}:
      "#" ++ pieces.hex(t)
    case Con{Sig.Hashed2{+xs}, t}:
      "##" ++ pieces.hex(t)

def sig.shown(m: Maybe<&2, List<&2, Sig.Piece>>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+ps}:
      pieces.hex(ps)

def tx.of(m: Maybe<&2, T.Tx>) -> T.Tx:
  match m:
    case None{}:
      T.Tx{0n, Nil{}, Nil{}, 0n}
    case Some{+tx}:
      tx

def sig143(+name: String, +h: String, +i: Nat, +sc: String, +a: T.Sats, +t: Nat, +want: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip143(tx.of(T.parse(octs(h))), i, octs(sc), a, t)
    same(name, want, shown(r))

def sig341(+name: String, +tx: T.Tx, +prevs: List<&2, T.TxOut>, +i: Nat, +t: Nat, +want: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip341(tx, i, prevs, t, None{})
    same(name, want, shown(r))

def refuses(+name: String, +m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Unit):
  ok(String.eq(sig.shown(m), "none"), "refuses " ++ name, sig.shown(m))

def prevs() -> List<&2, T.TxOut>:
  [T.TxOut{T.Sats{0n, 420000000n}, octs("512053a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343")}, T.TxOut{T.Sats{0n, 462000000n}, octs("5120147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3")}, T.TxOut{T.Sats{0n, 294000000n}, octs("76a914751e76e8199196d454941c45d1b3a323f1433bd688ac")}, T.TxOut{T.Sats{0n, 504000000n}, octs("5120e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e")}, T.TxOut{T.Sats{0n, 630000000n}, octs("512091b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605")}, T.TxOut{T.Sats{0n, 378000000n}, octs("00147dd65592d0ab2fe0d0257d571abf032cd9db93dc")}, T.TxOut{T.Sats{0n, 672000000n}, octs("512075169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831")}, T.TxOut{T.Sats{0n, 546000000n}, octs("5120712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5")}, T.TxOut{T.Sats{0n, 588000000n}, octs("512077e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220")}]

def taptx() -> T.Tx:
  tx.of(T.parse(octs("02000000097de20cbff686da83a54981d2b9bab3586f4ca7e48f57f5b55963115f3b334e9c010000000000000000d7b7cab57b1393ace2d064f4d4a2cb8af6def61273e127517d44759b6dafdd990000000000fffffffff8e1f583384333689228c5d28eac13366be082dc57441760d957275419a418420000000000fffffffff0689180aa63b30cb162a73c6d2a38b7eeda2a83ece74310fda0843ad604853b0100000000feffffffaa5202bdf6d8ccd2ee0f0202afbbb7461d9264a25e5bfd3c5a52ee1239e0ba6c0000000000feffffff956149bdc66faa968eb2be2d2faa29718acbfe3941215893a2a3446d32acd050000000000000000000e664b9773b88c09c32cb70a2a3e4da0ced63b7ba3b22f848531bbb1d5d5f4c94010000000000000000e9aa6b8e6c9de67619e6a3924ae25696bb7b694bb677a632a74ef7eadfd4eabf0000000000ffffffffa778eb6a263dc090464cd125c466b5a99667720b1c110468831d058aa1b82af10100000000ffffffff0200ca9a3b000000001976a91406afd46bcdfd22ef94ac122aa11f241244a37ecc88ac807840cb0000000020ac9a87f5594be208f8532db38cff670c450ed2fea8fcdefcc9a663f78bab962b0065cd1d")))

def main() -> IO(Unit):
  do IO<Unit>:
    vector("block 170 coinbase spend", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000", "169e1e83e930853391bc6f35f605c6754cfead57cf8387639d3b4096c54f18f4", "169e1e83e930853391bc6f35f605c6754cfead57cf8387639d3b4096c54f18f4")
    vector("bip143 native p2wpkh", "01000000000102fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f00000000494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a55d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4cc618ef3ed01eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac000247304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a0220573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee0121025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeeb635711000000", "09462d604a3102fae083ada369c795855a28db4bdd3d05358a361cf32a1a15e8", "b1f7e567184d573f9b5dce526b9feec80c077756d2226fd2a6fbe7e5c9e7ad2e")
    rejects("trailing octet", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac0000000000")
    rejects("truncated", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac000000")
    rejects("empty", "")
    rejects("zero inputs", "01000000000000000000")
    rejects("non-minimal input count", "01000000fd0100c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000")
    rejects("segwit marker with empty witnesses", "01000000000101c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac0000000000")
    rejects("nine-octet size", "01000000ff0100000000000000c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000")
    sig143("bip143 native p2wpkh sighash", "0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000", 1n, "76a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac", T.Sats{0n, 600000000n}, 1n, "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670")
    sig341("bip341 key path input 0 type 3", taptx(), prevs(), 0n, 3n, "2514a6272f85cfa0f45eb907fcb0d121b808ed37c6ea160a5a9046ed5526d555")
    sig341("bip341 key path input 1 type 131", taptx(), prevs(), 1n, 131n, "325a644af47e8a5a2591cda0ab0723978537318f10e6a63d4eed783b96a71a4d")
    sig341("bip341 key path input 3 type 1", taptx(), prevs(), 3n, 1n, "bf013ea93474aa67815b1b6cc441d23b64fa310911d991e713cd34c7f5d46669")
    sig341("bip341 key path input 4 type 0", taptx(), prevs(), 4n, 0n, "4f900a0bae3f1446fd48490c2958b5a023228f01661cda3496a11da502a7f7ef")
    sig341("bip341 key path input 6 type 2", taptx(), prevs(), 6n, 2n, "15f25c298eb5cdc7eb1d638dd2d45c97c4c59dcaec6679cfc16ad84f30876b85")
    sig341("bip341 key path input 7 type 130", taptx(), prevs(), 7n, 130n, "cd292de50313804dabe4685e83f923d2969577191a3e1d2882220dca88cbeb10")
    sig341("bip341 key path input 8 type 129", taptx(), prevs(), 8n, 129n, "cccb739eca6c13a8a89e6e5cd317ffe55669bbda23f2fd37b0f18755e008edd2")
    refuses("bip143 single without output", Sig.bip143(tx.of(T.parse(octs("0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000"))), 2n, octs("76a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac"), T.Sats{0n, 1n}, 3n))
    refuses("bip341 type 4", Sig.bip341(taptx(), 0n, prevs(), 4n, None{}))
    refuses("bip341 short prevouts", Sig.bip341(taptx(), 0n, Nil{}, 0n, None{}))
    refuses("bip341 annex without 0x50", Sig.bip341(taptx(), 0n, prevs(), 0n, Some{[0n]}))
    IO.print("all bitcoin checks pass")
