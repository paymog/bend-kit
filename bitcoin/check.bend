import Base
import ./bitcoin.bend as Btc
import ./tx.bend as T
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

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
    IO.print("all bitcoin checks pass")
