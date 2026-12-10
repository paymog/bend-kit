import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./tx.bend as Btc

# A and B. A Data pair, so a proof can use it more than once.
def Both(A: Data, B: Data) -> Data:
  +Sigma<A, _ => B>

# Every value is an octet, below 256.
def Octets(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      Both(MNat.lt(x, 256n), Octets(t))

# A 32-bit field: it fits in 4 octets.
def W32(+x: Nat) -> Data:
  {Btc.fits(4n, x) == True{} : Bool}

# Octets whose count fits a 32-bit CompactSize.
def Sized(+xs: List<&2, Nat>) -> Data:
  Both(Octets(xs), W32(Btc.len(xs)))

def Items(ws: List<&2, List<&2, Nat>>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, t}:
      Both(Sized(w), Items(t))

def Stack(+ws: List<&2, List<&2, Nat>>) -> Data:
  Both(Items(ws), W32(Btc.count(List<&2, Nat>, ws)))

def In(i: Btc.TxIn) -> Data:
  match i:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +script, +seq, +w}:
      Both({Btc.len(txid) == 32n : Nat}, Both(Octets(txid), Both(W32(vout), Both(Sized(script), Both(W32(seq), Stack(w))))))

def Out(o: Btc.TxOut) -> Data:
  match o:
    case Btc.TxOut{Btc.Sats{+hi, +lo}, +script}:
      Both(W32(hi), Both(W32(lo), Sized(script)))

def Ins(xs: List<&2, Btc.TxIn>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      Both(In(x), Ins(t))

def Outs(ys: List<&2, Btc.TxOut>) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, t}:
      Both(Out(y), Outs(t))

# A transaction that Bitcoin can serialize: at least one input, and every field within its width.
def Valid(tx: Btc.Tx) -> Data:
  match tx:
    case Btc.Tx{+v, Nil{}, +ys, +lt}:
      Empty
    case Btc.Tx{+v, Con{+x, +xs}, +ys, +lt}:
      Both(W32(v), Both(W32(lt), Both(Ins(Con{x, xs}), Both(W32(Btc.count(Btc.TxIn, Con{x, xs})), Both(Outs(ys), W32(Btc.count(Btc.TxOut, ys)))))))

# Every valid transaction parses back from its serialization, legacy or SegWit.
law roundtrip:
  for +tx: Btc.Tx
  for ok: Valid(tx)
  {Btc.parse(Btc.serialize(tx)) == Some{tx} : Maybe<&2, Btc.Tx>}

# Parse accepts only the octets that serialize makes: whatever it parses serializes back to the same octets.
law canonical:
  for +bs: List<&2, Nat>
  for +tx: Btc.Tx
  for oct: Octets(bs)
  for h: {Btc.parse(bs) == Some{tx} : Maybe<&2, Btc.Tx>}
  {Btc.serialize(tx) == bs : List<&2, Nat>}
