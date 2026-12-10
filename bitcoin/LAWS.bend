import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./tx.bend as Btc
import ./sighash.bend as Sig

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

# Signature messages. A Hashed piece stands for its hash, so equal messages mean equal hashed octets.

# With ANYONECANPAY, a BIP143 message ignores every other input.
law acp_143:
  for +v: Nat
  for +pre: List<&2, Btc.TxIn>
  for +pre2: List<&2, Btc.TxIn>
  for +x: Btc.TxIn
  for +post: List<&2, Btc.TxIn>
  for +post2: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for e1: {Btc.count(Btc.TxIn, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxIn, pre2) == i : Nat}
  for h: {Sig.acp(t) == True{} : Bool}
  {Sig.bip143(Btc.Tx{v, List.append(&2, Btc.TxIn, pre, Con{x, post}), outs, lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs, lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With ANYONECANPAY, a BIP341 message ignores every other input and every other spent output.
law acp_341:
  for +v: Nat
  for +pre: List<&2, Btc.TxIn>
  for +pre2: List<&2, Btc.TxIn>
  for +x: Btc.TxIn
  for +post: List<&2, Btc.TxIn>
  for +post2: List<&2, Btc.TxIn>
  for +ppre: List<&2, Btc.TxOut>
  for +ppre2: List<&2, Btc.TxOut>
  for +p: Btc.TxOut
  for +ppost: List<&2, Btc.TxOut>
  for +ppost2: List<&2, Btc.TxOut>
  for +outs: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for e1: {Btc.count(Btc.TxIn, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxIn, pre2) == i : Nat}
  for e3: {Btc.count(Btc.TxOut, ppre) == i : Nat}
  for e4: {Btc.count(Btc.TxOut, ppre2) == i : Nat}
  for h: {Sig.acp(t) == True{} : Bool}
  {Sig.bip341(Btc.Tx{v, List.append(&2, Btc.TxIn, pre, Con{x, post}), outs, lt}, i, List.append(&2, Btc.TxOut, ppre, Con{p, ppost}), t, ax) == Sig.bip341(Btc.Tx{v, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs, lt}, i, List.append(&2, Btc.TxOut, ppre2, Con{p, ppost2}), t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# With NONE, a BIP143 message ignores the outputs.
law none_143:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +outs2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for h: {Sig.base143(t) == 2n : Nat}
  {Sig.bip143(Btc.Tx{v, ins, outs, lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, ins, outs2, lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With NONE, a BIP341 message ignores the outputs.
law none_341:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +outs2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for h: {Nat.mod(t, 4n) == 2n : Nat}
  {Sig.bip341(Btc.Tx{v, ins, outs, lt}, i, prevs, t, ax) == Sig.bip341(Btc.Tx{v, ins, outs2, lt}, i, prevs, t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# With SINGLE, a BIP143 message ignores every output but the one at the input's index.
law single_143:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +pre: List<&2, Btc.TxOut>
  for +pre2: List<&2, Btc.TxOut>
  for +o: Btc.TxOut
  for +post: List<&2, Btc.TxOut>
  for +post2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for e1: {Btc.count(Btc.TxOut, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxOut, pre2) == i : Nat}
  for h: {Sig.base143(t) == 3n : Nat}
  {Sig.bip143(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre2, Con{o, post2}), lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With SINGLE, a BIP341 message ignores every output but the one at the input's index.
law single_341:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +pre: List<&2, Btc.TxOut>
  for +pre2: List<&2, Btc.TxOut>
  for +o: Btc.TxOut
  for +post: List<&2, Btc.TxOut>
  for +post2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for e1: {Btc.count(Btc.TxOut, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxOut, pre2) == i : Nat}
  for h: {Nat.mod(t, 4n) == 3n : Nat}
  {Sig.bip341(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), lt}, i, prevs, t, ax) == Sig.bip341(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre2, Con{o, post2}), lt}, i, prevs, t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# An amount whose halves fit 32 bits.
def Amt(a: Btc.Sats) -> Data:
  match a:
    case Btc.Sats{+hi, +lo}:
      Both(W32(hi), W32(lo))

# Two BIP143 messages for the same input that are equal sign the same script code and the same amount.
law commits_143:
  for +tx: Btc.Tx
  for +i: Nat
  for +sc: List<&2, Nat>
  for +sc2: List<&2, Nat>
  for +a: Btc.Sats
  for +a2: Btc.Sats
  for +t: Nat
  for +m: List<&2, Sig.Piece>
  for ok: Both(W32(Btc.len(sc)), Both(W32(Btc.len(sc2)), Both(Amt(a), Amt(a2))))
  for h1: {Sig.bip143(tx, i, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  for h2: {Sig.bip143(tx, i, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats})

# Two BIP341 messages for the same input that are equal sign the same spent output: its amount and its script.
law commits_341:
  for +tx: Btc.Tx
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +prevs2: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for +m: List<&2, Sig.Piece>
  for ok: Both(Outs(prevs), Outs(prevs2))
  for h1: {Sig.bip341(tx, i, prevs, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  for h2: {Sig.bip341(tx, i, prevs2, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  {Sig.at(Btc.TxOut, prevs, i) == Sig.at(Btc.TxOut, prevs2, i) : Maybe<&2, Btc.TxOut>}
