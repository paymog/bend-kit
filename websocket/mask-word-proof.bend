import Base
import ./pure.bend as WS
import ../bytes/append-proof.bend as Packed
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Shifting or selecting a lane of a word XOR shifts or selects the same lane of both words.
def and_xor.bool(m: Bool, a: Bool, b: Bool) ->
    {Bool.and(Bool.xor(a, b), m) == Bool.xor(Bool.and(a, m), Bool.and(b, m)) : Bool}:
  match m a b:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def and_xor.word(n: Nat, a: Word(n), b: Word(n), m: Word(n)) ->
    {Word.and(n, Word.xor(n, a, b), m) == Word.xor(n, Word.and(n, a, m), Word.and(n, b, m)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b m:
        case WCon{+a0, +at} WCon{+b0, +bt} WCon{+m0, +mt}:
          %and_xor.bool(m0, a0, b0) : {WCon{Bool.and(Bool.xor(a0, b0), m0), Word.and(p, Word.xor(p, at, bt), mt)} == WCon{_, Word.xor(p, Word.and(p, at, mt), Word.and(p, bt, mt))} : Word(1n+p)}
          %and_xor.word(p, at, bt, mt) : {WCon{Bool.and(Bool.xor(a0, b0), m0), Word.and(p, Word.xor(p, at, bt), mt)} == WCon{Bool.and(Bool.xor(a0, b0), m0), _} : Word(1n+p)}
          {==}

def and_xor(a: U32, b: U32, m: U32) -> {U32.and(U32.xor(a, b), m) == U32.xor(U32.and(a, m), U32.and(b, m)) : U32}:
  match a b m:
    case U32{+aw} U32{+bw} U32{+mw}:
      %and_xor.word(32n, aw, bw, mw) : {U32{Word.and(32n, Word.xor(32n, aw, bw), mw)} == U32{_} : U32}
      {==}

def pad_xor(n: Nat, a: Word(n), b: Word(n)) ->
    {Word.shr.pad(n, Word.xor(n, a, b)) == Word.xor(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) : Word(1n+n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %pad_xor(p, at, bt) : {WCon{Bool.xor(x, y), Word.shr.pad(p, Word.xor(p, at, bt))} == WCon{Bool.xor(x, y), _} : Word(2n+p)}
          {==}

def shr_xor(a: U32, b: U32) -> {U32.shr(U32.xor(a, b)) == U32.xor(U32.shr(a), U32.shr(b)) : U32}:
  match a b:
    case U32{WCon{x, +at}} U32{WCon{y, +bt}}:
      %pad_xor(31n, at, bt) : {U32{Word.shr.pad(31n, Word.xor(31n, at, bt))} == U32{_} : U32}
      {==}

def shrn_xor(n: Nat, +a: U32, +b: U32) -> {U32.shrn(U32.xor(a, b), n) == U32.xor(U32.shrn(a, n), U32.shrn(b, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +x = U32.shrn(a, p)
      +y = U32.shrn(b, p)
      %Equal.sym(U32, U32.shrn(U32.xor(a, b), p), U32.xor(x, y), shrn_xor(p, a, b)) : {U32.shr(_) == U32.xor(U32.shr(x), U32.shr(y)) : U32}
      shr_xor(x, y)

def lane(+n: Nat, +w: U32) -> U32:
  U32.and(U32.shrn(w, n), 255)

def lane_xor(+n: Nat, +a: U32, +b: U32) -> {lane(n, U32.xor(a, b)) == U32.xor(lane(n, a), lane(n, b)) : U32}:
  +x = U32.shrn(a, n)
  +y = U32.shrn(b, n)
  %Equal.sym(U32, U32.shrn(U32.xor(a, b), n), U32.xor(x, y), shrn_xor(n, a, b)) : {U32.and(_, 255) == U32.xor(lane(n, a), lane(n, b)) : U32}
  and_xor(x, y, 255)

def store(+t: Tree.Tree<U32>, +i: U32, +key: U32) -> Tree.Tree<U32>:
  Packed.set(t, i, U32.xor(Tree.read(U32, t, i), key))

def mask_tree(n: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32) -> Tree.Tree<U32>:
  match n:
    case 0n:
      t
    case 1n+p:
      mask_tree(p, store(t, i, key), U32.add(i, 1), key)

def mask_go(n: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32) ->
    {WS.mask.go(n, (Tree.reify(U32, t), Tree.read(U32, t, i)), i, key) ==
     Tree.reify(U32, mask_tree(n, t, i, key)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +j = U32.add(i, 1)
      +v = U32.xor(Tree.read(U32, t, i), key)
      +t1 = store(t, i, key)
      %Packed.set_bridge(t, i, v) : {WS.mask.go(p, Array.get(U32, _, j), j, key) == Tree.reify(U32, mask_tree(p, t1, j, key)) : Array<U32>}
      %Tree.tree_get(U32, t1, j) : {WS.mask.go(p, _, j, key) == Tree.reify(U32, mask_tree(p, t1, j, key)) : Array<U32>}
      mask_go(p, t1, j, key)

def div256(+w: U32) -> {U32.div(w, 256) == U32.shrn(w, 8n) : U32}:
  Lemmas.u32_to_nat_inj(U32.div(w, 256), U32.shrn(w, 8n),
    Equal.trans(Nat, U32.to_nat(U32.div(w, 256)), Nat.div(U32.to_nat(w), 256n), U32.to_nat(U32.shrn(w, 8n)),
      Lemmas.u32_div_nat(w, 256, {==}), Equal.sym(Nat, U32.to_nat(U32.shrn(w, 8n)), Nat.div(U32.to_nat(w), 256n), Field.shrn_nat(w, 8n))))

def mod256(+w: U32) -> {U32.mod(w, 256) == U32.and(w, 255) : U32}:
  Lemmas.u32_to_nat_inj(U32.mod(w, 256), U32.and(w, 255),
    Equal.trans(Nat, U32.to_nat(U32.mod(w, 256)), Nat.mod(U32.to_nat(w), 256n), U32.to_nat(U32.and(w, 255)),
      Lemmas.u32_mod_nat(w, 256, {==}), Equal.sym(Nat, U32.to_nat(U32.and(w, 255)), Nat.mod(U32.to_nat(w), 256n), Field.mask_mod(w, 8, {==}))))

def lane_low(+w: U32, +s: Nat) ->
    {lane(s, w) == U32.shrn(U32{Field.low(32n, Nat.add(s, 8n), Field.word(w))}, s) : U32}:
  +z = Field.word(w)
  +sr = U32.shrn(w, s)
  +lo = Field.low(32n, Nat.add(s, 8n), z)
  %Equal.sym(U32, U32.and(sr, 255), U32{Field.low(32n, 8n, Field.word(sr))}, Field.and_mask_word(sr, 8)) :
    {_ == U32.shrn(U32{lo}, s) : U32}
  %Equal.sym(U32, sr, U32{Field.wshr(s, 32n, z)}, Field.shrn_word(s, w)) :
    {U32{Field.low(32n, 8n, Field.word(_))} == U32.shrn(U32{lo}, s) : U32}
  %Equal.sym(U32, U32.shrn(U32{lo}, s), U32{Field.wshr(s, 32n, lo)}, Field.shrn_word(s, U32{lo})) :
    {U32{Field.low(32n, 8n, Field.wshr(s, 32n, z))} == _ : U32}
  %Field.low_wshr(s, 32n, 8n, z) :
    {U32{Field.low(32n, 8n, Field.wshr(s, 32n, z))} == U32{_} : U32}
  {==}

def lane_trim(+w: U32, +s: Nat, +k: U32, room: MNat.le(Nat.add(s, 8n), U32.to_nat(k))) ->
    {lane(s, U32.and(w, Bits.mask(k))) == lane(s, w) : U32}:
  +tw = U32.and(w, Bits.mask(k))
  +x = Field.word(w)
  +xl = Field.low(32n, U32.to_nat(k), x)
  +at = Nat.add(s, 8n)
  %Equal.sym(U32, lane(s, tw), U32.shrn(U32{Field.low(32n, at, Field.word(tw))}, s), lane_low(tw, s)) :
    {_ == lane(s, w) : U32}
  %Equal.sym(U32, tw, U32{xl}, Field.and_mask_word(w, k)) :
    {U32.shrn(U32{Field.low(32n, at, Field.word(_))}, s) == lane(s, w) : U32}
  %Equal.sym(Word(32n), Field.low(32n, at, xl), Field.low(32n, at, x), Field.low_nest(32n, at, U32.to_nat(k), x, room)) :
    {U32.shrn(U32{_}, s) == lane(s, w) : U32}
  Equal.sym(U32, lane(s, w), U32.shrn(U32{Field.low(32n, at, x)}, s), lane_low(w, s))

def mask_other(n: Nat, +t: Tree.Tree<U32>, +i: U32, +j: U32, +key: U32, separate: Packed.Outside(n, t, i, j)) ->
    {Tree.read(U32, mask_tree(n, t, i, key), j) == Tree.read(U32, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      (hi, hr) = separate
      +v = U32.xor(Tree.read(U32, t, i), key)
      +t1 = store(t, i, key)
      +next = U32.add(i, 1)
      %Packed.read_set_other(t, i, j, v, hi) :
        {Tree.read(U32, mask_tree(p, t1, next, key), j) == _ : U32}
      mask_other(p, t1, next, j, key, Packed.outside_set(p, t, next, j, i, v, hr))

def mask_hit(+tail: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32, later: Packed.Outside(tail, t, U32.add(i, 1), i)) ->
    {Tree.read(U32, mask_tree(1n+tail, t, i, key), i) == U32.xor(Tree.read(U32, t, i), key) : U32}:
  +v = U32.xor(Tree.read(U32, t, i), key)
  +next = U32.add(i, 1)
  +t1 = store(t, i, key)
  %Packed.read_set(t, i, v) : {Tree.read(U32, mask_tree(tail, t1, next, key), i) == _ : U32}
  mask_other(tail, t1, next, i, key, Packed.outside_set(tail, t, next, i, i, v, later))

def trim_tree.if(whole: Bool, +t: Tree.Tree<U32>, +at: U32, +bits: U32) -> Tree.Tree<U32>:
  match whole:
    case True{}:
      t
    case False{}:
      Packed.set(t, at, U32.and(Tree.read(U32, t, at), Bits.mask(bits)))

def trim_tree(+len: U32, +t: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +r = U32.and(len, 3)
  trim_tree.if(U32.is_eq(r, 0), t, U32.shrn(len, 2n), U32.mul(r, 8))

def trim_bridge.if(whole: Bool, +t: Tree.Tree<U32>, +at: U32, +bits: U32) ->
    {WS.mask.trim.if(whole, at, Bits.mask(bits), Tree.reify(U32, t)) == Tree.reify(U32, trim_tree.if(whole, t, at, bits)) : Array<U32>}:
  match whole:
    case True{}:
      {==}
    case False{}:
      %Tree.tree_get(U32, t, at) :
        {WS.mask.trim.word(at, Bits.mask(bits), _) == Tree.reify(U32, trim_tree.if(False{}, t, at, bits)) : Array<U32>}
      Equal.sym(Array<U32>, Tree.reify(U32, trim_tree.if(False{}, t, at, bits)), Array.set(U32, Tree.reify(U32, t), at, U32.and(Tree.read(U32, t, at), Bits.mask(bits))),
        Packed.set_bridge(t, at, U32.and(Tree.read(U32, t, at), Bits.mask(bits))))

def trim_bridge(+len: U32, +t: Tree.Tree<U32>) -> {WS.mask.trim(len, Tree.reify(U32, t)) == Tree.reify(U32, trim_tree(len, t)) : Array<U32>}:
  +r = U32.and(len, 3)
  trim_bridge.if(U32.is_eq(r, 0), t, U32.shrn(len, 2n), U32.mul(r, 8))

def trim_shape.if(whole: Bool, +d: Nat, +t: Tree.Tree<U32>, +at: U32, +bits: U32, sh: Bound.shape(d, Packed.as_bits(t))) ->
    Bound.shape(d, Packed.as_bits(trim_tree.if(whole, t, at, bits))):
  match whole:
    case True{}:
      sh
    case False{}:
      Packed.set_shape(d, t, at, U32.and(Tree.read(U32, t, at), Bits.mask(bits)), sh)

def trim_shape(+d: Nat, +len: U32, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t))) ->
    Bound.shape(d, Packed.as_bits(trim_tree(len, t))):
  +r = U32.and(len, 3)
  trim_shape.if(U32.is_eq(r, 0), d, t, U32.shrn(len, 2n), U32.mul(r, 8), sh)

def masked_tree(+len: U32, +t: Tree.Tree<U32>, +key: U32) -> Tree.Tree<U32>:
  trim_tree(len, mask_tree(U32.to_nat(Bytes.words(len)), t, 0, key))

def mask_bridge(+len: U32, +t: Tree.Tree<U32>, +key: U32) ->
    {WS.mask(key, Bytes.Bytes{len, Tree.reify(U32, t)}) == Bytes.Bytes{len, Tree.reify(U32, masked_tree(len, t, key))} : Bytes.Bytes}:
  +n = U32.to_nat(Bytes.words(len))
  +raw = mask_tree(n, t, 0, key)
  %Tree.tree_get(U32, t, 0) : {Bytes.Bytes{len, WS.mask.trim(len, WS.mask.go(n, _, 0, key))} == Bytes.Bytes{len, Tree.reify(U32, masked_tree(len, t, key))} : Bytes.Bytes}
  %Equal.sym(Array<U32>, WS.mask.go(n, (Tree.reify(U32, t), Tree.read(U32, t, 0)), 0, key), Tree.reify(U32, raw), mask_go(n, t, 0, key)) :
    {Bytes.Bytes{len, WS.mask.trim(len, _)} == Bytes.Bytes{len, Tree.reify(U32, masked_tree(len, t, key))} : Bytes.Bytes}
  %trim_bridge(len, raw) : {Bytes.Bytes{len, WS.mask.trim(len, Tree.reify(U32, raw))} == Bytes.Bytes{len, _} : Bytes.Bytes}
  {==}
