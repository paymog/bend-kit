import Base
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Read the same words that the checksum loop sees, without mutating the tree.
def sum(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) -> U32:
  match f:
    case 0n:
      a
    case 1n+p:
      sum(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

def sum.go(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) ->
  {Tar.bsum.go(f, Array.get(U32, Tree.reify(U32, t), k), k, a) == (Tree.reify(U32, t), sum(f, t, k, a)) : Array<U32> & U32}:
  match f:
    case 0n:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(0n, _, k, a) == (Tree.reify(U32, t), a) : Array<U32> & U32}
      {==}
    case 1n+p:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(1n+p, _, k, a) == (Tree.reify(U32, t), sum(1n+p, t, k, a)) : Array<U32> & U32}
      sum.go(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

def text(s: String, +t: Tree.Tree<U32>, +j: U32) -> Tree.Tree<U32>:
  match s:
    case SNil{}:
      t
    case SCon{Chr{c}, rest}:
      text(rest, Packed.poke(t, j, c), U32.add(j, 1))

def write.text(+s: String, +t: Tree.Tree<U32>, +j: U32) ->
  {Tar.put.str(s, Tree.reify(U32, t), j) == Tree.reify(U32, text(s, t, j)) : Array<U32>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, rest}:
      %Hub.poke(t, j, c) : {Tar.put.str(rest, _, U32.add(j, 1)) == Tree.reify(U32, text(SCon{Chr{c}, rest}, t, j)) : Array<U32>}
      write.text(rest, Packed.poke(t, j, c), U32.add(j, 1))

def oct(f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) -> Tree.Tree<U32>:
  match f:
    case 0n:
      t
    case 1n+p:
      oct(p, Packed.poke(t, j, U32.add(48, U32.and(v, 7))), U32.sub(j, 1), U32.shrn(v, 3n))

def write.oct(+f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) ->
  {Tar.oct.put(f, Tree.reify(U32, t), j, v) == Tree.reify(U32, oct(f, t, j, v)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      +digit = U32.add(48, U32.and(v, 7))
      +next = U32.shrn(v, 3n)
      %Hub.poke(t, j, digit) : {Tar.oct.put(p, _, U32.sub(j, 1), next) == Tree.reify(U32, oct(1n+p, t, j, v)) : Array<U32>}
      write.oct(p, Packed.poke(t, j, digit), U32.sub(j, 1), next)

type Oct is Data:
  Oct{phase: U32, value: U32, ok: Bool}

def oct.step(s: Oct, +c: U32) -> Oct:
  Oct{+ph, +a, ok} = s
  +live = U32.is_ne(ph, 2)
  +dig = live && Bytes.in(48, c, 55)
  +bad = live && Bool.not(Bytes.in(48, c, 55) || (U32.is_eq(c, 32) || U32.is_eq(c, 0)))
  +over = dig && U32.is_lt(536870911, a)
  Oct{Bool.pick(U32, live, Bool.pick(U32, dig, 1, Bool.pick(U32, U32.is_eq(ph, 0) && U32.is_eq(c, 32), 0, 2)), 2),
    Bool.pick(U32, dig, ((a << 3n) .|. (c - 48) : U32), a), ok && Bool.not(bad || over)}

def oct.read(f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Oct:
  match f:
    case 0n:
      s
    case 1n+p:
      oct.read(p, t, U32.add(j, 1), oct.step(s, Packed.peek(t, j)))

def oct.last(+t: Tree.Tree<U32>, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{p, a, ok} = s
  (Tree.reify(U32, t), a, ok)

def oct.actual(+f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{ph, a, ok} = s
  Tar.oct.go(f, Bytes.peek(Tree.reify(U32, t), j), j, ph, a, ok)

def oct.bridge(f: Nat, +t: Tree.Tree<U32>, +j: U32, +s: Oct) ->
  {oct.actual(f, t, j, s) == oct.last(t, oct.read(f, t, j, s)) : Array<U32> & U32 & Bool}:
  match f s:
    case 0n Oct{+ph, +a, +ok}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(0n, _, j, ph, a, ok) == (Tree.reify(U32, t), a, ok) : Array<U32> & U32 & Bool}
      {==}
    case 1n+p Oct{+ph, +a, +ok}:
      +s1 = {Oct{ph, a, ok} : Oct}
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(1n+p, _, j, ph, a, ok) == oct.last(t, oct.read(1n+p, t, j, s1)) : Array<U32> & U32 & Bool}
      oct.bridge(p, t, U32.add(j, 1), oct.step(s1, Packed.peek(t, j)))

def oct.split(+v: U32) -> {U32.or(U32.shln(U32.shrn(v, 3n), 3n), U32.and(v, 7)) == v : U32}:
  match v:
    case U32{+w}:
      +hi = Field.wshr(3n, 32n, w)
      %Field.high_field(3, U32{w}, {==}) : {U32.or(U32.shln(U32.shrn(U32{w}, 3n), 3n), _) == U32{w} : U32}
      %Equal.sym(U32, U32.shrn(U32{w}, 3n), U32{hi}, Field.shrn_word(3n, U32{w})) :
        {U32.or(U32.shln(_, 3n), U32.shrn(U32.shln(U32{w}, 29n), 29n)) == U32{w} : U32}
      %Equal.sym(U32, U32.shln(U32{hi}, 3n), U32{Field.wshl(3n, 32n, hi)}, Field.shln_word(3n, U32{hi})) :
        {U32.or(_, U32.shrn(U32.shln(U32{w}, 29n), 29n)) == U32{w} : U32}
      +lo = Field.wshl(29n, 32n, w)
      %Equal.sym(U32, U32.shln(U32{w}, 29n), U32{lo}, Field.shln_word(29n, U32{w})) :
        {U32.or(U32{Field.wshl(3n, 32n, hi)}, U32.shrn(_, 29n)) == U32{w} : U32}
      %Equal.sym(U32, U32.shrn(U32{lo}, 29n), U32{Field.wshr(29n, 32n, lo)}, Field.shrn_word(29n, U32{lo})) :
        {U32.or(U32{Field.wshl(3n, 32n, hi)}, _) == U32{w} : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, Field.wshl(3n, 32n, hi), Field.wshr(29n, 32n, lo)), w,
        Field.recombine_right(32n, 3n, 29n, w, {==}))

def Digit(+d: U32) -> Type:
  {Bytes.in(48, U32.add(48, d), 55) == True{} : Bool} &
  {U32.sub(U32.add(48, d), 48) == d : U32}

def digit.of(+d: U32, +k: U32, e: {U32.to_nat(d) == U32.to_nat(k) : Nat}, h: Digit(k)) -> Digit(d):
  %Equal.sym(U32, d, k, Lemmas.u32_to_nat_inj(d, k, e)) : Digit(_)
  h

def digit.at(k: Nat, +d: U32, e: {U32.to_nat(d) == k : Nat}, bound: MNat.lt(k, 8n)) -> Digit(d):
  match k:
    case 0n:
      digit.of(d, 0, e, ({==}, {==}))
    case 1n:
      digit.of(d, 1, e, ({==}, {==}))
    case 2n:
      digit.of(d, 2, e, ({==}, {==}))
    case 3n:
      digit.of(d, 3, e, ({==}, {==}))
    case 4n:
      digit.of(d, 4, e, ({==}, {==}))
    case 5n:
      digit.of(d, 5, e, ({==}, {==}))
    case 6n:
      digit.of(d, 6, e, ({==}, {==}))
    case 7n:
      digit.of(d, 7, e, ({==}, {==}))
    case 8n+p:
      Empty.absurd(Digit(d), MNat.lt_zero(p)(bound))

def low.digit(+v: U32) -> Digit(U32.and(v, 7)):
  +d = U32.and(v, 7)
  +k = U32.to_nat(d)
  digit.at(k, d, {==}, (%Equal.sym(Nat, k, Nat.mod(U32.to_nat(v), 8n), Field.mask_mod(v, 3, {==})) : MNat.lt(_, 8n); MNat.mod_lt(U32.to_nat(v), 7n)))
