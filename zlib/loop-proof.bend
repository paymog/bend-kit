# inflate's symbol loop over a block's token bits: the output grows by each token's bytes.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./tok-proof.bend as T
import ./out-proof.bend as O
import ./copy-proof.bend as C
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/canonical-model.bend as BM
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- tokens

def LEN(+ls: U32, +lv: U32) -> U32:
  (Z.nth(Z.len.base(), (ls - 257 : U32)) + lv : U32)

def DIST(+ds: U32, +dv: U32) -> U32:
  (Z.nth(Z.dist.base(), ds) + dv : U32)

def cl(+ta: Tree.Tree<U32>, +s: U32) -> Nat:
  U32.to_nat(H.code_l(Tree.read(U32, ta, s)))

# The bits of the tokens, then end-of-block, then r.
def tbs(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +r: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      B.app(T.code(taL, 256), r)
    case Con{Encode.Lit{+s}, t}:
      B.app(T.code(taL, s), tbs(t, taL, taD, r))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, t}:
      T.cbits(taL, taD, ls, le, lv, ds, de, dv, tbs(t, taL, taD, r))

# The stream position after the tokens and end-of-block.
def pos(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +p: Nat) -> Nat:
  match xs:
    case Nil{}:
      Nat.add(p, cl(taL, 256))
    case Con{Encode.Lit{+s}, t}:
      pos(t, taL, taD, Nat.add(p, cl(taL, s)))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, t}:
      pos(t, taL, taD, Nat.add(Nat.add(Nat.add(Nat.add(p, cl(taL, ls)), U32.to_nat(le)), cl(taD, ds)), U32.to_nat(de)))

# The decoder's output after the tokens.
def run(xs: List<&2, Encode.Token>, x: Z.Out) -> Z.Out:
  match xs:
    case Nil{}:
      x
    case Con{Encode.Lit{+s}, t}:
      run(t, Z.out.put(Z.out.room(x, 1), s))
    case Con{Encode.Copy{+ls, le, +lv, +ds, de, +dv}, t}:
      run(t, Z.cp.match(U32.is_le(LEN(ls, lv), DIST(ds, dv)), LEN(ls, lv), DIST(ds, dv), Z.out.room(x, LEN(ls, lv))))

# The bytes the tokens stand for, after o.
def expand(xs: List<&2, Encode.Token>, +o: String) -> String:
  match xs:
    case Nil{}:
      o
    case Con{Encode.Lit{+s}, t}:
      expand(t, O.snoc(o, Bytes.b8(s)))
    case Con{Encode.Copy{+ls, le, +lv, +ds, de, +dv}, t}:
      expand(t, O.cpy(U32.to_nat(LEN(ls, lv)), U32.to_nat(DIST(ds, dv)), o))

def tlen(t: Encode.Token) -> Nat:
  match t:
    case Encode.Lit{s}:
      1n
    case Encode.Copy{+ls, le, +lv, ds, de, dv}:
      U32.to_nat(LEN(ls, lv))

# What the decoder needs of a token after olen bytes of output.
def tok_ok(t: Encode.Token, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>) -> Bool:
  match t:
    case Encode.Lit{+s}:
      Bool.and(U32.is_lt(s, 256), U32.is_ne(H.code_l(Tree.read(U32, taL, s)), 0))
    case Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}:
      +a = Bool.and(Bool.not(U32.is_lt(ls, 256)), Bool.and(U32.is_le(ls, 285), U32.is_ne(H.code_l(Tree.read(U32, taL, ls)), 0)))
      +b = Bool.and(U32.is_eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le), Bool.and(U32.is_le(le, 32), U32.is_eq(U32.and(lv, Bits.mask(le)), lv)))
      +c = Bool.and(U32.is_lt(ds, 30), U32.is_ne(H.code_l(Tree.read(U32, taD, ds)), 0))
      +e = Bool.and(U32.is_eq(Z.nth(Z.dist.extra(), ds), de), Bool.and(U32.is_le(de, 32), U32.is_eq(U32.and(dv, Bits.mask(de)), dv)))
      +g = Bool.and(Nat.is_le(1n, U32.to_nat(DIST(ds, dv))), Nat.is_le(U32.to_nat(DIST(ds, dv)), olen))
      Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(e, g))))

def toks_ok(xs: List<&2, Encode.Token>, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>) -> Bool:
  match xs:
    case Nil{}:
      U32.is_ne(H.code_l(Tree.read(U32, taL, 256)), 0)
    case Con{+t, r}:
      Bool.and(tok_ok(t, olen, taL, taD), toks_ok(r, Nat.add(tlen(t), olen), taL, taD))
