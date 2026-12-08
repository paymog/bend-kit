# inflate's symbol loop on the bit stream: each token's bits decode to the token.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the stream ahead of the reader

# At bit p the stream starts with xs, and xs ends inside the input.
def View(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +xs: List<&2, Bool>) -> Data:
  +Sigma<+Sigma<List<&2, Bool>, rest => {B.dp(p, TB.tb(tb)) == B.app(xs, rest) : List<&2, Bool>}>, _ => MNat.le(Nat.add(p, B.len(xs)), total)>

def len_field(+n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {B.len(B.tk(U32.to_nat(n), B.ub(v))) == U32.to_nat(n) : Nat}:
  B.len_tk(U32.to_nat(n), B.ub(v), (%Equal.sym(Nat, B.len(B.ub(v)), 32n, B.len_ub(v)) : MNat.le(U32.to_nat(n), _); hn))

# The first k bits ahead, where xs starts with a k-bit piece f.
def view_head(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +f: List<&2, Bool>, +xs: List<&2, Bool>, +k: Nat, +ek: {B.len(f) == k : Nat}, v: View(tb, total, p, B.app(f, xs))) -> {B.tk(k, B.dp(p, TB.tb(tb))) == f : List<&2, Bool>}:
  match v:
    case Tuple{Tuple{+rest, +e}, h}:
      %Equal.sym(List<&2, Bool>, B.dp(p, TB.tb(tb)), B.app(B.app(f, xs), rest), e) : {B.tk(k, _) == f : List<&2, Bool>}
      %ek : {B.tk(_, B.app(B.app(f, xs), rest)) == f : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(f, xs), rest), B.app(f, B.app(xs, rest)), B.app_assoc(f, xs, rest)) : {B.tk(B.len(f), _) == f : List<&2, Bool>}
      B.tk_len(f, B.app(xs, rest))

# Past a k-bit piece f the stream holds the rest.
def view_skip(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +f: List<&2, Bool>, +xs: List<&2, Bool>, +k: Nat, +ek: {B.len(f) == k : Nat}, v: View(tb, total, p, B.app(f, xs))) -> View(tb, total, Nat.add(p, k), xs):
  match v:
    case Tuple{Tuple{+rest, +e}, h}:
      +X = TB.tb(tb)
      +e2 : {B.dp(Nat.add(p, k), X) == B.app(xs, rest) : List<&2, Bool>} = (
        %Equal.sym(List<&2, Bool>, B.dp(Nat.add(p, k), X), B.dp(k, B.dp(p, X)), R.dp_add(p, k, X)) : {_ == B.app(xs, rest) : List<&2, Bool>}
        %Equal.sym(List<&2, Bool>, B.dp(p, X), B.app(B.app(f, xs), rest), e) : {B.dp(k, _) == B.app(xs, rest) : List<&2, Bool>}
        %ek : {B.dp(_, B.app(B.app(f, xs), rest)) == B.app(xs, rest) : List<&2, Bool>}
        %Equal.sym(List<&2, Bool>, B.app(B.app(f, xs), rest), B.app(f, B.app(xs, rest)), B.app_assoc(f, xs, rest)) : {B.dp(B.len(f), _) == B.app(xs, rest) : List<&2, Bool>}
        B.dp_len(f, B.app(xs, rest)))
      +h2 : MNat.le(Nat.add(Nat.add(p, k), B.len(xs)), total) = (
        %Equal.sym(Nat, Nat.add(Nat.add(p, k), B.len(xs)), Nat.add(p, Nat.add(k, B.len(xs))), MNat.add_assoc(p, k, B.len(xs))) : MNat.le(_, total)
        %ek : MNat.le(Nat.add(p, Nat.add(_, B.len(xs))), total)
        %B.len_app(f, xs) : MNat.le(Nat.add(p, _), total)
        h)
      ((rest, e2), h2)

def view_bound(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +xs: List<&2, Bool>, v: View(tb, total, p, xs)) -> MNat.le(Nat.add(p, B.len(xs)), total):
  match v:
    case Tuple{r, h}:
      h
