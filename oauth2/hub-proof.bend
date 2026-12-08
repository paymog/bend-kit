# The bytes checkout proves from_string against its own module; ../bytes/hub-proof.bend replays base64
# against the hub import oauth2 pins, and these bridges add from_string and oauth2's base64url.
import Base
import ./LAWS.bend as Laws
import ./pure.bend as O
import ./base64-proof.bend as B64
import ../bytes/bytes.bend as L
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat


def b64url.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, Tree.reify(U32, t)}))) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  %B64.back.encode(Bytes.Bytes{len, Tree.reify(U32, t)}) : {Bytes.from_base64(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  Hub.roundtrip.tree(len, t, h, limit, hn4, hu)

def b64url.snapshot(+len: U32, -a: Array<U32>, +h: {L.canonical(L.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) ->
    {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, a}))) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Put.Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {L.canonical(L.Bytes{len, _}) == True{} : Bool}; h)
      +proof = b64url.tree(len, t, ht, limit, hn4, hu)
      %et : {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, _}))) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      proof

# ---- from_string

def flush(full: Bool, +t: Tree.Tree<U32>, +k: U32, +w: U32) -> {Tree.reify(U32, Packed.flush(full, t, k, w)) == Bytes.flush(full, Tree.reify(U32, t), k, w) : Array<U32>}:
  match full:
    case True{}:
      Packed.set_bridge(t, k, w)
    case False{}:
      {==}

def from.go(+s: String, +t: Tree.Tree<U32>, +i: U32, +w: U32) -> {Tree.reify(U32, Packed.from.go(s, t, i, w)) == Bytes.from.go(s, Tree.reify(U32, t), i, w) : Array<U32>}:
  match s:
    case SNil{}:
      +r = U32.and(i, 3)
      flush(U32.is_ne(r, 0), t, U32.shrn(i, 2n), U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, r), 3), 8))))
    case SCon{Chr{+c}, +tail}:
      +w2 = U32.or(U32.shrn(w, 8n), U32.shln(Bytes.b8(c), 24n))
      +full = U32.is_eq(U32.and(i, 3), 3)
      %flush(full, t, U32.shrn(i, 2n), w2) : {Tree.reify(U32, Packed.from.go(s, t, i, w)) == Bytes.from.go(tail, _, U32.add(i, 1), Bool.pick(U32, full, 0, w2)) : Array<U32>}
      from.go(tail, Packed.flush(full, t, U32.shrn(i, 2n), w2), U32.add(i, 1), Bool.pick(U32, full, 0, w2))

def from_string(+s: String) -> {Bytes.Bytes{L.count(s, 0), Tree.reify(U32, Packed.from_string(s))} == Bytes.from_string(s) : Bytes.Bytes}:
  +n = L.count(s, 0)
  %Hub.count(s, 0) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{_, Bytes.from.go(s, Bytes.alloc(_), 0, 0)} : Bytes.Bytes}
  %Hub.alloc(n) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} : Bytes.Bytes}
  %Packed.fresh_bridge(L.depth(L.words(n))) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} : Bytes.Bytes}
  %from.go(s, Packed.alloc(n), 0, 0) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, _} : Bytes.Bytes}
  {==}

def basic(+c: String, +limit: Nat, +bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(String.length(c), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Bytes.to_base64(Bytes.from_string(c))) == Some{Bytes.from_string(c)} : Maybe<&1, Bytes.Bytes>}:
  +ln = String.length(c)
  +n = L.count(c, 0)
  +t = Packed.from_string(c)
  +hn : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n), limit, MNat.add_le_add_right(ln, Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n, RT.le4_div(ln)), bound)
  +en : {U32.to_nat(n) == ln : Nat} = Packed.canonical_length(c, limit, hn, hu)
  +hn4 : MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(n), 2n), 3n), 4n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), ln, en) : MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(_, 2n), 3n), 4n), 3n), limit); bound)
  +ht : Put.Canon(n, t) = (%Packed.from_bridge(c) : {L.canonical(_) == True{} : Bool}; Reverse.canonical_from_string(c, limit, hn, hu))
  %from_string(c) : {Bytes.from_base64(Bytes.to_base64(_)) == Some{_} : Maybe<&1, Bytes.Bytes>}
  Hub.roundtrip.tree(n, t, ht, limit, hn4, hu)
