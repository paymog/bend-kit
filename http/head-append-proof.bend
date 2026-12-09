import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/PROOF.bend as BytesProof
import ../bytes/hub-proof.bend as Hub
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def linked_length(+n: U32, +t: Tree.Tree<U32>, +canon: Head.Canon(n, t), +limit: Nat, +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(Bytes.to_string(Head.Buf(n, t))) == U32.to_nat(n) : Nat}:
  +d = Local.depth(Local.words(n))
  +shape = Head.canonical_shape(n, t, canon)
  +s = Bytes.to_string(Head.Buf(n, t))
  +local = Local.to_string(Local.Bytes{n, Tree.reify(U32, t)})
  %Equal.sym(String, s, local, Hub.to_string.same(n, t)) : {String.length(_) == U32.to_nat(n) : Nat}
  %Equal.sym(String, local, Search.visible(n, t), Ops.str_tree(n, t, Reverse.shape_of_canon(d, t, n, shape), limit, size, fits)) :
    {String.length(_) == U32.to_nat(n) : Nat}
  Search.visible_len(n, t, Reverse.shape_of_canon(d, t, n, shape), limit, size, fits)

def SumBound(+a: U32, +b: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 3n), limit)

def sum_bound(+a: U32, +b: U32, +limit: Nat, +size: SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) -> Head.Bounded(U32.add(a, b), limit):
  +ab = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +before = MNat.lt_of_le_of_lt(ab, Nat.add(ab, 3n), limit, MNat.le_add_right(ab, 3n), size)
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), ab, Lemmas.u32_add_nat(a, b, MNat.lt_of_lt_of_le(ab, limit, Lemmas.pow2(32n), before, fits))) :
    MNat.lt(Nat.add(_, 3n), limit)
  size

def left_bound(+a: U32, +b: U32, +limit: Nat, size: SumBound(a, b, limit)) -> Head.Bounded(a, limit):
  +la = U32.to_nat(a)
  +lb = U32.to_nat(b)
  MNat.lt_of_le_of_lt(Nat.add(la, 3n), Nat.add(Nat.add(la, lb), 3n), limit,
    MNat.add_le_add_right(la, Nat.add(la, lb), 3n, MNat.le_add_right(la, lb)), size)

def linked_append_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>,
    e: {Local.to_string(Local.Bytes{U32.add(a, b), Tree.reify(U32, Packed.append(a, t, b, u))}) ==
      Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String}) ->
    {Bytes.to_string(Head.Buf(U32.add(a, b), Packed.append(a, t, b, u))) == Bytes.to_string(Head.Buf(a, t)) ++ Bytes.to_string(Head.Buf(b, u)) : String}:
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  +local = Local.to_string(Local.Bytes{n, Tree.reify(U32, out)})
  %Equal.sym(String, Bytes.to_string(Head.Buf(n, out)), local, Hub.to_string.same(n, out)) :
    {_ == Bytes.to_string(Head.Buf(a, t)) ++ Bytes.to_string(Head.Buf(b, u)) : String}
  %Equal.sym(String, Bytes.to_string(Head.Buf(a, t)), Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}), Hub.to_string.same(a, t)) :
    {local == _ ++ Bytes.to_string(Head.Buf(b, u)) : String}
  %Equal.sym(String, Bytes.to_string(Head.Buf(b, u)), Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}), Hub.to_string.same(b, u)) :
    {local == Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ _ : String}
  e

def ResumeFacts(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>) -> Type:
  Head.Canon(U32.add(a, b), Packed.append(a, t, b, u)) &
    {Bytes.to_string(Head.Buf(U32.add(a, b), Packed.append(a, t, b, u))) == Bytes.to_string(Head.Buf(a, t)) ++ Bytes.to_string(Head.Buf(b, u)) : String}

def facts_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>,
    pair: {Local.to_string(Local.Bytes{U32.add(a, b), Tree.reify(U32, Packed.append(a, t, b, u))}) ==
      Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String} &
      Head.Canon(U32.add(a, b), Packed.append(a, t, b, u))) -> ResumeFacts(a, t, b, u):
  (text, canon) = pair
  (canon, linked_append_of(a, t, b, u, text))

def facts(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +limit: Nat, ca: Head.Canon(a, t), cb: Head.Canon(b, u),
    size: SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) -> ResumeFacts(a, t, b, u):
  facts_of(a, t, b, u, Buffer.append_tree(a, t, b, u, ca, cb, limit, size, fits))

def request_of(+max: Nat, +headers: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +limit: Nat,
    +size: Head.Bounded(U32.add(a, b), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), length: {String.length(Bytes.to_string(Head.Buf(a, t))) == U32.to_nat(a) : Nat},
    none: {Search.seek(Bytes.to_string(Head.Buf(a, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}, fs: ResumeFacts(a, t, b, u)) ->
    {Http.sv.head.at(max, headers, 0, Bytes.append(Head.Buf(a, t), Head.Buf(b, u))) == Http.sv.head(max, headers, Head.Buf(a, t), Head.Buf(b, u)) : Http.Turn}:
  (canon, text) = fs
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Head.Buf(n, out), Hub.append_bridge(a, t, b, u)) :
    {Http.sv.head.at(max, headers, 0, _) == Http.sv.head.at(max, headers, Http.head.resume(a), _) : Http.Turn}
  Head.request(max, headers, n, out, a, Bytes.to_string(Head.Buf(a, t)), Bytes.to_string(Head.Buf(b, u)), limit, canon, size, fits, room, length, text, none)

def request(+max: Nat, +headers: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +limit: Nat,
    +ca: Head.Canon(a, t), cb: Head.Canon(b, u), +size: SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    none: {Search.seek(Bytes.to_string(Head.Buf(a, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.head.at(max, headers, 0, Bytes.append(Head.Buf(a, t), Head.Buf(b, u))) == Http.sv.head(max, headers, Head.Buf(a, t), Head.Buf(b, u)) : Http.Turn}:
  request_of(max, headers, a, t, b, u, limit, sum_bound(a, b, limit, size, fits), fits, room,
    linked_length(a, t, ca, limit, left_bound(a, b, limit, size), fits), none, facts(a, t, b, u, limit, ca, cb, size, fits))

def response_of(+head: Bool, +k: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +limit: Nat,
    +size: Head.Bounded(U32.add(a, b), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), length: {String.length(Bytes.to_string(Head.Buf(a, t))) == U32.to_nat(a) : Nat},
    none: {Search.seek(Bytes.to_string(Head.Buf(a, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}, fs: ResumeFacts(a, t, b, u)) ->
    {Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), 0, k}) == Http.hs.more(head, k, Head.Buf(a, t), Head.Buf(b, u)) : Http.Hs}:
  (canon, text) = fs
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Head.Buf(n, out), Hub.append_bridge(a, t, b, u)) :
    {Http.hs.scan(10n, head, Http.HsSeek{_, 0, k}) == Http.hs.scan(10n, head, Http.HsSeek{_, Http.head.resume(a), k}) : Http.Hs}
  Equal.cong(Http.Hs, Http.Hs, st => Http.hs.scan(9n, head, st),
    Http.hs.step(head, Http.HsSeek{Head.Buf(n, out), 0, k}), Http.hs.step(head, Http.HsSeek{Head.Buf(n, out), Http.head.resume(a), k}),
    Head.response(head, k, n, out, a, Bytes.to_string(Head.Buf(a, t)), Bytes.to_string(Head.Buf(b, u)), limit, canon, size, fits, room, length, text, none))

def response(+head: Bool, +k: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +limit: Nat,
    +ca: Head.Canon(a, t), cb: Head.Canon(b, u), +size: SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    none: {Search.seek(Bytes.to_string(Head.Buf(a, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), 0, k}) == Http.hs.more(head, k, Head.Buf(a, t), Head.Buf(b, u)) : Http.Hs}:
  response_of(head, k, a, t, b, u, limit, sum_bound(a, b, limit, size, fits), fits, room,
    linked_length(a, t, ca, limit, left_bound(a, b, limit, size), fits), none, facts(a, t, b, u, limit, ca, cb, size, fits))
