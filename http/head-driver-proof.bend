import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./packed-input-proof.bend as Input
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def model_miss(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Bytes.to_string(Head.Buf(n, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), None{}) : Bytes.Bytes & Maybe<&2, U32>}:
  +needle = Http.head.blank()
  +s = Bytes.to_string(Head.Buf(n, t))
  +p = Hub.find_from_tree(n, t, needle, 0)
  +bridge = Hub.find_from_bridge(n, t, needle, 0)
  +e : {Search.position(p) == None{} : Maybe<&2, Nat>} = (
    %bridge : {Search.result(_) == None{} : Maybe<&2, Nat>}
    %Equal.sym(Maybe<&2, Nat>, Search.result(Bytes.find.from(Head.Buf(n, t), needle, 0)), Search.seek(s, needle, 0n),
      Search.seek_linked_tree(n, t, needle, 0, Head.canonical_shape(n, t, canon), limit, size, fits, room)) :
      {_ == None{} : Maybe<&2, Nat>}
    miss)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), needle, 0), (Head.Buf(n, t), p), bridge) :
    {_ == (Head.Buf(n, t), None{}) : Bytes.Bytes & Maybe<&2, U32>}
  Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, x => (Head.Buf(n, t), x), p, None{}, Head.position_inj(p, None{}, e))

def initial_buffer(+s: String, +limit: Nat, size: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.append(Bytes.new(0), Bytes.from_string(s)) == Bytes.from_string(s) : Bytes.Bytes}:
  Input.append("", s, limit, size, fits)

def request_start(+s: String, +max: Nat, +cap: U32, +limit: Nat,
    size: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(s)) == Http.sv.head.at(max, cap, 0, Bytes.from_string(s)) : Http.Turn}:
  Equal.cong(Bytes.Bytes, Http.Turn, b => Http.sv.head.at(max, cap, 0, b),
    Bytes.append(Bytes.new(0), Bytes.from_string(s)), Bytes.from_string(s), initial_buffer(s, limit, size, fits))

def response_start(+s: String, +head: Bool, +limit: Nat,
    size: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(s)) ==
      Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.from_string(s), 0, 0})) : Http.Rt}:
  Equal.cong(Bytes.Bytes, Http.Rt, b => Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{b, 0, 0})),
    Bytes.append(Bytes.new(0), Bytes.from_string(s)), Bytes.from_string(s), initial_buffer(s, limit, size, fits))

def request_wait(+n: U32, +t: Tree.Tree<U32>, +max: Nat, +cap: U32,
    small: {U32.is_lt(cap, n) == False{} : Bool},
    miss: {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), None{}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.sv.head.at(max, cap, 0, Head.Buf(n, t)) == Http.TurnMore{Http.SvHead{Head.Buf(n, t)}, False{}} : Http.Turn}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0), (Head.Buf(n, t), None{}), miss) :
    {Http.sv.seek(max, cap, n, _) == Http.TurnMore{Http.SvHead{Head.Buf(n, t)}, False{}} : Http.Turn}
  %Equal.sym(Bool, U32.is_lt(cap, n), False{}, small) :
    {Http.sv.hit.none(_, Head.Buf(n, t)) == Http.TurnMore{Http.SvHead{Head.Buf(n, t)}, False{}} : Http.Turn}
  {==}

def response_wait(+n: U32, +t: Tree.Tree<U32>, +head: Bool, +k: U32,
    miss: {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), None{}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.hs.scan(10n, head, Http.HsSeek{Head.Buf(n, t), 0, k}) == Http.HsWait{Head.Buf(n, t), k} : Http.Hs}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0), (Head.Buf(n, t), None{}), miss) :
    {Http.hs.scan(9n, head, Http.hs.seek(head, k, n, _)) == Http.HsWait{Head.Buf(n, t), k} : Http.Hs}
  {==}

def request_resume(+n: U32, +t: Tree.Tree<U32>, +m: U32, +u: Tree.Tree<U32>, +max: Nat, +cap: U32, +limit: Nat,
    canon: Head.Canon(n, t), next: Head.Canon(m, u), size: Append.SumBound(n, m, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Bytes.to_string(Head.Buf(n, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.step(False{}, max, cap, Http.SvHead{Head.Buf(n, t)}, Head.Buf(m, u)) ==
      Http.sv.head.at(max, cap, 0, Bytes.append(Head.Buf(n, t), Head.Buf(m, u))) : Http.Turn}:
  Equal.sym(Http.Turn, Http.sv.head.at(max, cap, 0, Bytes.append(Head.Buf(n, t), Head.Buf(m, u))),
    Http.sv.head(max, cap, Head.Buf(n, t), Head.Buf(m, u)), Append.request(max, cap, n, t, m, u, limit, canon, next, size, fits, room, miss))

def response_resume(+n: U32, +t: Tree.Tree<U32>, +m: U32, +u: Tree.Tree<U32>, +head: Bool, +k: U32, +limit: Nat,
    canon: Head.Canon(n, t), next: Head.Canon(m, u), size: Append.SumBound(n, m, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Bytes.to_string(Head.Buf(n, t)), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.rv.step(False{}, head, Http.RvHead{Head.Buf(n, t), k}, Head.Buf(m, u)) ==
      Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(Head.Buf(n, t), Head.Buf(m, u)), 0, k})) : Http.Rt}:
  -from = Http.hs.more(head, k, Head.Buf(n, t), Head.Buf(m, u))
  -fresh = Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(Head.Buf(n, t), Head.Buf(m, u)), 0, k})
  Equal.cong(Http.Hs, Http.Rt, Http.rv.head, from, fresh,
    Equal.sym(Http.Hs, fresh, from, Append.response(head, k, n, t, m, u, limit, canon, next, size, fits, room, miss)))
