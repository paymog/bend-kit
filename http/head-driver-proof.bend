import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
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

def miss_text(+s: String, +limit: Nat, +size: Input.TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), None{}) : Bytes.Bytes & Maybe<&2, U32>}:
  model_miss(Local.count(s, 0), Packed.from_string(s), limit, Input.from_canonical(s, limit, size, fits),
    Input.from_bounded(s, limit, size, fits), fits, room,
    (%Equal.sym(String, Bytes.to_string(Input.pack(s)), Packed.mask(s), Input.from_octets(s, limit, size, fits)) :
      {Search.seek(_, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}; miss))

def request_prefix(+s: String, +max: Nat, +cap: U32, +limit: Nat, +size: Input.TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    small: {Nat.is_lt(U32.to_nat(cap), String.length(s)) == False{} : Bool},
    miss: {Search.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(s)) == Http.TurnMore{Http.SvHead{Input.pack(s)}, False{}} : Http.Turn}:
  %Equal.sym(Http.Turn, Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(s)),
      Http.sv.head.at(max, cap, 0, Bytes.from_string(s)), request_start(s, max, cap, limit, size, fits)) :
    {_ == Http.TurnMore{Http.SvHead{Input.pack(s)}, False{}} : Http.Turn}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) :
    {Http.sv.head.at(max, cap, 0, _) == Http.TurnMore{Http.SvHead{Input.pack(s)}, False{}} : Http.Turn}
  +n = Local.count(s, 0)
  request_wait(n, Packed.from_string(s), max, cap,
    (%Equal.sym(Bool, U32.is_lt(cap, n), Nat.is_lt(U32.to_nat(cap), U32.to_nat(n)), Lemmas.u32_is_lt_nat(cap, n)) : {_ == False{} : Bool}
      %Equal.sym(Nat, U32.to_nat(n), String.length(s), Input.length_word(s, limit, size, fits)) :
        {Nat.is_lt(U32.to_nat(cap), _) == False{} : Bool}
      small), miss_text(s, limit, size, fits, room, miss))

def response_prefix(+s: String, +head: Bool, +limit: Nat, +size: Input.TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(s)) == Http.RtMore{Http.RvHead{Input.pack(s), 0}} : Http.Rt}:
  %Equal.sym(Http.Rt, Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(s)),
      Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.from_string(s), 0, 0})), response_start(s, head, limit, size, fits)) :
    {_ == Http.RtMore{Http.RvHead{Input.pack(s), 0}} : Http.Rt}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) :
    {Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{_, 0, 0})) == Http.RtMore{Http.RvHead{Input.pack(s), 0}} : Http.Rt}
  Equal.cong(Http.Hs, Http.Rt, Http.rv.head, Http.hs.scan(10n, head, Http.HsSeek{Input.pack(s), 0, 0}), Http.HsWait{Input.pack(s), 0},
    response_wait(Local.count(s, 0), Packed.from_string(s), head, 0, miss_text(s, limit, size, fits, room, miss)))

def request_join(+a: String, +b: String, +max: Nat, +cap: U32, +limit: Nat, +size: Input.TextBound(a ++ b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +miss: {Search.seek(Packed.mask(a), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, Bytes.from_string(b)) ==
      Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(a ++ b)) : Http.Turn}:
  +sa = Input.prefix_bound(a, b, limit, size)
  +sb = Input.suffix_bound(a, b, limit, size)
  %Equal.sym(Http.Turn, Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(a ++ b)),
      Http.sv.head.at(max, cap, 0, Bytes.from_string(a ++ b)), request_start(a ++ b, max, cap, limit, size, fits)) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, Bytes.from_string(b)) == _ : Http.Turn}
  %Input.append(a, b, limit, size, fits) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, Bytes.from_string(b)) == Http.sv.head.at(max, cap, 0, _) : Http.Turn}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), Input.pack(a), Input.from_pack(a)) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, Bytes.from_string(b)) == Http.sv.head.at(max, cap, 0, Bytes.append(_, Bytes.from_string(b))) : Http.Turn}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), Input.pack(b), Input.from_pack(b)) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, _) == Http.sv.head.at(max, cap, 0, Bytes.append(Input.pack(a), _)) : Http.Turn}
  request_resume(Local.count(a, 0), Packed.from_string(a), Local.count(b, 0), Packed.from_string(b), max, cap, limit,
    Input.from_canonical(a, limit, sa, fits), Input.from_canonical(b, limit, sb, fits), Input.sum_words(a, b, limit, size, fits), fits, room,
    (%Equal.sym(String, Bytes.to_string(Input.pack(a)), Packed.mask(a), Input.from_octets(a, limit, sa, fits)) :
      {Search.seek(_, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}; miss))

def response_join(+a: String, +b: String, +head: Bool, +limit: Nat, +size: Input.TextBound(a ++ b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +miss: {Search.seek(Packed.mask(a), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, Bytes.from_string(b)) ==
      Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(a ++ b)) : Http.Rt}:
  +sa = Input.prefix_bound(a, b, limit, size)
  +sb = Input.suffix_bound(a, b, limit, size)
  %Equal.sym(Http.Rt, Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(a ++ b)),
      Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.from_string(a ++ b), 0, 0})), response_start(a ++ b, head, limit, size, fits)) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, Bytes.from_string(b)) == _ : Http.Rt}
  %Input.append(a, b, limit, size, fits) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, Bytes.from_string(b)) == Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{_, 0, 0})) : Http.Rt}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), Input.pack(a), Input.from_pack(a)) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, Bytes.from_string(b)) == Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(_, Bytes.from_string(b)), 0, 0})) : Http.Rt}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), Input.pack(b), Input.from_pack(b)) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, _) == Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.append(Input.pack(a), _), 0, 0})) : Http.Rt}
  response_resume(Local.count(a, 0), Packed.from_string(a), Local.count(b, 0), Packed.from_string(b), head, 0, limit,
    Input.from_canonical(a, limit, sa, fits), Input.from_canonical(b, limit, sb, fits), Input.sum_words(a, b, limit, size, fits), fits, room,
    (%Equal.sym(String, Bytes.to_string(Input.pack(a)), Packed.mask(a), Input.from_octets(a, limit, sa, fits)) :
      {Search.seek(_, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}; miss))

# Collapse the first two reads when the first has not completed a head.
def request_reads(+a: String, +b: String, +xs: List<&2, String>, +max: Nat, +cap: U32, +limit: Nat,
    +size: Input.TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), small: {Nat.is_lt(U32.to_nat(cap), String.length(a)) == False{} : Bool},
    +miss: {Search.seek(Packed.mask(a), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.serve.frame.with(Con{a, Con{b, xs}}, max, cap) ==
      Http.serve.frame.with(Con{a ++ b, xs}, max, cap) : Maybe<&1, String & String>}:
  -first = Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(a))
  %Equal.sym(Http.Turn, first, Http.TurnMore{Http.SvHead{Input.pack(a)}, False{}},
      request_prefix(a, max, cap, limit, Input.prefix_bound(a, b, limit, size), fits, room, small, miss)) :
    {Http.sv.frame.go(Con{b, xs}, max, cap, _) == Http.serve.frame.with(Con{a ++ b, xs}, max, cap) : Maybe<&1, String & String>}
  -l = Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(a)}, Bytes.from_string(b))
  -r = Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(a ++ b))
  Equal.cong(Http.Turn, Maybe<&1, String & String>, t => Http.sv.frame.go(xs, max, cap, t),
    l, r, request_join(a, b, max, cap, limit, size, fits, room, miss))

def response_reads(+a: String, +b: String, +xs: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat,
    +size: Input.TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +miss: {Search.seek(Packed.mask(a), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.res.frame(Con{a, Con{b, xs}}, closed, head) == Http.res.frame(Con{a ++ b, xs}, closed, head) : Http.Frame}:
  -first = Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(a))
  %Equal.sym(Http.Rt, first, Http.RtMore{Http.RvHead{Input.pack(a), 0}},
      response_prefix(a, head, limit, Input.prefix_bound(a, b, limit, size), fits, room, miss)) :
    {Http.rt.frame(Http.rv.go(Con{b, xs}, closed, head, _)) == Http.res.frame(Con{a ++ b, xs}, closed, head) : Http.Frame}
  -l = Http.rv.step(False{}, head, Http.RvHead{Input.pack(a), 0}, Bytes.from_string(b))
  -r = Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(a ++ b))
  Equal.cong(Http.Rt, Http.Frame, t => Http.rt.frame(Http.rv.go(xs, closed, head, t)),
    l, r, response_join(a, b, head, limit, size, fits, room, miss))
