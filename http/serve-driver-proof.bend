import Base
import ./pure.bend as Http
import ./serve-proof.bend as Serve
import ./chunk-server-proof.bend as Server
import ./head-text-proof.bend as Search
import ./chunk-proof.bend as Chunk
import ./head-driver-proof.bend as Head
import ./head-hit-proof.bend as Hit
import ./head-read-proof.bend as Read
import ./serve-head-cap-proof.bend as Cap
import ./serve-body-driver-proof.bend as Body
import ./close-driver-proof.bend as Close
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/search-proof.bend as Text
import ../bytes/search-hit-proof.bend as TextHit
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Find(+s: String, +m: Maybe<&2, U32>) -> Data:
  {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), m) : Bytes.Bytes & Maybe<&2, U32>}

def at(+s: String, +m: Maybe<&2, U32>, eq: {Search.found(s) == m : Maybe<&2, U32>}) -> Find(s, m):
  Equal.trans(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Input.pack(s), Http.head.blank(), 0),
    (Input.pack(s), Search.found(s)), (Input.pack(s), m), Search.pair(s),
    Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, p => (Input.pack(s), p), Search.found(s), m, eq))

def model(+s: String, +m: Maybe<&2, U32>, +limit: Nat, size: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), eq: {Search.found(s) == m : Maybe<&2, U32>}) ->
    {Text.seek(Packed.mask(s), Http.head.blank(), 0n) == Text.position(m) : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Text.seek(Packed.mask(s), Http.head.blank(), 0n), Text.position(Search.found(s)), Text.position(m),
    Equal.sym(Maybe<&2, Nat>, Text.position(Search.found(s)), Text.seek(Packed.mask(s), Http.head.blank(), 0n), Search.seek(s, limit, size, fits, room)),
    Equal.cong(Maybe<&2, U32>, Maybe<&2, Nat>, Text.position, Search.found(s), m, eq))

def over_miss(+s: String, +max: Nat, +cap: U32, miss: Find(s, None{}),
    big: {U32.is_lt(cap, Local.count(s, 0)) == True{} : Bool}) ->
    {Http.sv.head.at(max, cap, 0, Input.pack(s)) == Http.TurnFail{431} : Http.Turn}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Input.pack(s), Http.head.blank(), 0), (Input.pack(s), None{}), miss) :
    {Http.sv.seek(max, cap, Local.count(s, 0), _) == Http.TurnFail{431} : Http.Turn}
  %Equal.sym(Bool, U32.is_lt(cap, Local.count(s, 0)), True{}, big) : {Http.sv.hit.none(_, Input.pack(s)) == Http.TurnFail{431} : Http.Turn}
  {==}

def over_hit(+s: String, +max: Nat, +cap: U32, +i: U32, hit: Find(s, Some{i}),
    big: {U32.is_lt(cap, U32.add(i, 4)) == True{} : Bool}) ->
    {Http.sv.head.at(max, cap, 0, Input.pack(s)) == Http.TurnFail{431} : Http.Turn}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Input.pack(s), Http.head.blank(), 0), (Input.pack(s), Some{i}), hit) :
    {Http.sv.seek(max, cap, Local.count(s, 0), _) == Http.TurnFail{431} : Http.Turn}
  %Equal.sym(Bool, U32.is_lt(cap, U32.add(i, 4)), True{}, big) :
    {Http.sv.hit.some(_, max, U32.add(i, 4), Local.count(s, 0), Input.pack(s)) == Http.TurnFail{431} : Http.Turn}
  {==}

def same_hit(+s: String, +t: String, +i: U32, +limit: Nat, +bound: Input.TextBound(s ++ t, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), hit: Find(s, Some{i})) -> Find(s ++ t, Some{i}):
  +sa = Input.prefix_bound(s, t, limit, bound)
  +sb = Input.suffix_bound(s, t, limit, bound)
  %Read.append_pack(s, t, limit, bound, fits) : {Bytes.find.from(_, Http.head.blank(), 0) == (_, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  Hit.after_append(Local.count(s, 0), Packed.from_string(s), Local.count(t, 0), Packed.from_string(t), i, limit,
    Input.from_canonical(s, limit, sa, fits), Input.from_canonical(t, limit, sb, fits), Input.sum_words(s, t, limit, bound, fits), fits, room, hit)

def fail_both(+xs: Serve.Pieces(), +max: Nat, +cap: U32, -a: Http.Turn, -b: Http.Turn,
    left: {a == Http.TurnFail{431} : Http.Turn}, right: {b == Http.TurnFail{431} : Http.Turn}) ->
    {Http.sv.frame.go(xs, max, cap, a) == Http.sv.frame.go(Nil{}, max, cap, b) : Serve.Answer()}:
  %Equal.sym(Http.Turn, a, Http.TurnFail{431}, left) : {Http.sv.frame.go(xs, max, cap, _) == Http.sv.frame.go(Nil{}, max, cap, b) : Serve.Answer()}
  %Equal.sym(Http.Turn, b, Http.TurnFail{431}, right) : {Http.sv.frame.go(xs, max, cap, Http.TurnFail{431}) == Http.sv.frame.go(Nil{}, max, cap, _) : Serve.Answer()}
  Server.fail(xs, max, cap, 431)

def word_over(+cap: U32, +n: U32, h: MNat.lt(U32.to_nat(cap), U32.to_nat(n))) ->
    {U32.is_lt(cap, n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(cap, n), Nat.is_lt(U32.to_nat(cap), U32.to_nat(n)), Lemmas.u32_is_lt_nat(cap, n)) : {_ == True{} : Bool}
  h

def length_over(+s: String, +cap: U32, +limit: Nat, sz: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    h: MNat.lt(U32.to_nat(cap), String.length(s))) -> {U32.is_lt(cap, Local.count(s, 0)) == True{} : Bool}:
  word_over(cap, Local.count(s, 0), (
    %Equal.sym(Nat, U32.to_nat(Local.count(s, 0)), String.length(s), Input.length_word(s, limit, sz, fits)) :
      MNat.lt(U32.to_nat(cap), _)
    h))

def mask_over(+s: String, +cap: U32, +limit: Nat, sz: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    h: {U32.is_lt(cap, Local.count(s, 0)) == True{} : Bool}) -> MNat.lt(U32.to_nat(cap), String.length(Packed.mask(s))):
  %Equal.sym(Nat, String.length(Packed.mask(s)), String.length(s), Packed.mask_length(s)) : MNat.lt(U32.to_nat(cap), _)
  %Input.length_word(s, limit, sz, fits) : MNat.lt(U32.to_nat(cap), _)
  %Lemmas.u32_is_lt_nat(cap, Local.count(s, 0)) : {_ == True{} : Bool}
  h

def add_over(+i: U32, +width: U32, +cap: U32, +n: U32,
    big: MNat.lt(U32.to_nat(cap), Nat.add(U32.to_nat(i), U32.to_nat(width))),
    upper: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(width)), U32.to_nat(n))) ->
    {U32.is_lt(cap, U32.add(i, width)) == True{} : Bool}:
  +w = Nat.add(U32.to_nat(i), U32.to_nat(width))
  +e = Lemmas.u32_add_nat(i, width, MNat.lt_of_le_of_lt(w, U32.to_nat(n), Lemmas.pow2(32n), upper, Lemmas.u32_to_nat_lt(n)))
  word_over(cap, U32.add(i, width), (%Equal.sym(Nat, U32.to_nat(U32.add(i, width)), w, e) : MNat.lt(U32.to_nat(cap), _); big))


def hit_over(+s: String, +i: U32, +cap: U32, +limit: Nat, sz: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    hit: {Text.seek(Packed.mask(s), Http.head.blank(), 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>},
    big: MNat.lt(U32.to_nat(cap), Nat.add(U32.to_nat(i), 4n))) ->
    {U32.is_lt(cap, U32.add(i, 4)) == True{} : Bool}:
  +n = U32.to_nat(Local.count(s, 0))
  +w = Nat.add(U32.to_nat(i), 4n)
  +upper : MNat.le(w, n) = (
    %Equal.sym(Nat, n, String.length(s), Input.length_word(s, limit, sz, fits)) : MNat.le(w, _)
    %Packed.mask_length(s) : MNat.le(w, _)
    TextHit.seek_bound(Http.head.blank(), Packed.mask(s), U32.to_nat(i), hit))
  add_over(i, 4, cap, Local.count(s, 0), big, upper)

def over_full(m: Maybe<&2, U32>, +s: String, +t: String, +max: Nat, +cap: U32, +limit: Nat,
    +size: Input.TextBound(s ++ t, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +miss: {Text.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>},
    +old: MNat.lt(U32.to_nat(cap), String.length(Packed.mask(s))),
    +eq: {Search.found(s ++ t) == m : Maybe<&2, U32>}) ->
    {Http.sv.head.at(max, cap, 0, Input.pack(s ++ t)) == Http.TurnFail{431} : Http.Turn}:
  match m:
    case None{}:
      +len = String.length(s)
      +rest = String.length(t)
      +n = U32.to_nat(cap)
      +old_len : MNat.lt(n, len) = (%Packed.mask_length(s) : MNat.lt(n, _); old)
      over_miss(s ++ t, max, cap, at(s ++ t, None{}, eq),
        length_over(s ++ t, cap, limit, size, fits, (
          %Equal.sym(Nat, String.length(s ++ t), Nat.add(len, rest), Packed.length_append(s, t)) : MNat.lt(n, _)
          MNat.lt_of_lt_of_le(n, len, Nat.add(len, rest), old_len, MNat.le_add_right(len, rest)))))
    case Some{+i}:
      +e = model(s ++ t, Some{i}, limit, size, fits, room, eq)
      +next = Cap.after_miss(Packed.mask(s), Packed.mask(t), U32.to_nat(i), miss, (
        %Model.mask_append(s, t) :
          {Text.seek(_, Http.head.blank(), 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
        e))
      over_hit(s ++ t, max, cap, i, at(s ++ t, Some{i}, eq),
        hit_over(s ++ t, i, cap, limit, size, fits, e,
          MNat.lt_trans(U32.to_nat(cap), String.length(Packed.mask(s)), Nat.add(U32.to_nat(i), 4n), old, next)))

def next_head(+x: String, +y: String, +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(x ++ y, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Text.seek(Packed.mask(x), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(x)}, Bytes.from_string(y)) ==
      Http.sv.head.at(max, cap, 0, Input.pack(x ++ y)) : Http.Turn}:
  +a = Local.count(x, 0)
  +t = Packed.from_string(x)
  +b = Local.count(y, 0)
  +u = Packed.from_string(y)
  +sx = Input.prefix_bound(x, y, limit, bound)
  +sy = Input.suffix_bound(x, y, limit, bound)
  %Read.append_pack(x, y, limit, bound, fits) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(x)}, Bytes.from_string(y)) == Http.sv.head.at(max, cap, 0, _) : Http.Turn}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(y), Input.pack(y), Input.from_pack(y)) :
    {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(x)}, _) == Http.sv.head.at(max, cap, 0, Bytes.append(Input.pack(x), Input.pack(y))) : Http.Turn}
  Head.request_resume(a, t, b, u, max, cap, limit, Input.from_canonical(x, limit, sx, fits),
    Input.from_canonical(y, limit, sy, fits), Input.sum_words(x, y, limit, bound, fits), fits, room,
    (%Equal.sym(String, Bytes.to_string(Input.pack(x)), Packed.mask(x), Input.from_octets(x, limit, sx, fits)) :
      {Text.seek(_, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}; miss))

def Collapse(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32) -> Data:
  {Http.sv.frame.go(xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s))) ==
    Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(Body.Join(s, xs)))) : Serve.Answer()}

def go_wait(+s: String, +x: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, -next: Http.Turn,
    waiting: {Http.sv.head.at(max, cap, 0, Input.pack(s)) == Http.TurnMore{Http.SvHead{Input.pack(s)}, False{}} : Http.Turn},
    step: {Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(s)}, Bytes.from_string(x)) == next : Http.Turn},
    ih: {Http.sv.frame.go(xs, max, cap, next) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(Body.Join(s, Con{x, xs})))) : Serve.Answer()}) ->
    Collapse(s, Con{x, xs}, max, cap):
  -end = Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(Body.Join(s, Con{x, xs}))))
  %Equal.sym(Http.Turn, Http.sv.head.at(max, cap, 0, Input.pack(s)), Http.TurnMore{Http.SvHead{Input.pack(s)}, False{}}, waiting) :
    {Http.sv.frame.go(Con{x, xs}, max, cap, _) == end : Serve.Answer()}
  %Equal.sym(Http.Turn, Http.sv.step(False{}, max, cap, Http.SvHead{Input.pack(s)}, Bytes.from_string(x)), next, step) :
    {Http.sv.frame.go(xs, max, cap, _) == end : Serve.Answer()}
  ih

def miss_case(big: Bool, +s: String, +x: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(Body.Join(s, Con{x, xs}), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +at_none: Find(s, None{}),
    +miss: {Text.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>},
    +flag: {U32.is_lt(cap, Local.count(s, 0)) == big : Bool}, next: Collapse(s ++ x, xs, max, cap)) ->
    Collapse(s, Con{x, xs}, max, cap):
  match big:
    case True{}:
      +tail = Close.flatten(Con{x, xs})
      fail_both(Con{x, xs}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s)), Http.sv.head.at(max, cap, 0, Input.pack(s ++ tail)),
        over_miss(s, max, cap, at_none, flag),
        over_full(Search.found(s ++ tail), s, tail, max, cap, limit, bound, fits, room, miss,
          mask_over(s, cap, limit, Input.prefix_bound(s, tail, limit, bound), fits, flag), {==}))
    case False{}:
      +tail = Close.flatten(xs)
      +assoc = Packed.append_assoc(s, x, tail)
      +sb : Input.TextBound((s ++ x) ++ tail, limit) =
        (%Equal.sym(String, (s ++ x) ++ tail, s ++ (x ++ tail), assoc) : Input.TextBound(_, limit); bound)
      go_wait(s, x, xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s ++ x)),
        Head.request_wait(Local.count(s, 0), Packed.from_string(s), max, cap, flag, at_none),
        next_head(s, x, max, cap, limit, Input.prefix_bound(s ++ x, tail, limit, sb), fits, room, miss),
        (%assoc : {Http.sv.frame.go(xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s ++ x))) ==
          Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(_))) : Serve.Answer()}; next))

def hit_case(big: Bool, +s: String, +xs: Serve.Pieces(), +i: U32, +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(Body.Join(s, xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +e: Find(s, Some{i}), +flag: {U32.is_lt(cap, U32.add(i, 4)) == big : Bool}) ->
    Collapse(s, xs, max, cap):
  match big:
    case False{}:
      Read.request_hit(s, xs, i, max, cap, limit, bound, fits, room, flag, e)
    case True{}:
      +t = Close.flatten(xs)
      fail_both(xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s)), Http.sv.head.at(max, cap, 0, Input.pack(s ++ t)),
        over_hit(s, max, cap, i, e, flag), over_hit(s ++ t, max, cap, i, same_hit(s, t, i, limit, bound, fits, room, e), flag))

def step(m: Maybe<&2, U32>, +s: String, +x: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(Body.Join(s, Con{x, xs}), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +e: {Search.found(s) == m : Maybe<&2, U32>},
    next: Collapse(s ++ x, xs, max, cap)) ->
    Collapse(s, Con{x, xs}, max, cap):
  match m:
    case None{}:
      miss_case(U32.is_lt(cap, Local.count(s, 0)), s, x, xs, max, cap, limit, bound, fits, room, at(s, None{}, e),
        model(s, None{}, limit, Input.prefix_bound(s, Close.flatten(Con{x, xs}), limit, bound), fits, room, e), {==}, next)
    case Some{+i}:
      hit_case(U32.is_lt(cap, U32.add(i, 4)), s, Con{x, xs}, i, max, cap, limit, bound, fits, room, at(s, Some{i}, e), {==})

def go(+xs: Serve.Pieces(), +s: String, +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(Body.Join(s, xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit)) -> Collapse(s, xs, max, cap):
  match xs:
    case Nil{}:
      %Equal.sym(String, s ++ "", s, Chunk.append_nil(s)) :
        {Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s))) ==
        Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(_))) : Serve.Answer()}
      {==}
    case Con{+x, +rest}:
      step(Search.found(s), s, x, rest, max, cap, limit, bound, fits, room, {==},
        go(rest, s ++ x, max, cap, limit, (
          %Equal.sym(String, (s ++ x) ++ Close.flatten(rest), Body.Join(s, Con{x, rest}),
              Packed.append_assoc(s, x, Close.flatten(rest))) : Input.TextBound(_, limit)
          bound), fits, room))

def not_below_zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def initial(+max: Nat, +cap: U32) ->
    {Http.sv.head.at(max, cap, 0, Input.pack("")) == Http.TurnMore{Http.sv.none(), False{}} : Http.Turn}:
  Head.request_wait(0, Packed.from_string(""), max, cap, (
    %Equal.sym(Bool, U32.is_lt(cap, 0), Nat.is_lt(U32.to_nat(cap), 0n), Lemmas.u32_is_lt_nat(cap, 0)) : {_ == False{} : Bool}
    not_below_zero(U32.to_nat(cap))), {==})

def one(+s: String, +max: Nat, +cap: U32, +limit: Nat, bound: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.serve.frame.with(Con{s, Nil{}}, max, cap) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s))) : Serve.Answer()}:
  %Input.from_pack(s) :
    {Http.sv.frame.go(Nil{}, max, cap, Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(s))) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, _)) : Serve.Answer()}
  Equal.cong(Http.Turn, Serve.Answer(), t => Http.sv.frame.go(Nil{}, max, cap, t),
    Http.sv.step(False{}, max, cap, Http.sv.none(), Bytes.from_string(s)), Http.sv.head.at(max, cap, 0, Bytes.from_string(s)),
    Head.request_start(s, max, cap, limit, bound, fits))

def collapse(+xs: Serve.Pieces(), +max: Nat, +cap: U32, +limit: Nat,
    +bound: Input.TextBound(Close.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit)) ->
    {Http.serve.frame.with(xs, max, cap) == Http.serve.frame.with(Con{Close.flatten(xs), Nil{}}, max, cap) : Serve.Answer()}:
  +s = Close.flatten(xs)
  %initial(max, cap) :
    {Http.sv.frame.go(xs, max, cap, _) == Http.serve.frame.with(Con{s, Nil{}}, max, cap) : Serve.Answer()}
  %Equal.sym(Serve.Answer(), Http.serve.frame.with(Con{s, Nil{}}, max, cap),
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s))), one(s, max, cap, limit, bound, fits)) :
    {Http.sv.frame.go(xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(""))) == _ : Serve.Answer()}
  go(xs, "", max, cap, limit, bound, fits, room)
