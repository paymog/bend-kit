import Base
import ./pure.bend as Http
import ./head-model.bend as Rules
import ./close-driver-proof.bend as Reads
import ./chunk-proof.bend as Text
import ./head-read-proof.bend as Cut
import ./head-resume-proof.bend as Head
import ./head-text-proof.bend as Search
import ./head-driver-proof.bend as Driver
import ./response-head-driver-proof.bend as Scan
import ./response-body-driver-proof.bend as Body
import ./response-len-proof.bend as Len
import ./packed-input-proof.bend as Input
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Model
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# An observer keeps the whole response but drops any bytes after its body.
def Seen(+f: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, st: Http.Hs) -> Http.Frame:
  Len.observe(xs, closed, head, Http.rv.head(Http.hs.scan(f, head, st)))

def ScanPair(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, -short: Http.Hs, -whole: Http.Hs) -> Type:
  {Seen(f, xs, closed, head, short) == Seen(g, Nil{}, closed, head, whole) : Http.Frame}

def Claim(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32, +s: String) -> Type:
  ScanPair(f, g, xs, closed, head, Scan.fresh(head, k, s), Scan.fresh(head, k, s ++ Reads.flatten(xs)))

def after_step(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool,
    -a: Http.Hs, -b: Http.Hs, -c: Http.Hs, -d: Http.Hs,
    eq: {Http.hs.step(head, a) == c : Http.Hs} & {Http.hs.step(head, b) == d : Http.Hs}, next: ScanPair(f, g, xs, closed, head, c, d)) ->
    ScanPair(1n+f, 1n+g, xs, closed, head, a, b):
  (x, y) = eq
  %Equal.sym(Http.Hs, Http.hs.step(head, a), c, x) : ScanPair(f, g, xs, closed, head, _, Http.hs.step(head, b))
  %Equal.sym(Http.Hs, Http.hs.step(head, b), d, y) : ScanPair(f, g, xs, closed, head, c, _)
  next

def bad_reads(+xs: List<&2, String>, +closed: Bool, +head: Bool) -> {Len.observe(xs, closed, head, Http.RtBad{}) == Http.FrameBad{} : Http.Frame}:
  match xs closed:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{x, t} False{}:
      {==}
    case Con{x, t} True{}:
      {==}

def bad_pair(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool) -> ScanPair(f, g, xs, closed, head, Http.HsBad{}, Http.HsBad{}):
  %Equal.sym(Http.Hs, Http.hs.scan(f, head, Http.HsBad{}), Http.HsBad{}, Scan.rejected(f, head)) :
    {Len.observe(xs, closed, head, Http.rv.head(_)) == Seen(g, Nil{}, closed, head, Http.HsBad{}) : Http.Frame}
  %Equal.sym(Http.Hs, Http.hs.scan(g, head, Http.HsBad{}), Http.HsBad{}, Scan.rejected(g, head)) :
    {Len.observe(xs, closed, head, Http.RtBad{}) == Len.observe(Nil{}, closed, head, Http.rv.head(_)) : Http.Frame}
  Equal.trans(Http.Frame, Len.observe(xs, closed, head, Http.RtBad{}), Http.FrameBad{}, Len.observe(Nil{}, closed, head, Http.RtBad{}),
    bad_reads(xs, closed, head), Equal.sym(Http.Frame, Len.observe(Nil{}, closed, head, Http.RtBad{}), Http.FrameBad{}, bad_reads(Nil{}, closed, head)))

def finish(m: Maybe<&2, Http.Rb>, +f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool,
    +status: U32, +fields: Body.Fields(), +s: String, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +size: Input.TextBound(s ++ Reads.flatten(xs), limit), active: Body.classified(m), cap: Head.Bounded(Http.fetch.max.bytes(), limit)) ->
    ScanPair(f, g, xs, closed, head, Http.hs.final(status, fields, Bytes.from_string(s), m),
      Http.hs.final(status, fields, Bytes.from_string(s ++ Reads.flatten(xs)), m)):
  match m:
    case None{}:
      bad_pair(f, g, xs, closed, head)
    case Some{+rb}:
      -res : Http.Res = Http.Res{status, fields, Bytes.new(0)}
      -a : Http.Hs = Http.HsRes{res, rb, Bytes.from_string(s)}
      -b : Http.Hs = Http.HsRes{res, rb, Bytes.from_string(s ++ Reads.flatten(xs))}
      %Equal.sym(Http.Hs, Http.hs.scan(f, head, a), a, Scan.final(f, head, res, rb, Bytes.from_string(s))) :
        {Len.observe(xs, closed, head, Http.rv.head(_)) == Seen(g, Nil{}, closed, head, b) : Http.Frame}
      %Equal.sym(Http.Hs, Http.hs.scan(g, head, b), b, Scan.final(g, head, res, rb, Bytes.from_string(s ++ Reads.flatten(xs)))) :
        {Len.observe(xs, closed, head, Http.rv.head(a)) == Len.observe(Nil{}, closed, head, Http.rv.head(_)) : Http.Frame}
      Body.collapse(rb, xs, s, closed, head, status, fields, limit, fits, size, active, n => e => Body.length_room(n, limit, cap, e))

def Wait(+xs: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat) -> Type:
  @s:String -> @k:U32 -> @g:Nat -> Scan.InterimCount(k) -> Scan.Room(g, k) ->
    Input.TextBound(s ++ Reads.flatten(xs), limit) -> {Model.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>} ->
    {Len.observe(xs, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) ==
      Seen(g, Nil{}, closed, head, Scan.fresh(head, k, s ++ Reads.flatten(xs))) : Http.Frame}

def Again(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat) -> Type:
  @k:U32 -> @s:String -> Scan.InterimCount(k) -> Scan.Room(f, k) -> Scan.Room(g, k) -> Input.TextBound(s ++ Reads.flatten(xs), limit) -> Wait(xs, closed, head, limit) ->
    Claim(f, g, xs, closed, head, k, s)

def advance_both(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32,
    +s: String, +limit: Nat, size: Input.TextBound(s ++ Reads.flatten(xs), limit),
    first: Scan.InterimCount(k) & Scan.Room(f, k), second: Scan.InterimCount(k) & Scan.Room(g, k),
    again: Again(f, g, xs, closed, head, limit), wait: Wait(xs, closed, head, limit)) ->
    Claim(f, g, xs, closed, head, k, s):
  (count, fr) = first
  (unused, gr) = second
  again(k, s, count, fr, gr, size, wait)

def continue(skips: Bool, +f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32,
    +s: String, +limit: Nat, size: Input.TextBound(s ++ Reads.flatten(xs), limit),
    ef: Scan.Room(1n+f, k), eg: Scan.Room(1n+g, k), +eq: {U32.is_lt(k, 8) == skips : Bool},
    again: Again(f, g, xs, closed, head, limit), wait: Wait(xs, closed, head, limit)) ->
    ScanPair(f, g, xs, closed, head, Http.hs.skip(skips, k, Bytes.from_string(s)), Http.hs.skip(skips, k, Bytes.from_string(s ++ Reads.flatten(xs)))):
  match skips:
    case False{}:
      bad_pair(f, g, xs, closed, head)
    case True{}:
      %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) :
        ScanPair(f, g, xs, closed, head, Http.HsSeek{_, 0, U32.add(k, 1)}, Http.HsSeek{Bytes.from_string(s ++ Reads.flatten(xs)), 0, U32.add(k, 1)})
      +wire = s ++ Reads.flatten(xs)
      %Equal.sym(Bytes.Bytes, Bytes.from_string(wire), Input.pack(wire), Input.from_pack(wire)) :
        ScanPair(f, g, xs, closed, head, Scan.fresh(head, U32.add(k, 1), s), Http.HsSeek{_, 0, U32.add(k, 1)})
      advance_both(f, g, xs, closed, head, U32.add(k, 1), s, limit, size, Scan.advance(f, k, eq, ef), Scan.advance(g, k, eq, eg), again, wait)

def picked(interim: Bool, +f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32,
    +status: U32, +fields: Body.Fields(), +s: String, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)),
    size: Input.TextBound(s ++ Reads.flatten(xs), limit), ef: Scan.Room(1n+f, k), eg: Scan.Room(1n+g, k),
    cap: Head.Bounded(Http.fetch.max.bytes(), limit), again: Again(f, g, xs, closed, head, limit), wait: Wait(xs, closed, head, limit)) ->
    ScanPair(f, g, xs, closed, head, Rules.res.pick(interim, head, k, status, fields, Bytes.from_string(s)),
      Rules.res.pick(interim, head, k, status, fields, Bytes.from_string(s ++ Reads.flatten(xs)))):
  match interim:
    case False{}:
      +nobody = Http.frame.nobody(status, head)
      finish(Rules.rb.of(fields, nobody), f, g, xs, closed, head, status, fields, s, limit, fits, size, Body.from_head(nobody, fields), cap)
    case True{}:
      continue(U32.is_lt(k, 8), f, g, xs, closed, head, k, s, limit, size, ef, eg, {==}, again, wait)

def parsed(frame: Http.Frame, +f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32,
    +s: String, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), size: Input.TextBound(s ++ Reads.flatten(xs), limit),
    ef: Scan.Room(1n+f, k), eg: Scan.Room(1n+g, k), cap: Head.Bounded(Http.fetch.max.bytes(), limit),
    again: Again(f, g, xs, closed, head, limit), wait: Wait(xs, closed, head, limit)) ->
    ScanPair(f, g, xs, closed, head, Scan.accepted(head, k, s, frame), Scan.accepted(head, k, s ++ Reads.flatten(xs), frame)):
  match frame:
    case Http.FrameMore{}:
      bad_pair(f, g, xs, closed, head)
    case Http.FrameBad{}:
      bad_pair(f, g, xs, closed, head)
    case Http.FrameDone{Http.Res{+status, +fields, body}}:
      picked(Http.frame.interim(status), f, g, xs, closed, head, k, status, fields, s, limit, fits, size, ef, eg, cap, again, wait)

def at(+s: String, +m: Maybe<&2, U32>, e: {Search.found(s) == m : Maybe<&2, U32>}) ->
    {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), m) : Bytes.Bytes & Maybe<&2, U32>}:
  %e : {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), _) : Bytes.Bytes & Maybe<&2, U32>}
  Search.pair(s)

def wait_head(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32, +s: String, +limit: Nat,
    +size: Input.TextBound(s ++ Reads.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), count: Scan.InterimCount(k), gr: Scan.Room(1n+g, k),
    +hit: {Search.found(s) == None{} : Maybe<&2, U32>}, wait: Wait(xs, closed, head, limit)) ->
    Claim(1n+f, 1n+g, xs, closed, head, k, s):
  -st = Scan.fresh(head, k, s)
  -full = Scan.fresh(head, k, s ++ Reads.flatten(xs))
  -pending : Http.Hs = Http.HsWait{Input.pack(s), k}
  %Equal.sym(Http.Hs, Http.hs.step(head, st), pending, Scan.miss(head, k, s, at(s, None{}, hit))) :
    {Seen(f, xs, closed, head, _) == Seen(1n+g, Nil{}, closed, head, full) : Http.Frame}
  %Equal.sym(Http.Hs, Http.hs.scan(f, head, pending), pending, Scan.pending(f, head, Input.pack(s), k)) :
    {Len.observe(xs, closed, head, Http.rv.head(_)) == Seen(1n+g, Nil{}, closed, head, full) : Http.Frame}
  wait(s, k, 1n+g, count, gr, size,
    Equal.trans(Maybe<&2, Nat>, Model.seek(Packed.mask(s), Http.head.blank(), 0n), Model.position(Search.found(s)), None{},
      Equal.sym(Maybe<&2, Nat>, Model.position(Search.found(s)), Model.seek(Packed.mask(s), Http.head.blank(), 0n),
        Search.seek(s, limit, Input.prefix_bound(s, Reads.flatten(xs), limit, size), fits, room)),
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Nat>, Model.position, Search.found(s), None{}, hit)))

def step(m: Maybe<&2, U32>, +f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32, +s: String,
    +limit: Nat, +size: Input.TextBound(s ++ Reads.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), count: Scan.InterimCount(k), fr: Scan.Room(1n+f, k), gr: Scan.Room(1n+g, k),
    +cap: Head.Bounded(Http.fetch.max.bytes(), limit), hit: {Search.found(s) == m : Maybe<&2, U32>},
    again: Again(f, g, xs, closed, head, limit), wait: Wait(xs, closed, head, limit)) ->
    Claim(1n+f, 1n+g, xs, closed, head, k, s):
  match m:
    case None{}:
      wait_head(f, g, xs, closed, head, k, s, limit, size, fits, room, count, gr, hit, wait)
    case Some{+i}:
      -left = Scan.fresh(head, k, s)
      -right = Scan.fresh(head, k, s ++ Reads.flatten(xs))
      +tail = Cut.Tail(s, i)
      -a = Scan.accepted(head, k, tail, Scan.parse(s, i))
      -b = Scan.accepted(head, k, tail ++ Reads.flatten(xs), Scan.parse(s, i))
      after_step(f, g, xs, closed, head, left, right, a, b,
        Scan.cut(s, Reads.flatten(xs), i, head, k, limit, size, fits, room, at(s, Some{i}, hit)),
        parsed(Scan.parse(s, i), f, g, xs, closed, head, k, tail, limit, fits,
          Cut.tail_bound(s, Reads.flatten(xs), i, limit, size, fits), fr, gr, cap, again, wait))

def scans(+f: Nat, +g: Nat, +xs: List<&2, String>, +closed: Bool, +head: Bool, +k: U32, +s: String, +limit: Nat,
    +size: Input.TextBound(s ++ Reads.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +count: Scan.InterimCount(k), fr: Scan.Room(f, k), gr: Scan.Room(g, k),
    +cap: Head.Bounded(Http.fetch.max.bytes(), limit), wait: Wait(xs, closed, head, limit)) -> Claim(f, g, xs, closed, head, k, s):
  match f g:
    case 0n _:
      Empty.absurd(Claim(0n, g, xs, closed, head, k, s), Scan.no_zero(k, count, fr))
    case 1n+a 0n:
      Empty.absurd(Claim(1n+a, 0n, xs, closed, head, k, s), Scan.no_zero(k, count, gr))
    case 1n+a 1n+b:
      step(Search.found(s), a, b, xs, closed, head, k, s, limit, size, fits, room, count, fr, gr, cap, {==},
        kk => tail => c => fa => fb => bound => w => scans(a, b, xs, closed, head, kk, tail, limit, bound, fits, room, c, fa, fb, cap, w),
        wait)

def wait_empty(+g: Nat, +closed: Bool, +head: Bool, +s: String, +k: U32, +limit: Nat,
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    ct: Scan.InterimCount(k), gr: Scan.Room(g, k), sz: Input.TextBound(s ++ "", limit),
    h: {Model.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Len.observe(Nil{}, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) ==
      Seen(g, Nil{}, closed, head, Scan.fresh(head, k, s ++ "")) : Http.Frame}:
  match g:
    case 0n:
      Empty.absurd({Len.observe(Nil{}, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) ==
        Seen(0n, Nil{}, closed, head, Scan.fresh(head, k, s ++ "")) : Http.Frame}, Scan.no_zero(k, ct, gr))
    case 1n+f:
      -pending : Http.Hs = Http.HsWait{Input.pack(s), k}
      %Equal.sym(String, s ++ "", s, Text.append_nil(s)) :
        {Len.observe(Nil{}, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) ==
          Seen(1n+f, Nil{}, closed, head, Scan.fresh(head, k, _)) : Http.Frame}
      %Equal.sym(Http.Hs, Http.hs.step(head, Scan.fresh(head, k, s)), pending,
        Scan.miss(head, k, s, Driver.miss_text(s, limit, Input.prefix_bound(s, "", limit, sz), fits, room, h))) :
        {Len.observe(Nil{}, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) == Seen(f, Nil{}, closed, head, _) : Http.Frame}
      Equal.cong(Http.Hs, Http.Frame, hs => Len.observe(Nil{}, closed, head, Http.rv.head(hs)), pending, Http.hs.scan(f, head, pending),
        Equal.sym(Http.Hs, Http.hs.scan(f, head, pending), pending, Scan.pending(f, head, Input.pack(s), k)))

def joined_size(+s: String, +x: String, +xs: List<&2, String>, +limit: Nat,
    bound: Input.TextBound(s ++ Reads.flatten(Con{x, xs}), limit)) ->
    Input.TextBound((s ++ x) ++ Reads.flatten(xs), limit):
  %Equal.sym(String, (s ++ x) ++ Reads.flatten(xs), s ++ (x ++ Reads.flatten(xs)), Packed.append_assoc(s, x, Reads.flatten(xs))) :
    Input.TextBound(_, limit)
  bound

def wait_cons(+x: String, +xs: List<&2, String>, +closed: Bool, +head: Bool, +s: String, +k: U32, +g: Nat, +limit: Nat,
    +size: Input.TextBound((s ++ x) ++ Reads.flatten(xs), limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Model.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>},
    next: Claim(10n, g, xs, closed, head, k, s ++ x)) ->
    {Len.observe(Con{x, xs}, closed, head, Http.RtMore{Http.RvHead{Input.pack(s), k}}) ==
      Seen(g, Nil{}, closed, head, Scan.fresh(head, k, s ++ Reads.flatten(Con{x, xs}))) : Http.Frame}:
  %Equal.sym(Http.Rt, Http.rv.step(False{}, head, Http.RvHead{Input.pack(s), k}, Bytes.from_string(x)),
      Http.rv.head(Http.hs.scan(10n, head, Scan.fresh(head, k, s ++ x))),
      Scan.resume(s, x, head, k, limit, Input.prefix_bound(s ++ x, Reads.flatten(xs), limit, size), fits, room, miss)) :
    {Len.observe(xs, closed, head, _) == Seen(g, Nil{}, closed, head, Scan.fresh(head, k, s ++ Reads.flatten(Con{x, xs}))) : Http.Frame}
  %Packed.append_assoc(s, x, Reads.flatten(xs)) :
    {Seen(10n, xs, closed, head, Scan.fresh(head, k, s ++ x)) ==
      Seen(g, Nil{}, closed, head, Scan.fresh(head, k, _)) : Http.Frame}
  next

def go(+xs: List<&2, String>, +f: Nat, +g: Nat, +closed: Bool, +head: Bool, +k: U32, +s: String, +limit: Nat,
    +size: Input.TextBound(s ++ Reads.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), count: Scan.InterimCount(k), fr: Scan.Room(f, k), gr: Scan.Room(g, k),
    +cap: Head.Bounded(Http.fetch.max.bytes(), limit)) -> Claim(f, g, xs, closed, head, k, s):
  match xs:
    case Nil{}:
      scans(f, g, Nil{}, closed, head, k, s, limit, size, fits, room, count, fr, gr, cap,
        ss => kk => gg => ct => rg => b => no => wait_empty(gg, closed, head, ss, kk, limit, fits, room, ct, rg, b, no))
    case Con{+x, +rest}:
      scans(f, g, Con{x, rest}, closed, head, k, s, limit, size, fits, room, count, fr, gr, cap,
        +ss => +kk => +gg => ct => rg => b => no => (
          +bound = joined_size(ss, x, rest, limit, b)
          wait_cons(x, rest, closed, head, ss, kk, gg, limit, bound, fits, room, no,
            go(rest, 10n, gg, closed, head, kk, ss ++ x, limit, bound, fits, room, ct, Scan.reset_room(kk), rg, cap))))

def start(+xs: List<&2, String>, +closed: Bool, +head: Bool) ->
    {Http.res.frame(xs, closed, head) == Seen(10n, xs, closed, head, Scan.fresh(head, 0, "")) : Http.Frame}:
  {==}

def one(+s: String, +closed: Bool, +head: Bool, +limit: Nat, +size: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.res.frame(Con{s, Nil{}}, closed, head) == Seen(10n, Nil{}, closed, head, Scan.fresh(head, 0, s)) : Http.Frame}:
  -a = Http.rv.step(False{}, head, Http.rv.start(), Bytes.from_string(s))
  -b = Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.from_string(s), 0, 0}))
  %Equal.sym(Http.Rt, a, b, Driver.response_start(s, head, limit, size, fits)) :
    {Len.observe(Nil{}, closed, head, _) == Seen(10n, Nil{}, closed, head, Scan.fresh(head, 0, s)) : Http.Frame}
  %Input.from_pack(s) :
    {Len.observe(Nil{}, closed, head, Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{Bytes.from_string(s), 0, 0}))) ==
      Len.observe(Nil{}, closed, head, Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{_, 0, 0}))) : Http.Frame}
  {==}

def collapse(+xs: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat,
    +bound: Input.TextBound(Reads.flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), cap: Head.Bounded(Http.fetch.max.bytes(), limit)) ->
    {Http.res.frame(xs, closed, head) == Http.res.frame(Con{Reads.flatten(xs), Nil{}}, closed, head) : Http.Frame}:
  +wire = Reads.flatten(xs)
  %Equal.sym(Http.Frame, Http.res.frame(xs, closed, head), Seen(10n, xs, closed, head, Scan.fresh(head, 0, "")), start(xs, closed, head)) :
    {_ == Http.res.frame(Con{wire, Nil{}}, closed, head) : Http.Frame}
  %Equal.sym(Http.Frame, Http.res.frame(Con{wire, Nil{}}, closed, head), Seen(10n, Nil{}, closed, head, Scan.fresh(head, 0, wire)),
    one(wire, closed, head, limit, bound, fits)) :
    {Seen(10n, xs, closed, head, Scan.fresh(head, 0, "")) == _ : Http.Frame}
  go(xs, 10n, 10n, closed, head, 0, "", limit, bound, fits, room, {==}, Scan.reset_room(0), Scan.reset_room(0), cap)
