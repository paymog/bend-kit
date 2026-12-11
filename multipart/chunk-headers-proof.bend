import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ./multipart.bend as Mp
import ../lemmas/array.bend as Tree
import ./decode-all-proof.bend as Lead
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-sim-proof.bend as Sim
import ./chunk-active-proof.bend as Active
import ./chunk-budget-proof.bend as Limits
import ./step-rank-proof.bend as Rank
import ./header-extend-proof.bend as Header
import ./header-cap-extend-proof.bend as Cap
import ./chunk-advance-proof.bend as Adv
import ./parser-step-proof.bend as Step
import ./header-item-proof.bend as Meta
import ./hit-span-proof.bend as Span
import ./collect-frame-proof.bend as Empty

type Caps is Data:
  HeaderCaps{cap: U32, pending: U32, cap_value: {Mp.MAX_HEAD() == cap : U32}, pending_value: {U32.add(Mp.MAX_HEAD(), 3) == pending : U32},
    delta: {U32.to_nat(pending) == 3n+U32.to_nat(cap) : Nat}}

type Fields is Data:
  HeaderFields{name: String, filename: Maybe<&2, String>, ctype: Maybe<&2, String>}

def head_items(fields: Fields) -> List<&1, Mp.Item>:
  HeaderFields{n, f, c} = fields
  [Mp.Head{n, f, c}]

def max_caps() -> Caps:
  HeaderCaps{16384, 16387, {==}, {==}, {==}}

def cap_error() -> String:
  "multipart: header block or boundary line too long"

def seek_none(+v: Bytes.View, +d: String,
    old: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>},
    h: {Search.result(B.find(Bytes.wire(v), d)) == Search.seek(Bytes.observe(v), d, 0n) : Maybe<&2, Nat>}) ->
    {Search.seek(Bytes.observe(v), d, 0n) == None{} : Maybe<&2, Nat>}:
  %h : {_ == None{} : Maybe<&2, Nat>}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), d), (Bytes.wire(v), None{}), old) : {Search.result(_) == None{} : Maybe<&2, Nat>}
  {==}

def pause_eq(+cfg: Sim.Config, +n: U32, +t: Tree.Tree<U32>, +big: Bool, +pending: U32,
    missing: {B.find(Bytes.wire(Bytes.View{n, t}), "\r\n\r\n") == (Bytes.wire(Bytes.View{n, t}), None{}) : B.Bytes & Maybe<&2, U32>},
    lim: {U32.add(Mp.MAX_HEAD(), 3) == pending : U32}, cmp: {U32.is_lt(pending, n) == big : Bool}) ->
    {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Bytes.View{n, t}), Nil{}) ==
      Mp.wait.if(big, Mp.Heads{}, Bytes.wire(Bytes.View{n, t}), Nil{}) : Mp.Step}:
  +a : Bytes.View = Bytes.View{n, t}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(a), "\r\n\r\n"), (Bytes.wire(a), None{}), missing) :
    {Mp.heads.found(_, Nil{}) == Mp.wait.if(big, Mp.Heads{}, Bytes.wire(a), Nil{}) : Mp.Step}
  %Equal.sym(U32, U32.add(Mp.MAX_HEAD(), 3), pending, lim) :
    {Mp.wait.if(U32.is_lt(_, n), Mp.Heads{}, Bytes.wire(a), Nil{}) == Mp.wait.if(big, Mp.Heads{}, Bytes.wire(a), Nil{}) : Mp.Step}
  %Equal.sym(Bool, U32.is_lt(pending, n), big, cmp) :
    {Mp.wait.if(_, Mp.Heads{}, Bytes.wire(a), Nil{}) == Mp.wait.if(big, Mp.Heads{}, Bytes.wire(a), Nil{}) : Mp.Step}
  {==}

def over(+n: U32, +pending: U32, h: {U32.is_lt(pending, n) == True{} : Bool}) ->
    N.lt(U32.to_nat(pending), U32.to_nat(n)):
  %L.u32_is_lt_nat(pending, n) : {_ == True{} : Bool}
  h

def keep_small(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), gl: N.lt(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    wait: {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Pause{Mp.Heads{}, Bytes.wire(v), Nil{}} : Mp.Step},
    clean: Bytes.Canonical(Bytes.append(v, x))) -> Sim.Goal(cfg, 1n+f, g, Mp.Heads{}, v, x, ps):
  Sim.keep_all(cfg, f, g, Mp.Heads{}, v, x, ps, clean, Lead.bound3(Bytes.count(Bytes.append(v, x)), Sim.width_of_bound(cfg), fuel), fuel, gl, wait)

def wait_step(+cfg: Sim.Config, v: Bytes.View, +big: Bool, +pending: U32,
    missing: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>},
    lim: {U32.add(Mp.MAX_HEAD(), 3) == pending : U32}, cmp: {U32.is_lt(pending, Slice.width_of(v)) == big : Bool}) ->
    {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Mp.wait.if(big, Mp.Heads{}, Bytes.wire(v), Nil{}) : Mp.Step}:
  Bytes.View{+n, +t} = v
  pause_eq(cfg, n, t, big, pending, missing, lim, cmp)

def over_view(v: Bytes.View, +pending: U32, cmp: {U32.is_lt(pending, Slice.width_of(v)) == True{} : Bool}) ->
    N.lt(U32.to_nat(pending), Bytes.count(v)):
  Bytes.View{+n, t} = v
  over(n, pending, cmp)

def wait(big: Bool, +cfg: Sim.Config, +cap: U32, +pending: U32, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +four: N.lt(4n, Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    +missing: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>},
    val: {Mp.MAX_HEAD() == cap : U32}, +delta_w: {U32.add(Mp.MAX_HEAD(), 3) == pending : U32},
    delta_n: {U32.to_nat(pending) == 3n+U32.to_nat(cap) : Nat},
    +cmp: {U32.is_lt(pending, Slice.width_of(v)) == big : Bool}) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  match big:
    case False{}:
      +bound = Sim.width_of_bound(cfg)
      keep_small(cfg, f, 1n+g, v, x, ps, fuel, N.lt_succ_of_le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g, gl),
        wait_step(cfg, v, False{}, pending, missing, delta_w, cmp), Active.canonical_append(v, x, Bytes.facts(v, x, bound, cv, cx, room, wide)))
    case True{}:
      +bound = Sim.width_of_bound(cfg)
      +fit = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
      Sim.reject_pair(cfg, f, g, Mp.Heads{}, v, x, ps, cap_error(), wait_step(cfg, v, True{}, pending, missing, delta_w, cmp),
        Cap.over_grows(v, x, Sim.delimiter(cfg), Sim.word_width(cfg), cap, pending, Nil{}, bound, cv, fit, wide, four, val, delta_w, delta_n,
          over_view(v, pending, cmp), seek_none(v, "\r\n\r\n", missing, Find.seek(v, "\r\n\r\n", bound, cv, fit, wide, four)), room, Bytes.facts(v, x, bound, cv, cx, room, wide)))

def found_step(+cfg: Sim.Config, +v: Bytes.View, +j: U32, +big: Bool, +cap: U32,
    hit: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), Some{j}) : B.Bytes & Maybe<&2, U32>},
    val: {Mp.MAX_HEAD() == cap : U32}, cmp: {U32.is_lt(cap, j) == big : Bool}) ->
    {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Mp.heads.checked(big, Bytes.wire(v), j, Nil{}) : Mp.Step}:
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), "\r\n\r\n"), (Bytes.wire(v), Some{j}), hit) :
    {Mp.heads.found(_, Nil{}) == Mp.heads.checked(big, Bytes.wire(v), j, Nil{}) : Mp.Step}
  %Equal.sym(U32, Mp.MAX_HEAD(), cap, val) :
    {Mp.heads.checked(U32.is_lt(_, j), Bytes.wire(v), j, Nil{}) == Mp.heads.checked(big, Bytes.wire(v), j, Nil{}) : Mp.Step}
  %Equal.sym(Bool, U32.is_lt(cap, j), big, cmp) :
    {Mp.heads.checked(_, Bytes.wire(v), j, Nil{}) == Mp.heads.checked(big, Bytes.wire(v), j, Nil{}) : Mp.Step}
  {==}

def parsed(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +j: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    whole: Bytes.Facts(v, x), fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.Heads{}, v), f), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    inside: N.le(U32.to_nat(U32.add(j, 4)), Bytes.count(v)),
    linked: {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Step.heads_model(False{}, v, j, Nil{}) : Mp.Step},
    stable: Adv.Stable(cfg, Mp.Heads{}, v, x), rec: Active.Recur(cfg, f, g, x),
    h: Meta.Parsed<Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2)))>) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  match h:
    case Meta.Malformed{+e, same}:
      a : {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Bad{e} : Mp.Step} = (
        %Equal.sym(Mp.Step, Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}), Step.heads_model(False{}, v, j, Nil{}), linked) : {_ == Mp.Bad{e} : Mp.Step}
        %Equal.sym(Result<&1, &1, String, Mp.Item>, Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))), Fail{e}, same) :
          {Mp.heads.item(_, Bytes.wire(Slice.drop(v, U32.add(j, 4))), Nil{}) == Mp.Bad{e} : Mp.Step}
        {==})
      Adv.reject(cfg, f, g, Mp.Heads{}, v, x, ps, e, stable, a)
    case Meta.Opened{+n, +name, +ct, same}:
      +k = U32.add(j, 4)
      +rest = Slice.drop(v, k)
      +big = Bytes.append(v, x)
      +new = Parts.head(n, name, ct, ps)
      +bound = Sim.width_of_bound(cfg)
      a : {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
            Mp.More{Mp.Content{}, Bytes.wire(rest), [Mp.Head{n, name, ct}]} : Mp.Step} = (
        %Equal.sym(Mp.Step, Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}), Step.heads_model(False{}, v, j, Nil{}), linked) :
          {_ == Mp.More{Mp.Content{}, Bytes.wire(rest), [Mp.Head{n, name, ct}]} : Mp.Step}
        %Equal.sym(Result<&1, &1, String, Mp.Item>, Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))), Done{Mp.Head{n, name, ct}}, same) :
          {Mp.heads.item(_, Bytes.wire(rest), Nil{}) == Mp.More{Mp.Content{}, Bytes.wire(rest), [Mp.Head{n, name, ct}]} : Mp.Step}
        {==})
      Active.reduced(~Fields, ~head_items, HeaderFields{n, name, ct}, cfg, f, g, Mp.Heads{}, Mp.Content{}, v, x, k, ps, new, cv, cx, vf,
        wide, whole, fuel, fl, gl, inside, {==}, Unit{}, Empty.empty_clean(),
        Limits.slim_pending(new, Slice.drop(big, k), big, bound, Slice.size_le(big, k, 4294967295),
          Limits.slim_parts(ps, new, big, bound, N.zero_le(Parts.size(ps)), fit)),
        stable, a, Parts.head_wire(ps, n, name, ct), rec)

def hit_end(+v: Bytes.View, +j: U32, h: Span.Fits(v, j, 4)) -> N.le(U32.to_nat(U32.add(j, 4)), Bytes.count(v)):
  (span, (pos, (one, last))) = h
  last

def parsed_fits(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +j: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.Heads{}, v), f), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), inside: N.le(U32.to_nat(U32.add(j, 4)), Bytes.count(v)),
    linked: {Mp.step(Mp.Heads{}, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.heads.checked(False{}, Bytes.wire(v), j, Nil{}) : Mp.Step},
    stable: Adv.Stable(cfg, Mp.Heads{}, v, x), rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +bound = Sim.width_of_bound(cfg)
  parsed(cfg, f, g, v, x, j, ps, cv, cx, vf, wide, Bytes.facts(v, x, bound, cv, cx, room, wide), fuel, fit, fl, gl, inside,
    Equal.trans(Mp.Step, Mp.step(Mp.Heads{}, d, w, Bytes.wire(v), Nil{}), Mp.heads.checked(False{}, Bytes.wire(v), j, Nil{}),
      Step.heads_model(False{}, v, j, Nil{}), linked, Step.heads(False{}, v, j, Nil{}, bound, cv, vf, wide)), stable, rec,
    Meta.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))))

def found(big: Bool, +cfg: Sim.Config, +cap: U32, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +j: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.Heads{}, v), f), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +four: N.lt(4n, Sim.width_of_bound(cfg)),
    +hit: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), Some{j}) : B.Bytes & Maybe<&2, U32>},
    val: {Mp.MAX_HEAD() == cap : U32}, cmp: {U32.is_lt(cap, j) == big : Bool}, rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  match big:
    case True{}:
      Adv.reject(cfg, f, g, Mp.Heads{}, v, x, ps, cap_error(),
        Header.found(v, x, j, Sim.delimiter(cfg), Sim.word_width(cfg), Nil{}, Sim.width_of_bound(cfg), cv, cx, wide, four, room, hit),
        found_step(cfg, v, j, True{}, cap, hit, val, cmp))
    case False{}:
      +bound = Sim.width_of_bound(cfg)
      +vf = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
      parsed_fits(cfg, f, g, v, x, j, ps, cv, cx, vf, room, fuel, fit, fl, gl, wide,
        hit_end(v, j, Span.facts(v, "\r\n\r\n", j, 4, bound, cv, vf, wide, four, {==}, {==}, hit)),
        found_step(cfg, v, j, False{}, cap, hit, val, cmp),
        Header.found(v, x, j, Sim.delimiter(cfg), Sim.word_width(cfg), Nil{}, bound, cv, cx, wide, four, room, hit), rec)

def split(hit: Maybe<&2, U32>, +cfg: Sim.Config, +caps: Caps, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.Heads{}, v), f), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    source: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), hit) : B.Bytes & Maybe<&2, U32>},
    rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  match hit caps:
    case None{} HeaderCaps{+cap, +pending, val, lim, delta}:
      wait(U32.is_lt(pending, Slice.width_of(v)), cfg, cap, pending, f, g, v, x, ps, cv, cx, room, wide, four, fuel, gl, source, val, lim, delta, {==})
    case Some{+j} HeaderCaps{+cap, pending, val, lim, delta}:
      found(U32.is_lt(cap, j), cfg, cap, f, g, v, x, j, ps, cv, cx, room, fuel, fit, fl, gl, wide, four, source, val, {==}, rec)

def progress(+cfg: Sim.Config, +caps: Caps, +f: Nat, +g: Nat, v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cx: Bytes.Canonical(x), room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), four: N.lt(4n, Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.Heads{}, v), f), gl: N.le(Rank.rank(Mp.Heads{}, Bytes.append(v, x)), g),
    rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.Heads{}, v, x, ps):
  Bytes.View{+n, +t} = v
  +key : String = "\r\n\r\n"
  split(Hub.find_from_tree(n, t, key, 0), cfg, caps, f, g, Bytes.View{n, t}, x, ps, cv, cx, room, fuel, fit, wide, four, fl, gl, Hub.find_from_bridge(n, t, key, 0), rec)
