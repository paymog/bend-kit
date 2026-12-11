# Generated from json/grow-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Json
import ../grow-proof.bend as Shared
import ../../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../../bits/array-proof.bend as Bound
import ./writer-proof.bend as Writer
import ../value-model.bend as Model
import ../../bytes/bytes.bend as LocalBytes
import ../writer-proof.bend as Writer2

def pad.bridge(m: Nat, +t: Tree.Tree<U32>, +d: Nat) -> {Json.w.pad(m, Tree.reify(U32, t), d) == Tree.reify(U32, Shared.embed(m, t, d)) : Array<U32>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %Packed.fresh_bridge(d) : {Json.w.pad(p, ANode{Tree.reify(U32, t), _}, 1n+d) == Tree.reify(U32, Shared.embed(m, t, d)) : Array<U32>}
      pad.bridge(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)

def real(o: Shared.MW) -> Json.W:
  match o:
    case Shared.MW{t, d, cap, n, w}:
      Json.W{Tree.reify(U32, t), d, cap, n, w}

def room.bridge(g: Bool, +t: Tree.Tree<U32>, +d: Nat) -> {Tree.reify(U32, Shared.mroom(g, t, d)) == Json.w.room(g, Tree.reify(U32, t), d) : Array<U32>}:
  match g:
    case True{}:
      %Packed.fresh_bridge(d) : {ANode{Tree.reify(U32, t), Tree.reify(U32, Packed.fresh(d))} == ANode{Tree.reify(U32, t), _} : Array<U32>}
      {==}
    case False{}:
      {==}

def store.bridge(full: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> {Json.w.store(full, Tree.reify(U32, t), d, cap, n, w) == real(Shared.mstore(full, t, d, cap, n, w)) : Json.W}:
  match full:
    case True{}:
      +k = U32.shrn(n, 2n)
      +g = U32.is_eq(k, cap)
      %Shared.store.set(Shared.mroom(g, t, d), Json.w.room(g, Tree.reify(U32, t), d), k, w, room.bridge(g, t, d)) :
        {Json.W{_, Bool.pick(Nat, g, 1n+d, d), Bool.pick(U32, g, U32.shl(cap), cap), U32.add(n, 1), 0} == real(Shared.mstore(True{}, t, d, cap, n, w)) : Json.W}
      {==}
    case False{}:
      {==}

def put.bridge(+o: Shared.MW, +b: U32) -> {Json.w.put(real(o), b) == real(Shared.mput(o, b)) : Json.W}:
  match o:
    case Shared.MW{+t, +d, +cap, +n, +w}:
      store.bridge(U32.is_eq(U32.and(n, 3), 3), t, d, cap, n, U32.or(U32.shrn(w, 8n), U32.shln(b, 24n)))

def done.form(+nz: Bool, +g: Bool, +t: Tree.Tree<U32>, +d: Nat, +k: U32, +sh: U32, +D: Nat, +n: U32) -> Bytes.Bytes:
  +top = Bool.pick(Nat, Bool.and(nz, g), 1n+d, d)
  Bytes.Bytes{n, Json.w.pad(Nat.sub(D, top), Bytes.flush(nz, Json.w.room(Bool.and(nz, g), Tree.reify(U32, t), d), k, sh), top)}

def done.word(+t: Tree.Tree<U32>, +d: Nat, +k: U32, +sh: U32, +q: Nat, +n: U32, h: Shared.Shape(d, t), +hl: Shared.Levels(q, d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Json.w.pad(q, Array.set(U32, Tree.reify(U32, t), k, sh), d) == Tree.reify(U32, Packed.set(Shared.embed(q, t, d), k, sh)) : Array<U32>}:
  %Packed.set_bridge(t, k, sh) : {Json.w.pad(q, _, d) == Tree.reify(U32, Packed.set(Shared.embed(q, t, d), k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, Packed.set(Shared.embed(q, t, d), k, sh), Shared.embed(q, Packed.set(t, k, sh), d), Shared.set.embed(q, t, d, k, sh, h, hl, hk)) : {Json.w.pad(q, Tree.reify(U32, Packed.set(t, k, sh)), d) == Tree.reify(U32, _) : Array<U32>}
  pad.bridge(q, Packed.set(t, k, sh), d)

def done.grow(+t: Tree.Tree<U32>, +d: Nat, +k: U32, +sh: U32, +D: Nat, +q: Nat, +n: U32, h: Shared.Shape(1n+d, Tree.Node{t, Packed.fresh(d)}), +hl: Shared.Levels(q, 1n+d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)), es: {Nat.sub(D, d) == 1n+q : Nat}) ->
  {Json.w.pad(q, Array.set(U32, Json.w.room(True{}, Tree.reify(U32, t), d), k, sh), 1n+d) == Tree.reify(U32, Packed.set(Shared.embed(Nat.sub(D, d), t, d), k, sh)) : Array<U32>}:
  +N = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
  %Shared.store.set(N, Json.w.room(True{}, Tree.reify(U32, t), d), k, sh, room.bridge(True{}, t, d)) : {Json.w.pad(q, _, 1n+d) == Tree.reify(U32, Packed.set(Shared.embed(Nat.sub(D, d), t, d), k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, Shared.embed(Nat.sub(D, d), t, d), Shared.embed(1n+q, t, d), Shared.embed.step(q, t, d, D, es)) : {Json.w.pad(q, Tree.reify(U32, Packed.set(N, k, sh)), 1n+d) == Tree.reify(U32, Packed.set(_, k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, Packed.set(Shared.embed(q, N, 1n+d), k, sh), Shared.embed(q, Packed.set(N, k, sh), 1n+d), Shared.set.embed(q, N, 1n+d, k, sh, h, hl, hk)) : {Json.w.pad(q, Tree.reify(U32, Packed.set(N, k, sh)), 1n+d) == Tree.reify(U32, _) : Array<U32>}
  pad.bridge(q, Packed.set(N, k, sh), 1n+d)

def done.of(nz: Bool, g: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +sh: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n),
  +enz: {U32.is_ne(U32.and(n, 3), 0) == nz : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == g : Bool},
  hs: Shared.Shape(d, t), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(d, D), +hn: {U32.to_nat(n) == total : Nat}, +hb: MNat.lt(U32.to_nat(n), Nat.mul(1n+Lemmas.pow2(d), 4n)),
  he: {Packed.flush(nz, Shared.embed(Nat.sub(D, d), t, d), U32.shrn(n, 2n), sh) == target : Tree.Tree<U32>}) ->
  {done.form(nz, g, t, d, U32.shrn(n, 2n), sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}:
  match nz g:
    case False{} _:
      %he : {done.form(False{}, g, t, d, U32.shrn(n, 2n), sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      Shared.bytes.of(Json.w.pad(Nat.sub(D, d), Tree.reify(U32, t), d), Tree.reify(U32, Shared.embed(Nat.sub(D, d), t, d)), n, pad.bridge(Nat.sub(D, d), t, d))
    case True{} False{}:
      +k = U32.shrn(n, 2n)
      +ep = Shared.cap.nat(cap, d, hc, Shared.depth.small(d, D, hd, dmax))
      +klt = Shared.lt.of.ne(k, cap, Lemmas.pow2(d), ep, Shared.word.le(n, Lemmas.pow2(d), hb), eg)
      %he : {done.form(True{}, False{}, t, d, k, sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      Shared.bytes.of(Json.w.pad(Nat.sub(D, d), Array.set(U32, Tree.reify(U32, t), k, sh), d), Tree.reify(U32, Packed.set(Shared.embed(Nat.sub(D, d), t, d), k, sh)), n,
        done.word(t, d, k, sh, Nat.sub(D, d), n, hs, Shared.levels.of(D, d, hd, dmax), klt))
    case True{} True{}:
      +k = U32.shrn(n, 2n)
      +P = Lemmas.pow2(d)
      +ep = Shared.cap.nat(cap, d, hc, Shared.depth.small(d, D, hd, dmax))
      +keq : {U32.to_nat(k) == P : Nat} = (%Equal.sym(U32, k, cap, Packed.u32_eq_true(k, cap, eg)) : {U32.to_nat(_) == P : Nat}; ep)
      +dlt = Shared.done.room(n, d, D, total, enz, keq, hn, room)
      +hd1 = MNat.succ_le_of_lt(d, D, dlt)
      +klt : MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)) = (%Equal.sym(Nat, U32.to_nat(k), P, keq) : MNat.lt(_, Lemmas.pow2(1n+d)); MNat.lt_of_lt_of_le(P, 1n+P, Lemmas.pow2(1n+d), MNat.lt_succ_self(P), Shared.succ.le.double(d)))
      %he : {done.form(True{}, True{}, t, d, k, sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      Shared.bytes.of(Json.w.pad(Nat.sub(D, 1n+d), Array.set(U32, Json.w.room(True{}, Tree.reify(U32, t), d), k, sh), 1n+d), Tree.reify(U32, Packed.set(Shared.embed(Nat.sub(D, d), t, d), k, sh)), n,
        done.grow(t, d, k, sh, D, Nat.sub(D, 1n+d), n, Shared.shape.node(d, t, hs), Shared.levels.of(D, 1n+d, hd1, dmax), klt, Shared.sub.step(D, d, dlt)))

def mw.done(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> {Json.w.done(real(Shared.MW{t, d, cap, n, w})) == done.form(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, U32.shrn(n, 2n), U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, U32.and(n, 3)), 3), 8))), Bytes.depth(Bytes.words(n)), n) : Bytes.Bytes}:
  {==}

def done.at(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +cnt: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +ecnt: {U32.to_nat(cnt) == total : Nat}, +edep: {Bytes.depth(Bytes.words(cnt)) == D : Nat},
  h: Shared.Inv(Shared.MW{t, d, cap, n, w}, SNil{}, target, total, D)) -> {Json.w.done(real(Shared.MW{t, d, cap, n, w})) == Bytes.Bytes{cnt, Tree.reify(U32, target)} : Bytes.Bytes}:
  match h:
    case Tuple{hs, Tuple{+hc, Tuple{+hd, Tuple{+hn, Tuple{+hb, he}}}}}:
      +sh = U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, U32.and(n, 3)), 3), 8)))
      +same : {n == cnt : U32} = Lemmas.u32_to_nat_inj(n, cnt, Equal.trans(Nat, U32.to_nat(n), total, U32.to_nat(cnt), hn, Equal.sym(Nat, U32.to_nat(cnt), total, ecnt)))
      +edn : {Bytes.depth(Bytes.words(n)) == D : Nat} = Equal.trans(Nat, Bytes.depth(Bytes.words(n)), Bytes.depth(Bytes.words(cnt)), D, Equal.cong(U32, Nat, x => Bytes.depth(Bytes.words(x)), n, cnt, same), edep)
      %same : {Json.w.done(real(Shared.MW{t, d, cap, n, w})) == Bytes.Bytes{_, Tree.reify(U32, target)} : Bytes.Bytes}
      %mw.done(t, d, cap, n, w) : {_ == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}
      %Equal.sym(Nat, Bytes.depth(Bytes.words(n)), D, edn) : {done.form(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, U32.shrn(n, 2n), sh, _, n) == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}
      done.of(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, cap, n, sh, target, total, D, room, dmax, {==}, {==}, hs, hc, hd, hn, hb, he)

def done(+o: Shared.MW, +cnt: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +ecnt: {U32.to_nat(cnt) == total : Nat}, +edep: {Bytes.depth(Bytes.words(cnt)) == D : Nat},
  h: Shared.Inv(o, SNil{}, target, total, D)) -> {Json.w.done(real(o)) == Bytes.Bytes{cnt, Tree.reify(U32, target)} : Bytes.Bytes}:
  match o:
    case Shared.MW{+t, +d, +cap, +n, +w}:
      done.at(t, d, cap, n, w, cnt, target, total, D, room, dmax, ecnt, edep, h)

def feed.bridge(+xs: List<&2, U32>, +o: Shared.MW) -> {Writer.feed(xs, real(o)) == real(Shared.mfeed(xs, o)) : Json.W}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      %Equal.sym(Json.W, Json.w.put(real(o), c), real(Shared.mput(o, c)), put.bridge(o, c)) : {Writer.feed(t, _) == real(Shared.mfeed(t, Shared.mput(o, c))) : Json.W}
      feed.bridge(t, Shared.mput(o, c))

def written.at(+xs: List<&2, U32>, +cnt: U32, +total: Nat, octets: Model.octets(xs), +ecnt: {U32.to_nat(cnt) == total : Nat}, +elen: {String.length(Model.byte.text(xs)) == total : Nat}, +fits: MNat.lt(total, Lemmas.pow2(32n)),
  cap: MNat.le(total, Nat.mul(Lemmas.pow2(LocalBytes.depth(LocalBytes.words(cnt))), 4n)) & MNat.le(LocalBytes.depth(LocalBytes.words(cnt)), 30n)) ->
  {Json.w.done(Writer.feed(xs, Json.w.new())) == Bytes.Bytes{cnt, Tree.reify(U32, Packed.from.go(Model.byte.text(xs), Packed.fresh(LocalBytes.depth(LocalBytes.words(cnt))), 0, 0))} : Bytes.Bytes}:
  match cap:
    case Tuple{+room, +dmax}:
      +S = Model.byte.text(xs)
      +D = LocalBytes.depth(LocalBytes.words(cnt))
      +o0 = {Shared.MW{Packed.fresh(0n), 0n, 1, 0, 0} : Shared.MW}
      +edep : {Bytes.depth(Bytes.words(cnt)) == D : Nat} = Equal.sym(Nat, D, Bytes.depth(Bytes.words(cnt)), Writer2.depth.same(32n, U32.is_lt(1, LocalBytes.words(cnt)), LocalBytes.words(cnt), 0n, 1))
      %Equal.sym(Json.W, Writer.feed(xs, real(o0)), real(Shared.mfeed(xs, o0)), feed.bridge(xs, o0)) : {Json.w.done(_) == Bytes.Bytes{cnt, Tree.reify(U32, Packed.from.go(S, Packed.fresh(D), 0, 0))} : Bytes.Bytes}
      done(Shared.mfeed(xs, o0), cnt, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D, room, dmax, ecnt, edep, Shared.feed.inv(xs, o0, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D, room, dmax, fits, octets, Shared.start(S, D, total, elen)))

def written(+xs: List<&2, U32>, octets: Model.octets(xs), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Json.w.done(Writer.feed(xs, Json.w.new())) == Bytes.from_string(Model.byte.text(xs)) : Bytes.Bytes}:
  +S = Model.byte.text(xs)
  +L = String.length(S)
  +cnt = LocalBytes.count(S, 0)
  +ecnt : {U32.to_nat(cnt) == L : Nat} = Packed.canonical_length(S, limit, hn, hu)
  +hn2 : MNat.lt(Nat.add(U32.to_nat(cnt), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(cnt), L, ecnt) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +fits : MNat.lt(L, Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(L, Nat.add(L, 3n), Lemmas.pow2(32n), MNat.le_add_right(L, 3n), MNat.lt_of_lt_of_le(Nat.add(L, 3n), limit, Lemmas.pow2(32n), hn, hu))
  %Writer2.canonical(S) : {Json.w.done(Writer.feed(xs, Json.w.new())) == _ : Bytes.Bytes}
  written.at(xs, cnt, L, octets, ecnt, {==}, fits, Shared.capacity(cnt, L, ecnt, Packed.alloc_capacity(cnt, limit, hn2, hu)))
