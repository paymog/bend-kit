import Base
import ./tar.bend as Tar
import ./LAWS.bend as Laws
import ./header-proof.bend as Header
import ./header-source-proof.bend as H
import ./cursor-source-proof.bend as C
import ./pax-source-proof.bend as Pax
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def archive(+n: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, t)}

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, MBool.true_ne_false()(Equal.sym(Bool, False{}, True{}, h)))

def and.yes(+a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def le.step(+a: U32, +b: U32, +c: U32, ab: {U32.is_le(a, b) == True{} : Bool}, bc: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  %Lemmas.u32_le_nat_sym(a, c) : {_ == True{} : Bool}
  MNat.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    (%Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}; ab),
    (%Lemmas.u32_is_le_nat(b, c) : {_ == True{} : Bool}; bc))

def available(+len: U32, +big: U32, +small: U32, h: {U32.is_le(small, big) == True{} : Bool}, hb: {U32.is_le(big, len) == True{} : Bool}, hs: {U32.is_le(small, len) == True{} : Bool}) ->
  {U32.is_le(U32.sub(len, big), U32.sub(len, small)) == True{} : Bool}:
  +l = U32.to_nat(len)
  +b = U32.to_nat(big)
  +s = U32.to_nat(small)
  +bn : MNat.le(b, l) = (%Lemmas.u32_is_le_nat(big, len) : {_ == True{} : Bool}; hb)
  +sn : MNat.le(s, l) = (%Lemmas.u32_is_le_nat(small, len) : {_ == True{} : Bool}; hs)
  +sb : MNat.le(s, b) = (%Lemmas.u32_is_le_nat(small, big) : {_ == True{} : Bool}; h)
  %Lemmas.u32_le_nat_sym(U32.sub(len, big), U32.sub(len, small)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, big)), Nat.sub(l, b), Lemmas.u32_sub_nat(len, big, bn)) : MNat.le(_, U32.to_nat(U32.sub(len, small)))
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, small)), Nat.sub(l, s), Lemmas.u32_sub_nat(len, small, sn)) : MNat.le(Nat.sub(l, b), _)
  MNat.sub_le_sub_left(s, b, sb, l)

def fits.smaller(+len: U32, +p: U32, +big: U32, +small: U32, +h: {U32.is_le(small, big) == True{} : Bool},
  +fit: {Bytes.fits(len, p, big) == True{} : Bool}) -> {Bytes.fits(len, p, small) == True{} : Bool}:
  +hb = and.l(U32.is_le(big, len), U32.is_le(p, U32.sub(len, big)), fit)
  +hp = and.r(U32.is_le(big, len), U32.is_le(p, U32.sub(len, big)), fit)
  +hs = le.step(small, big, len, h, hb)
  and.yes(U32.is_le(small, len), U32.is_le(p, U32.sub(len, small)), hs,
    le.step(p, U32.sub(len, big), U32.sub(len, small), hp, available(len, big, small, h, hb, hs)))

def Reversed(-es: List<&1, Tar.Entry>, -acc: List<&1, Tar.Entry>, +n: U32, +t: Tree.Tree<U32>) -> Type:
  &out: List<&1, Tar.Entry> -> {out == List.reverse.go(&1, Tar.Entry, es, acc) : List<&1, Tar.Entry>} & Laws.PayloadsFit(out, archive(n, t))

def reverse(es: List<&1, Tar.Entry>, acc: List<&1, Tar.Entry>, +n: U32, +t: Tree.Tree<U32>, h: Laws.PayloadsFit(es, archive(n, t)), a: Laws.PayloadsFit(acc, archive(n, t))) ->
  Reversed(es, acc, n, t):
  match es:
    case Nil{}:
      (acc, ({==}, a))
    case Tar.Dir{name} <> rest:
      reverse(rest, Tar.Dir{name} <> acc, n, t, h, a)
    case Tar.File{name, data} <> rest:
      match h:
        case Tuple{pos, Tuple{fit, Tuple{src, more}}}:
          reverse(rest, Tar.File{name, data} <> acc, n, t, more, (pos, fit, src, a))

def State(st: Tar.St, +n: U32, +t: Tree.Tree<U32>) -> Type:
  match st:
    case Tar.SFail{}:
      Unit
    case Tar.SHead{pax, es}:
      Laws.PayloadsFit(es, archive(n, t))
    case Tar.SOk{es}:
      Laws.PayloadsFit(es, archive(n, t))

def Part(+n: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & Tar.St) -> Type:
  &p: U32 -> &s: U32 -> &e: U32 -> &st: Tar.St -> {r == (C.cursor(n, t, p, s, e), st) : Bytes.Cursor & Tar.St} & State(st, n, t)

def Outer(+n: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & Tar.St) -> Type:
  &p: U32 -> &s: U32 -> &st: Tar.St -> {r == (C.cursor(n, t, p, s, n), st) : Bytes.Cursor & Tar.St} & State(st, n, t)

def copy.payload(+n: U32, +t: Tree.Tree<U32>, +p: U32, +size: U32) ->
  {Laws.payload(archive(n, t), p, size) == Bytes.Bytes{size, Tree.reify(U32, Packed.copy(size, t, Packed.alloc(size), p, 0))} : Bytes.Bytes}:
  +alloc = Packed.alloc(size)
  %Hub.alloc.model(size) : {Pair.snd(Bytes.Bytes, Bytes.Bytes, Bytes.slice.fin(n, size, Bytes.copy(size, Tree.reify(U32, t), _, p, 0))) == Bytes.Bytes{size, Tree.reify(U32, Packed.copy(size, t, alloc, p, 0))} : Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(size, Tree.reify(U32, t), Tree.reify(U32, alloc), p, 0),
    (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(size, t, alloc, p, 0))), Hub.copy_bridge(size, t, alloc, p, 0)) :
    {Pair.snd(Bytes.Bytes, Bytes.Bytes, Bytes.slice.fin(n, size, _)) == Bytes.Bytes{size, Tree.reify(U32, Packed.copy(size, t, alloc, p, 0))} : Bytes.Bytes}
  {==}

def file(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +size: U32, name: Bytes.Bytes, acc: List<&1, Tar.Entry>,
  fit: {Bytes.fits(n, p, size) == True{} : Bool}, h: Laws.PayloadsFit(acc, archive(n, t))) ->
  Part(n, t, Tar.file.name(size, acc, (C.cursor(n, t, p, s, e), name))):
  +alloc = Packed.alloc(size)
  +o = Packed.copy(size, t, alloc, p, 0)
  %Hub.alloc.model(size) : Part(n, t, Tar.file.data(n, p, s, e, size, name, acc, Bytes.copy(size, Tree.reify(U32, t), _, p, 0)))
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(size, Tree.reify(U32, t), Tree.reify(U32, alloc), p, 0),
    (Tree.reify(U32, t), Tree.reify(U32, o)), Hub.copy_bridge(size, t, alloc, p, 0)) :
    Part(n, t, Tar.file.data(n, p, s, e, size, name, acc, _))
  (p, s, e, Tar.SHead{Tar.Pax{None{}, None{}}, Tar.File{name, Bytes.Bytes{size, Tree.reify(U32, o)}} <> acc},
    ({==}, (p, fit, Equal.sym(Bytes.Bytes, Laws.payload(archive(n, t), p, size), Bytes.Bytes{size, Tree.reify(U32, o)}, copy.payload(n, t, p, size)), h)))

def named(is_file: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +size: U32, -path: Maybe<&1, Bytes.Bytes>,
  -psize: Maybe<&2, U32>, acc: List<&1, Tar.Entry>, fit: {Bytes.fits(n, p, size) == True{} : Bool}, h: Laws.PayloadsFit(acc, archive(n, t)),
  nm: H.Name(t, Tar.name.of(path, Tree.reify(U32, t), U32.sub(p, 512)))) ->
  Part(n, t, Tar.step.kind(Bool.pick(Tar.EntryKind, is_file, Tar.Regular{}, Tar.Directory{}), C.cursor(n, t, p, s, e), size, Tar.Pax{path, psize}, acc)):
  match is_file nm:
    case True{} Tuple{name, eq}:
      %Equal.sym(Array<U32> & Bytes.Bytes, Tar.name.of(path, Tree.reify(U32, t), U32.sub(p, 512)), (Tree.reify(U32, t), name), eq) :
        Part(n, t, Tar.file.name(size, acc, Tar.entry.named(n, p, s, e, _)))
      file(n, t, p, s, e, size, name, acc, fit, h)
    case False{} Tuple{name, eq}:
      %Equal.sym(Array<U32> & Bytes.Bytes, Tar.name.of(path, Tree.reify(U32, t), U32.sub(p, 512)), (Tree.reify(U32, t), name), eq) :
        Part(n, t, Tar.dir.name(acc, Tar.entry.named(n, p, s, e, _)))
      (p, s, e, Tar.SHead{Tar.Pax{None{}, None{}}, Tar.Dir{name} <> acc}, ({==}, h))

def local.pax(+n: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & Maybe<&1, Tar.Pax>, acc: List<&1, Tar.Entry>, h: Laws.PayloadsFit(acc, archive(n, t)),
  result: C.Keep(Maybe<&1, Tar.Pax>, n, t, r)) -> Part(n, t, Tar.step.pax(acc, r)):
  match result:
    case Tuple{+p, Tuple{+s, Tuple{+e, Tuple{None{}, eq}}}}:
      %Equal.sym(Bytes.Cursor & Maybe<&1, Tar.Pax>, r, (C.cursor(n, t, p, s, e), None{}), eq) : Part(n, t, Tar.step.pax(acc, _))
      (p, s, e, Tar.SFail{}, ({==}, Unit{}))
    case Tuple{+p, Tuple{+s, Tuple{+e, Tuple{Some{pax}, eq}}}}:
      %Equal.sym(Bytes.Cursor & Maybe<&1, Tar.Pax>, r, (C.cursor(n, t, p, s, e), Some{pax}), eq) : Part(n, t, Tar.step.pax(acc, _))
      (p, s, e, Tar.SHead{pax, acc}, ({==}, h))

def entry(kind: Tar.EntryKind, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +size: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>,
  fit: {Bytes.fits(n, p, size) == True{} : Bool}, h: Laws.PayloadsFit(acc, archive(n, t))) ->
  Part(n, t, Tar.step.kind(kind, C.cursor(n, t, p, s, e), size, pax, acc)):
  match kind pax:
    case Tar.Regular{} Tar.Pax{path, psize}:
      named(True{}, n, t, p, s, e, size, path, psize, acc, fit, h, H.name(U32.sub(p, 512), t, path))
    case Tar.Directory{} Tar.Pax{path, psize}:
      named(False{}, n, t, p, s, e, size, path, psize, acc, fit, h, H.name(U32.sub(p, 512), t, path))
    case Tar.LocalPax{} _:
      local.pax(n, t, Tar.pr.parse(C.cursor(n, t, p, s, e), pax), acc, h, Pax.parse(n, t, p, s, e, pax))
    case Tar.GlobalPax{} _:
      (p, s, e, Tar.SHead{pax, acc}, ({==}, h))
    case Tar.Unsupported{} _:
      (p, s, e, Tar.SFail{}, ({==}, Unit{}))

def padded(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +resume: U32, +start: U32, +p: U32, +s: U32, +e: U32, st: Tar.St,
  h: State(st, n, t)) -> Outer(n, t, Tar.frame.padded(Bytes.CursorLimit{resume, start, n}, st, (C.cursor(n, t, p, s, e), ok))):
  match ok:
    case True{}:
      (resume, start, st, ({==}, h))
    case False{}:
      (resume, start, Tar.SFail{}, ({==}, Unit{}))

def padding(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +k: U32, +pd: U32, +res: U32, +start: U32,
  st: Tar.St, h: State(st, n, t)) ->
  Outer(n, t, Tar.frame.padded(Bytes.CursorLimit{res, start, n}, st, Bytes.Cursor.seek.if(ok, C.cursor(n, t, i, j, k), U32.add(i, pd)))):
  match ok:
    case True{}:
      padded(True{}, n, t, res, start, U32.add(i, pd), j, k, st, h)
    case False{}:
      padded(False{}, n, t, res, start, i, j, k, st, h)

def frame(+n: U32, +t: Tree.Tree<U32>, +res: U32, +start: U32, +i: U32, +j: U32, +k: U32, +pd: U32,
  -r: Bytes.Cursor & Tar.St, h: Part(n, t, r)) ->
  Outer(n, t, Tar.frame.body(Bytes.CursorLimit{i, j, k}, Bytes.CursorLimit{res, start, n}, pd, r)):
  match h:
    case Tuple{p, Tuple{s, Tuple{e, Tuple{st, Tuple{eq, state}}}}}:
      %Equal.sym(Bytes.Cursor & Tar.St, r, (C.cursor(n, t, p, s, e), st), eq) : Outer(n, t, Tar.frame.body(Bytes.CursorLimit{i, j, k}, Bytes.CursorLimit{res, start, n}, pd, _))
      padding(Bytes.Cursor.fits(n, i, j, k, pd), n, t, i, j, k, pd, res, start, st, state)

def payload(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +res: U32, +start: U32, +pd: U32,
  +kind: U32, +size: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, h: Laws.PayloadsFit(acc, archive(n, t)),
  fit: {Bytes.fits(n, p, size) == True{} : Bool}) ->
  Outer(n, t, Tar.frame.payload(kind, size, pd, Bytes.CursorLimit{res, start, n}, pax, acc, Bytes.Cursor.region.if(ok, C.cursor(n, t, p, p, res), size))):
  match ok:
    case False{}:
      (res, start, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      +end = U32.add(p, size)
      frame(n, t, res, start, end, p, res, pd, Tar.step.type(kind, C.cursor(n, t, p, p, end), size, pax, acc),
        entry(Tar.entry.kind(kind), n, t, p, p, end, size, pax, acc, fit, h))

def region(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +start: U32, +kind: U32, +size: U32, +pd: U32,
  pax: Tar.Pax, acc: List<&1, Tar.Entry>, +eq: {ok == Bytes.Cursor.fits(n, p, start, n, pd) : Bool},
  +le: {U32.is_le(size, pd) == True{} : Bool}, h: Laws.PayloadsFit(acc, archive(n, t))) ->
  Outer(n, t, Tar.frame.region(kind, size, pd, pax, acc, Bytes.Cursor.region(C.cursor(n, t, p, start, n), pd))):
  match ok:
    case False{}:
      %eq : Outer(n, t, Tar.frame.region(kind, size, pd, pax, acc, Bytes.Cursor.region.if(_, C.cursor(n, t, p, start, n), pd)))
      (p, start, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      +res = U32.add(p, pd)
      %eq : Outer(n, t, Tar.frame.region(kind, size, pd, pax, acc, Bytes.Cursor.region.if(_, C.cursor(n, t, p, start, n), pd)))
      payload(Bytes.Cursor.fits(n, p, p, res, size), n, t, p, res, start, U32.sub(pd, size), kind, size, pax, acc, h,
        fits.smaller(n, p, pd, size, le, and.r(Bool.and(U32.is_le(start, p), U32.is_le(n, n)), Bytes.fits(n, p, pd),
          Equal.sym(Bool, True{}, Bytes.Cursor.fits(n, p, start, n, pd), eq))))

def fit(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +start: U32, +kind: U32, +size: U32, +pd: U32, +has_size: Bool,
  pax: Tar.Pax, acc: List<&1, Tar.Entry>, eq: {Bool.and(has_size, U32.is_le(size, pd)) == ok : Bool},
  h: Laws.PayloadsFit(acc, archive(n, t))) ->
  Outer(n, t, Tar.step.fit(ok, kind, C.cursor(n, t, p, start, n), size, pd, pax, acc)):
  match ok:
    case False{}:
      (p, start, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      region(Bytes.Cursor.fits(n, p, start, n, pd), n, t, p, start, kind, size, pd, pax, acc, {==}, and.r(has_size, U32.is_le(size, pd), eq), h)

def good(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +start: U32, +kind: U32, +size: U32, +size_ok: Bool,
  pax: Tar.Pax, acc: List<&1, Tar.Entry>, h: Laws.PayloadsFit(acc, archive(n, t))) ->
  Outer(n, t, Tar.step.hdr(ok, kind, C.cursor(n, t, p, start, n), size, size_ok, pax, acc)):
  match ok:
    case False{}:
      (p, start, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      Tar.Pax{path, +psize} = pax
      +s = Maybe.default(&2, U32, psize, size)
      +has = Bool.or(Maybe.is_some(&2, U32, psize), size_ok)
      +pd = Tar.pad(s)
      fit(Bool.and(has, U32.is_le(s, pd)), n, t, p, start, kind, s, pd, has, Tar.Pax{path, psize}, acc, {==}, h)

def ended.reverse(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, -es: List<&1, Tar.Entry>, r: Reversed(es, Nil{}, n, t)) ->
  Outer(n, t, (C.cursor(n, t, p, s, n), Tar.SOk{List.reverse(&1, Tar.Entry, es)})):
  match r:
    case Tuple{out, Tuple{eq, h}}:
      %eq : Outer(n, t, (C.cursor(n, t, p, s, n), Tar.SOk{_}))
      (p, s, Tar.SOk{out}, ({==}, h))

def ended(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, pax: Tar.Pax, es: List<&1, Tar.Entry>, h: Laws.PayloadsFit(es, archive(n, t))) ->
  Outer(n, t, (C.cursor(n, t, p, s, n), Tar.end.of(ok, pax, es))):
  match ok pax:
    case True{} Tar.Pax{None{}, None{}}:
      ended.reverse(n, t, p, s, es, reverse(es, Nil{}, n, t, h, Unit{}))
    case True{} Tar.Pax{Some{path}, size}:
      (p, s, Tar.SFail{}, ({==}, Unit{}))
    case True{} Tar.Pax{None{}, Some{size}}:
      (p, s, Tar.SFail{}, ({==}, Unit{}))
    case False{} _:
      (p, s, Tar.SFail{}, ({==}, Unit{}))

def end.read(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, pax: Tar.Pax, es: List<&1, Tar.Entry>,
  eq: {ok == Bytes.Cursor.fits(n, p, s, n, 512) : Bool}, h: Laws.PayloadsFit(es, archive(n, t))) ->
  Outer(n, t, Tar.end.sum(pax, es, Bytes.Cursor.read(~U32, ~Tar.zero.read, C.cursor(n, t, p, s, n), 512))):
  match ok:
    case False{}:
      %eq : Outer(n, t, Tar.end.sum(pax, es, Bytes.Cursor.read.if(~U32, ~Tar.zero.read, _, C.cursor(n, t, p, s, n), 512)))
      (p, s, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      +j = U32.shrn(p, 2n)
      +sum = Header.sum(128n, t, j, 0)
      %eq : Outer(n, t, Tar.end.sum(pax, es, Bytes.Cursor.read.if(~U32, ~Tar.zero.read, _, C.cursor(n, t, p, s, n), 512)))
      %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), j), (Tree.reify(U32, t), sum), Header.sum.go(128n, t, j, 0)) :
        Outer(n, t, Tar.end.sum(pax, es, Bytes.Cursor.read.done(~U32, p, s, n, 512, Tar.zero.sum(n, _))))
      ended(U32.is_eq(sum, 0), n, t, U32.add(p, 512), s, pax, es, h)

def header.zero(zero: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +ok: Bool, +size: U32, +size_ok: Bool, +kind: U32,
  pax: Tar.Pax, es: List<&1, Tar.Entry>, h: Laws.PayloadsFit(es, archive(n, t))) ->
  Outer(n, t, Tar.step.zero(zero, ok, size, size_ok, kind, C.cursor(n, t, p, s, n), pax, es)):
  match zero:
    case True{}:
      end.read(Bytes.Cursor.fits(n, p, s, n, 512), n, t, p, s, pax, es, {==}, h)
    case False{}:
      good(ok, n, t, p, s, kind, size, size_ok, pax, es, h)

def header.got(m: Maybe<&2, Tar.Hdr>, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32,
  pax: Tar.Pax, es: List<&1, Tar.Entry>, h: Laws.PayloadsFit(es, archive(n, t))) ->
  Outer(n, t, Tar.step.read(pax, es, Bytes.Cursor.read.done(~Tar.Hdr, p, s, n, 512, (archive(n, t), m)))):
  match m:
    case None{}:
      (p, s, Tar.SFail{}, ({==}, Unit{}))
    case Some{Tar.Hdr{+sum, +ok, +size, +size_ok, +kind}}:
      header.zero(U32.is_eq(sum, 0), n, t, U32.add(p, 512), s, ok, size, size_ok, kind, pax, es, h)

def header.source(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, pax: Tar.Pax, es: List<&1, Tar.Entry>, h: Laws.PayloadsFit(es, archive(n, t)),
  read: H.Read(Tar.Hdr, n, t, Tar.hdr.read(archive(n, t), p))) ->
  Outer(n, t, Tar.step.read(pax, es, Bytes.Cursor.read.done(~Tar.Hdr, p, s, n, 512, Tar.hdr.read(archive(n, t), p)))):
  (m, eq) = read
  %Equal.sym(Bytes.Bytes & Maybe<&2, Tar.Hdr>, Tar.hdr.read(archive(n, t), p), (archive(n, t), m), eq) :
    Outer(n, t, Tar.step.read(pax, es, Bytes.Cursor.read.done(~Tar.Hdr, p, s, n, 512, _)))
  header.got(m, n, t, p, s, pax, es, h)

def step(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, pax: Tar.Pax, es: List<&1, Tar.Entry>,
  eq: {ok == Bytes.Cursor.fits(n, p, s, n, 512) : Bool}, h: Laws.PayloadsFit(es, archive(n, t))) ->
  Outer(n, t, Tar.step(C.cursor(n, t, p, s, n), pax, es)):
  match ok:
    case False{}:
      %eq : Outer(n, t, Tar.step.read(pax, es, Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, C.cursor(n, t, p, s, n), 512)))
      (p, s, Tar.SFail{}, ({==}, Unit{}))
    case True{}:
      %eq : Outer(n, t, Tar.step.read(pax, es, Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, C.cursor(n, t, p, s, n), 512)))
      header.source(n, t, p, s, pax, es, h, H.header(n, t, p))

def Output(m: Maybe<&1, List<&1, Tar.Entry>>, +n: U32, +t: Tree.Tree<U32>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{es}:
      Laws.PayloadsFit(es, archive(n, t))

def run.next(+f: Nat, +n: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & Tar.St, c: Outer(n, t, r),
  ih: @+p: U32 -> @+s: U32 -> @st: Tar.St -> State(st, n, t) -> Output(Tar.run(f, (C.cursor(n, t, p, s, n), st)), n, t)) ->
  Output(Tar.run(f, r), n, t):
  match c:
    case Tuple{p, Tuple{s, Tuple{st, Tuple{eq, h}}}}:
      %Equal.sym(Bytes.Cursor & Tar.St, r, (C.cursor(n, t, p, s, n), st), eq) : Output(Tar.run(f, _), n, t)
      ih(p, s, st, h)

def run(f: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, st: Tar.St, h: State(st, n, t)) ->
  Output(Tar.run(f, (C.cursor(n, t, p, s, n), st)), n, t):
  match f st:
    case 0n _:
      Unit{}
    case 1n+k Tar.SFail{}:
      Unit{}
    case 1n+k Tar.SOk{es}:
      h
    case 1n+ +k Tar.SHead{pax, es}:
      run.next(k, n, t, Tar.step(C.cursor(n, t, p, s, n), pax, es),
        step(Bytes.Cursor.fits(n, p, s, n, 512), n, t, p, s, pax, es, {==}, h),
        i => start => state => fits => run(k, n, t, i, start, state, fits))

def accepted.tree(+n: U32, +t: Tree.Tree<U32>, -es: List<&1, Tar.Entry>, eq: {Tar.decode(archive(n, t)) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}) ->
  Laws.PayloadsFit(es, archive(n, t)):
  %eq : Output(_, n, t)
  run(U32.to_nat(U32.add(U32.shrn(n, 9n), 2)), n, t, 0, 0, Tar.SHead{Tar.Pax{None{}, None{}}, Nil{}}, Unit{})

def accepted.snapshot(+n: U32, -a: Array<U32>, -es: List<&1, Tar.Entry>, eq: {Tar.decode(Bytes.Bytes{n, a}) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>},
  snap: Tree.Snapshot(U32, a)) -> Laws.PayloadsFit(es, Bytes.Bytes{n, a}):
  match snap:
    case Tuple{+t, Tuple{+ea, u}}:
      %ea : Laws.PayloadsFit(es, Bytes.Bytes{n, _})
      accepted.tree(n, t, es, (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, ea) : {Tar.decode(Bytes.Bytes{n, _}) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}; eq))

def accepted(b: Bytes.Bytes, -es: List<&1, Tar.Entry>, eq: {Tar.decode(b) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}) -> Laws.PayloadsFit(es, b):
  Bytes.Bytes{+n, a} = b
  accepted.snapshot(n, a, es, eq, Tree.snapshot(U32, a))
