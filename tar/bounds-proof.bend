import Base
import ./tar.bend as Tar
import ./LAWS.bend as Laws
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def le.step(+a: U32, +b: U32, +c: U32, ab: {U32.is_le(a, b) == True{} : Bool}, bc: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  %Lemmas.u32_le_nat_sym(a, c) : {_ == True{} : Bool}
  MNat.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    (%Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}; ab),
    (%Lemmas.u32_is_le_nat(b, c) : {_ == True{} : Bool}; bc))

def Reversed(-es: List<&1, Tar.Entry>, -acc: List<&1, Tar.Entry>, +n: U32) -> Type:
  &out: List<&1, Tar.Entry> -> {out == List.reverse.go(&1, Tar.Entry, es, acc) : List<&1, Tar.Entry>} & Laws.PayloadsFit(out, n)

def reverse(es: List<&1, Tar.Entry>, acc: List<&1, Tar.Entry>, +n: U32, h: Laws.PayloadsFit(es, n), a: Laws.PayloadsFit(acc, n)) -> Reversed(es, acc, n):
  match es:
    case Nil{}:
      (acc, ({==}, a))
    case Tar.Dir{path} <> rest:
      reverse(rest, Tar.Dir{path} <> acc, n, h, a)
    case Tar.File{path, data} <> rest:
      match h:
        case Tuple{fits, more}:
          reverse(rest, Tar.File{path, data} <> acc, n, more, (fits, a))

def State(st: Tar.St, +n: U32) -> Type:
  match st:
    case Tar.SFail{}:
      Unit
    case Tar.SHead{pax, es}:
      Laws.PayloadsFit(es, n)
    case Tar.SOk{es}:
      Laws.PayloadsFit(es, n)

def scope(c: Bytes.Cursor) -> U32:
  Bytes.Cursor{b, p, s, e} = c
  e

def Guard(r: Bytes.Cursor & Tar.St, +n: U32) -> Type:
  (c, st) = r
  {scope(c) == n : U32} & State(st, n)

def Certified(-r: Bytes.Cursor & Tar.St, +n: U32) -> Type:
  &out: Bytes.Cursor & Tar.St -> {out == r : Bytes.Cursor & Tar.St} & Guard(out, n)

def Body(-r: Bytes.Cursor & Tar.St, +n: U32) -> Type:
  &out: Bytes.Cursor & Tar.St -> {out == r : Bytes.Cursor & Tar.St} & State(Pair.snd(Bytes.Cursor, Tar.St, out), n)

def file.data(+len: U32, +pos: U32, +start: U32, +end: U32, +size: U32, name: Bytes.Bytes, acc: List<&1, Tar.Entry>, r: Array<U32> & Array<U32>, +n: U32,
  size_ok: {U32.is_le(size, n) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.file.data(len, pos, start, end, size, name, acc, r), n):
  (a, o) = r
  ((Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, end}, Tar.SHead{Tar.Pax{None{}, None{}}, Tar.File{name, Bytes.Bytes{size, o}} <> acc}), ({==}, (size_ok, h)))

def file.name(+size: U32, acc: List<&1, Tar.Entry>, r: Bytes.Cursor & Bytes.Bytes, +n: U32, size_ok: {U32.is_le(size, n) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.file.name(size, acc, r), n):
  (Bytes.Cursor{Bytes.Bytes{+len, a}, +pos, +start, +end}, name) = r
  file.data(len, pos, start, end, size, name, acc, Bytes.copy(size, a, Bytes.alloc(size), pos, 0), n, size_ok, h)

def file(c: Bytes.Cursor, +size: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32, size_ok: {U32.is_le(size, n) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.entry.file(c, size, pax, acc), n):
  Tar.Pax{path, s} = pax
  file.name(size, acc, Tar.entry.name(c, path), n, size_ok, h)

def dir.name(acc: List<&1, Tar.Entry>, r: Bytes.Cursor & Bytes.Bytes, +n: U32, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.dir.name(acc, r), n):
  (c, name) = r
  ((c, Tar.SHead{Tar.Pax{None{}, None{}}, Tar.Dir{name} <> acc}), ({==}, h))

def dir(c: Bytes.Cursor, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.entry.dir(c, pax, acc), n):
  Tar.Pax{path, s} = pax
  dir.name(acc, Tar.entry.name(c, path), n, h)

def local.pax(acc: List<&1, Tar.Entry>, r: Bytes.Cursor & Maybe<&1, Tar.Pax>, +n: U32, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.step.pax(acc, r), n):
  (c, m) = r
  match m:
    case Some{pax}:
      ((c, Tar.SHead{pax, acc}), ({==}, h))
    case None{}:
      ((c, Tar.SFail{}), ({==}, Unit{}))

def body(kind: Tar.EntryKind, c: Bytes.Cursor, +size: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32, size_ok: {U32.is_le(size, n) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) -> Body(Tar.step.kind(kind, c, size, pax, acc), n):
  match kind:
    case Tar.Regular{}:
      file(c, size, pax, acc, n, size_ok, h)
    case Tar.Directory{}:
      dir(c, pax, acc, n, h)
    case Tar.LocalPax{}:
      local.pax(acc, Tar.pr.parse(c, pax), n, h)
    case Tar.GlobalPax{}:
      ((c, Tar.SHead{pax, acc}), ({==}, h))
    case Tar.Unsupported{}:
      ((c, Tar.SFail{}), ({==}, Unit{}))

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
      Empty.absurd({b == True{} : Bool}, BoolProof.true_ne_false()(Equal.sym(Bool, False{}, True{}, h)))

def region.bound(+len: U32, +pos: U32, +start: U32, +end: U32, +n: U32,
  h: {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}) -> {U32.is_le(n, end) == True{} : Bool}:
  and.l(U32.is_le(n, end), U32.is_le(pos, U32.sub(end, n)),
    and.r(Bool.and(U32.is_le(start, pos), U32.is_le(end, len)), Bytes.fits(end, pos, n), h))

def rejected(c: Bytes.Cursor, +n: U32, e: {scope(c) == n : U32}) -> Certified((c, Tar.SFail{}), n):
  ((c, Tar.SFail{}), ({==}, (e, Unit{})))

def padded(r: Bytes.Cursor & Bool, +resume: U32, +start: U32, st: Tar.St, +n: U32, h: State(st, n)) ->
  Certified(Tar.frame.padded(Bytes.CursorLimit{resume, start, n}, st, r), n):
  (Bytes.Cursor{b, p, s, e}, ok) = r
  match ok:
    case True{}:
      ((Bytes.Cursor{b, resume, start, n}, st), ({==}, ({==}, h)))
    case False{}:
      ((Bytes.Cursor{b, resume, start, n}, Tar.SFail{}), ({==}, ({==}, Unit{})))

def frame.after(+resume: U32, +start: U32, +padding: U32, inner: Bytes.CursorLimit, r: Bytes.Cursor & Tar.St, +n: U32,
  h: State(Pair.snd(Bytes.Cursor, Tar.St, r), n)) ->
  Certified(Tar.frame.body(inner, Bytes.CursorLimit{resume, start, n}, padding, r), n):
  (c, st) = r
  padded(Bytes.Cursor.skip(Bytes.Cursor.leave(c, inner), padding), resume, start, st, n, h)

def frame.body(+resume: U32, +start: U32, +padding: U32, inner: Bytes.CursorLimit, -r: Bytes.Cursor & Tar.St, +n: U32, b: Body(r, n)) ->
  Certified(Tar.frame.body(inner, Bytes.CursorLimit{resume, start, n}, padding, r), n):
  match b:
    case Tuple{actual, Tuple{e, h}}:
      %e : Certified(Tar.frame.body(inner, Bytes.CursorLimit{resume, start, n}, padding, _), n)
      frame.after(resume, start, padding, inner, actual, n, h)

def leave.fail(c: Bytes.Cursor, +resume: U32, +start: U32, +n: U32) ->
  Certified((Bytes.Cursor.leave(c, Bytes.CursorLimit{resume, start, n}), Tar.SFail{}), n):
  Bytes.Cursor{b, p, s, e} = c
  rejected(Bytes.Cursor{b, resume, start, n}, n, {==})

def payload(r: Bytes.Cursor & Maybe<&1, Bytes.CursorLimit>, +t: U32, +size: U32, +padding: U32, +resume: U32, +start: U32,
  pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32, hs: {U32.is_le(size, n) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.frame.payload(t, size, padding, Bytes.CursorLimit{resume, start, n}, pax, acc, r), n):
  (c, m) = r
  match m:
    case Some{inner}:
      frame.body(resume, start, padding, inner, Tar.step.type(t, c, size, pax, acc), n, body(Tar.entry.kind(t), c, size, pax, acc, n, hs, h))
    case None{}:
      leave.fail(c, resume, start, n)

def region(ok: Bool, +len: U32, +pos: U32, +start: U32, +n: U32, a: Array<U32>, +t: U32, +size: U32, +pd: U32,
  pax: Tar.Pax, acc: List<&1, Tar.Entry>, +e: {ok == Bytes.Cursor.fits(len, pos, start, n, pd) : Bool},
  hs: {U32.is_le(size, pd) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.frame.region(t, size, pd, pax, acc, Bytes.Cursor.region(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, pd)), n):
  match ok:
    case True{}:
      +j = U32.add(pos, pd)
      %e : Certified(Tar.frame.region(t, size, pd, pax, acc, Bytes.Cursor.region.if(_, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, pd)), n)
      payload(Bytes.Cursor.region(Bytes.Cursor{Bytes.Bytes{len, a}, pos, pos, j}, size), t, size, U32.sub(pd, size), j, start, pax, acc, n,
        le.step(size, pd, n, hs, region.bound(len, pos, start, n, pd, Equal.sym(Bool, True{}, Bytes.Cursor.fits(len, pos, start, n, pd), e))), h)
    case False{}:
      %e : Certified(Tar.frame.region(t, size, pd, pax, acc, Bytes.Cursor.region.if(_, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, pd)), n)
      rejected(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, n, {==})

def framed(c: Bytes.Cursor, +t: U32, +size: U32, +pd: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32,
  ec: {scope(c) == n : U32}, hs: {U32.is_le(size, pd) == True{} : Bool}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.frame.region(t, size, pd, pax, acc, Bytes.Cursor.region(c, pd)), n):
  Bytes.Cursor{Bytes.Bytes{+len, a}, +pos, +start, +end} = c
  %Equal.sym(U32, end, n, ec) :
    Certified(Tar.frame.region(t, size, pd, pax, acc, Bytes.Cursor.region(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, _}, pd)), n)
  region(Bytes.Cursor.fits(len, pos, start, n, pd), len, pos, start, n, a, t, size, pd, pax, acc, {==}, hs, h)

def fit(ok: Bool, +size_ok: Bool, +t: U32, c: Bytes.Cursor, +size: U32, +pd: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32,
  e: {Bool.and(size_ok, U32.is_le(size, pd)) == ok : Bool}, ec: {scope(c) == n : U32}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step.fit(ok, t, c, size, pd, pax, acc), n):
  match ok:
    case True{}:
      framed(c, t, size, pd, pax, acc, n, ec, and.r(size_ok, U32.is_le(size, pd), e), h)
    case False{}:
      rejected(c, n, ec)

def header.good(ok: Bool, +t: U32, c: Bytes.Cursor, +size: U32, +size_ok: Bool, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32,
  ec: {scope(c) == n : U32}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step.hdr(ok, t, c, size, size_ok, pax, acc), n):
  match ok:
    case False{}:
      rejected(c, n, ec)
    case True{}:
      Tar.Pax{path, +psize} = pax
      +s = Maybe.default(&2, U32, psize, size)
      +ok = Bool.or(Maybe.is_some(&2, U32, psize), size_ok)
      +pd = Tar.pad(s)
      fit(Bool.and(ok, U32.is_le(s, pd)), ok, t, c, s, pd, Tar.Pax{path, psize}, acc, n, {==}, ec, h)

def ended.ok(c: Bytes.Cursor, -acc: List<&1, Tar.Entry>, +n: U32, ec: {scope(c) == n : U32}, r: Reversed(acc, Nil{}, n)) ->
  Certified((c, Tar.SOk{List.reverse(&1, Tar.Entry, acc)}), n):
  match r:
    case Tuple{es, Tuple{e, h}}:
      %e : Certified((c, Tar.SOk{_}), n)
      ((c, Tar.SOk{es}), ({==}, (ec, h)))

def ended(ok: Bool, pax: Tar.Pax, c: Bytes.Cursor, acc: List<&1, Tar.Entry>, +n: U32, ec: {scope(c) == n : U32}, h: Laws.PayloadsFit(acc, n)) ->
  Certified((c, Tar.end.of(ok, pax, acc)), n):
  match ok pax:
    case True{} Tar.Pax{None{}, None{}}:
      ended.ok(c, acc, n, ec, reverse(acc, Nil{}, n, h, Unit{}))
    case True{} Tar.Pax{Some{b}, s}:
      rejected(c, n, ec)
    case True{} Tar.Pax{None{}, Some{s}}:
      rejected(c, n, ec)
    case False{} _:
      rejected(c, n, ec)

def zero.sum(r: Bytes.Bytes & Maybe<&2, U32>, +pos: U32, +start: U32, +n: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.end.sum(pax, acc, Bytes.Cursor.read.done(~U32, pos, start, n, 512, r)), n):
  (b, m) = r
  match m:
    case None{}:
      rejected(Bytes.Cursor{b, pos, start, n}, n, {==})
    case Some{+s}:
      ended(U32.is_eq(s, 0), pax, Bytes.Cursor{b, U32.add(pos, 512), start, n}, acc, n, {==}, h)

def read.zero(ok: Bool, +len: U32, +pos: U32, +start: U32, +n: U32, a: Array<U32>, pax: Tar.Pax, acc: List<&1, Tar.Entry>,
  e: {ok == Bytes.Cursor.fits(len, pos, start, n, 512) : Bool}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.end.sum(pax, acc, Bytes.Cursor.read(~U32, ~Tar.zero.read, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, 512)), n):
  match ok:
    case False{}:
      %e : Certified(Tar.end.sum(pax, acc, Bytes.Cursor.read.if(~U32, ~Tar.zero.read, _, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, 512)), n)
      rejected(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, n, {==})
    case True{}:
      %e : Certified(Tar.end.sum(pax, acc, Bytes.Cursor.read.if(~U32, ~Tar.zero.read, _, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, 512)), n)
      zero.sum(Tar.zero.read(Bytes.Bytes{len, a}, pos), pos, start, n, pax, acc, h)

def checked.head(zero: Bool, +ok: Bool, +size: U32, +size_ok: Bool, +t: U32, c: Bytes.Cursor, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32,
  ec: {scope(c) == n : U32}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step.zero(zero, ok, size, size_ok, t, c, pax, acc), n):
  match zero:
    case False{}:
      header.good(ok, t, c, size, size_ok, pax, acc, n, ec, h)
    case True{}:
      Bytes.Cursor{Bytes.Bytes{+len, a}, +pos, +start, +end} = c
      %Equal.sym(U32, end, n, ec) : Certified(Tar.end.sum(pax, acc, Bytes.Cursor.read(~U32, ~Tar.zero.read, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, _}, 512)), n)
      read.zero(Bytes.Cursor.fits(len, pos, start, n, 512), len, pos, start, n, a, pax, acc, {==}, h)

def read.done(r: Bytes.Bytes & Maybe<&2, Tar.Hdr>, +pos: U32, +start: U32, +n: U32, pax: Tar.Pax, acc: List<&1, Tar.Entry>, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step.read(pax, acc, Bytes.Cursor.read.done(~Tar.Hdr, pos, start, n, 512, r)), n):
  (b, m) = r
  match m:
    case None{}:
      rejected(Bytes.Cursor{b, pos, start, n}, n, {==})
    case Some{Tar.Hdr{+sum, +ok, +size, +size_ok, +t}}:
      checked.head(U32.is_eq(sum, 0), ok, size, size_ok, t, Bytes.Cursor{b, U32.add(pos, 512), start, n}, pax, acc, n, {==}, h)

def read.head(ok: Bool, +len: U32, +pos: U32, +start: U32, +n: U32, a: Array<U32>, pax: Tar.Pax, acc: List<&1, Tar.Entry>,
  e: {ok == Bytes.Cursor.fits(len, pos, start, n, 512) : Bool}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, pax, acc), n):
  match ok:
    case False{}:
      %e : Certified(Tar.step.read(pax, acc, Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, 512)), n)
      rejected(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, n, {==})
    case True{}:
      %e : Certified(Tar.step.read(pax, acc, Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, n}, 512)), n)
      read.done(Tar.hdr.read(Bytes.Bytes{len, a}, pos), pos, start, n, pax, acc, h)

def step(c: Bytes.Cursor, pax: Tar.Pax, acc: List<&1, Tar.Entry>, +n: U32, ec: {scope(c) == n : U32}, h: Laws.PayloadsFit(acc, n)) ->
  Certified(Tar.step(c, pax, acc), n):
  Bytes.Cursor{Bytes.Bytes{+len, a}, +pos, +start, +end} = c
  %Equal.sym(U32, end, n, ec) : Certified(Tar.step(Bytes.Cursor{Bytes.Bytes{len, a}, pos, start, _}, pax, acc), n)
  read.head(Bytes.Cursor.fits(len, pos, start, n, 512), len, pos, start, n, a, pax, acc, {==}, h)

def Output(m: Maybe<&1, List<&1, Tar.Entry>>, +n: U32) -> Type:
  match m:
    case None{}:
      Unit
    case Some{es}:
      Laws.PayloadsFit(es, n)

def run.next(+f: Nat, -r: Bytes.Cursor & Tar.St, +n: U32, c: Certified(r, n), ih: @s: Bytes.Cursor & Tar.St -> Guard(s, n) -> Output(Tar.run(f, s), n)) ->
  Output(Tar.run(f, r), n):
  match c:
    case Tuple{actual, Tuple{e, h}}:
      %e : Output(Tar.run(f, _), n)
      ih(actual, h)

def run(f: Nat, r: Bytes.Cursor & Tar.St, +n: U32, guard: Guard(r, n)) -> Output(Tar.run(f, r), n):
  match f:
    case 0n:
      Unit{}
    case 1n+ +k:
      (c, st) = r
      match st:
        case Tar.SFail{}:
          Unit{}
        case Tar.SOk{es}:
          (ec, h) = guard
          h
        case Tar.SHead{pax, acc}:
          (ec, h) = guard
          run.next(k, Tar.step(c, pax, acc), n, step(c, pax, acc, n, ec, h), s => g => run(k, s, n, g))

def accepted(b: Bytes.Bytes, -es: List<&1, Tar.Entry>, e: {Tar.decode(b) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}) -> Laws.PayloadsFit(es, Laws.length(b)):
  Bytes.Bytes{+n, a} = b
  %e : Output(_, n)
  run(U32.to_nat(U32.add(U32.shrn(n, 9n), 2)), (Bytes.Cursor{Bytes.Bytes{n, a}, 0, 0, n}, Tar.SHead{Tar.Pax{None{}, None{}}, Nil{}}), n, ({==}, Unit{}))
