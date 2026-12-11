import Base
import ./archive-bounds-proof.bend as B
import ./cursor-source-proof.bend as C
import ./frame-readback-proof.bend as Frame
import ./header-roundtrip-proof.bend as H
import ./pax-width-proof.bend as W
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower(+p: U32, +d: U32, +end: U32, +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(d)), U32.to_nat(end))) ->
    N.le(U32.to_nat(p), U32.to_nat(U32.add(p, d))):
  %Equal.sym(Nat, U32.to_nat(U32.add(p, d)), Nat.add(U32.to_nat(p), U32.to_nat(d)), B.exact(p, d, end, fit)) : N.le(U32.to_nat(p), _)
  N.le_add_right(U32.to_nat(p), U32.to_nat(d))

def pad_end(+p: U32, +d: U32, +pad: U32, +hi: U32,
    +h: N.le(U32.to_nat(d), U32.to_nat(pad)), +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(pad)), U32.to_nat(hi))) ->
    N.le(Nat.add(U32.to_nat(p), U32.to_nat(d)), U32.to_nat(U32.add(p, pad))):
  +a = U32.to_nat(p)
  +m = U32.to_nat(d)
  +l = U32.to_nat(pad)
  %Equal.sym(Nat, U32.to_nat(U32.add(p, pad)), Nat.add(a, l), B.exact(p, pad, hi, fit)) : N.le(Nat.add(a, m), _)
  N.add_le_add_left(m, l, a, h)

def skip_exact(+p: U32, +d: U32, +pad: U32, +hi: U32,
    +h: N.le(U32.to_nat(d), U32.to_nat(pad)), +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(pad)), U32.to_nat(hi))) ->
    {Nat.add(U32.to_nat(U32.add(p, d)), U32.to_nat(U32.sub(pad, d))) == U32.to_nat(U32.add(p, pad)) : Nat}:
  +a = U32.to_nat(p)
  +m = U32.to_nat(d)
  +l = U32.to_nat(pad)
  +c = U32.to_nat(U32.sub(pad, d))
  +rb = pad_end(p, d, pad, hi, h, fit)
  %Equal.sym(Nat, U32.to_nat(U32.add(p, d)), Nat.add(a, m), B.exact(p, d, U32.add(p, pad), rb)) : {Nat.add(_, c) == U32.to_nat(U32.add(p, pad)) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.add(p, pad)), Nat.add(a, l), B.exact(p, pad, hi, fit)) : {Nat.add(Nat.add(a, m), c) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, m), c), Nat.add(a, Nat.add(m, c)), N.add_assoc(a, m, c)) : {_ == Nat.add(a, l) : Nat}
  Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(m, c), l, L.u32_sub_prefix(pad, d, l, h, {==}))

def body(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +d: U32, +pad: U32, +kind: U32,
    -pax: Tar.Pax, -acc: List<&1, Tar.Entry>, +after: U32, -st: Tar.St,
    +lo_fit: N.le(U32.to_nat(lo), U32.to_nat(p)), +hi_fit: N.le(U32.to_nat(hi), U32.to_nat(len)),
    +cap: N.le(Nat.add(U32.to_nat(p), U32.to_nat(pad)), U32.to_nat(hi)), +sz: N.le(U32.to_nat(d), U32.to_nat(pad)),
    read: {Tar.step.type(kind, C.cursor(len, t, p, p, U32.add(p, d)), d, pax, acc) == (C.cursor(len, t, after, p, U32.add(p, d)), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.step.fit(True{}, kind, C.cursor(len, t, p, lo, hi), d, pad, pax, acc) == (C.cursor(len, t, U32.add(p, pad), lo, hi), st) : Bytes.Cursor & Tar.St}:
  +end = U32.add(p, pad)
  +q = U32.add(p, d)
  +pn = U32.to_nat(p)
  +en = U32.to_nat(end)
  +area = pad_end(p, d, pad, hi, sz, cap)
  +total = N.le_trans(en, U32.to_nat(hi), U32.to_nat(len), B.after(p, pad, hi, cap), hi_fit)
  +skip : N.le(Nat.add(U32.to_nat(q), U32.to_nat(U32.sub(pad, d))), en) =
    (%Equal.sym(Nat, Nat.add(U32.to_nat(q), U32.to_nat(U32.sub(pad, d))), en, skip_exact(p, d, pad, hi, sz, cap)) : N.le(_, en); N.le_refl(en))
  Frame.outer(len, t, p, lo, hi, d, pad, kind, pax, acc, st, B.cursor(len, p, lo, hi, pad, lo_fit, hi_fit, cap),
    Frame.inner(len, t, p, lo, hi, d, pad, kind, pax, acc, after, st,
      B.cursor(len, p, p, end, d, N.le_refl(pn), total, area),
      B.cursor(len, q, p, end, U32.sub(pad, d), lower(p, d, end, area), total, skip), read))

def step(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +d: U32, +kind: U32,
    -path: Maybe<&1, Bytes.Bytes>, -acc: List<&1, Tar.Entry>, +after: U32, -st: Tar.St,
    +head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)),
    +cap: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(Tar.pad(d))), U32.to_nat(len)),
    +sz: {U32.is_le(d, Tar.pad(d)) == True{} : Bool}, nz: {U32.is_eq(s, 0) == False{} : Bool},
    valid: H.HeaderRead(len, t, s, d, kind, Tar.hdr.read(Bytes.Bytes{len, Tree.reify(U32, t)}, p)),
    read: {Tar.step.type(kind, C.cursor(len, t, U32.add(p, 512), U32.add(p, 512), U32.add(U32.add(p, 512), d)), d, Tar.Pax{path, None{}}, acc) ==
      (C.cursor(len, t, after, U32.add(p, 512), U32.add(U32.add(p, 512), d)), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, acc) ==
      (C.cursor(len, t, U32.add(U32.add(p, 512), Tar.pad(d)), 0, len), st) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  +hi = N.le_refl(U32.to_nat(len))
  Frame.step(len, t, p, 0, len, s, d, kind, path, acc, st, B.cursor(len, p, 0, len, 512, N.zero_le(U32.to_nat(p)), hi, head), valid, nz, sz,
    body(len, t, q, 0, len, d, Tar.pad(d), kind, Tar.Pax{path, None{}}, acc, after, st,
      N.zero_le(U32.to_nat(q)), hi, cap, W.le_nat(d, Tar.pad(d), sz), read))
