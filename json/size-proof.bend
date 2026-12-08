import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./number-scan-proof.bend as NumScan
import ./string-scan-proof.bend as StrScan
import ./string-proof.bend as Text
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ./encoder-proof.bend as Enc
import ./value-step-proof.bend as Seg
import ./value-scan-proof.bend as V
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The model encoding is octets
# ----------------------------

def octets.app(+a: List<&2, U32>, +b: List<&2, U32>, +ha: Model.octets(a), +hb: Model.octets(b)) -> Model.octets(List.append(&2, U32, a, b)):
  match a:
    case Nil{}:
      hb
    case +c <> +r:
      match ha:
        case Tuple{+e, +more}:
          (e, octets.app(r, b, more, hb))

def ctl.oct(k: Nat, +c: U32, +rest: List<&2, U32>, +e: {U32.to_nat(c) == k : Nat}, +hk: MNat.lt(k, 32n), +h: Model.octets(rest)) -> Model.octets(Text.emit.control(c, rest)):
  match k:
    case 0n:
      %Equal.sym(U32, c, 0, Lemmas.u32_to_nat_inj(c, 0, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 1n:
      %Equal.sym(U32, c, 1, Lemmas.u32_to_nat_inj(c, 1, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 2n:
      %Equal.sym(U32, c, 2, Lemmas.u32_to_nat_inj(c, 2, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 3n:
      %Equal.sym(U32, c, 3, Lemmas.u32_to_nat_inj(c, 3, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 4n:
      %Equal.sym(U32, c, 4, Lemmas.u32_to_nat_inj(c, 4, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 5n:
      %Equal.sym(U32, c, 5, Lemmas.u32_to_nat_inj(c, 5, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 6n:
      %Equal.sym(U32, c, 6, Lemmas.u32_to_nat_inj(c, 6, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 7n:
      %Equal.sym(U32, c, 7, Lemmas.u32_to_nat_inj(c, 7, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 8n:
      %Equal.sym(U32, c, 8, Lemmas.u32_to_nat_inj(c, 8, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 9n:
      %Equal.sym(U32, c, 9, Lemmas.u32_to_nat_inj(c, 9, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, h))
    case 10n:
      %Equal.sym(U32, c, 10, Lemmas.u32_to_nat_inj(c, 10, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, h))
    case 11n:
      %Equal.sym(U32, c, 11, Lemmas.u32_to_nat_inj(c, 11, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 12n:
      %Equal.sym(U32, c, 12, Lemmas.u32_to_nat_inj(c, 12, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 13n:
      %Equal.sym(U32, c, 13, Lemmas.u32_to_nat_inj(c, 13, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, h))
    case 14n:
      %Equal.sym(U32, c, 14, Lemmas.u32_to_nat_inj(c, 14, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 15n:
      %Equal.sym(U32, c, 15, Lemmas.u32_to_nat_inj(c, 15, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 16n:
      %Equal.sym(U32, c, 16, Lemmas.u32_to_nat_inj(c, 16, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 17n:
      %Equal.sym(U32, c, 17, Lemmas.u32_to_nat_inj(c, 17, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 18n:
      %Equal.sym(U32, c, 18, Lemmas.u32_to_nat_inj(c, 18, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 19n:
      %Equal.sym(U32, c, 19, Lemmas.u32_to_nat_inj(c, 19, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 20n:
      %Equal.sym(U32, c, 20, Lemmas.u32_to_nat_inj(c, 20, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 21n:
      %Equal.sym(U32, c, 21, Lemmas.u32_to_nat_inj(c, 21, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 22n:
      %Equal.sym(U32, c, 22, Lemmas.u32_to_nat_inj(c, 22, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 23n:
      %Equal.sym(U32, c, 23, Lemmas.u32_to_nat_inj(c, 23, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 24n:
      %Equal.sym(U32, c, 24, Lemmas.u32_to_nat_inj(c, 24, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 25n:
      %Equal.sym(U32, c, 25, Lemmas.u32_to_nat_inj(c, 25, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 26n:
      %Equal.sym(U32, c, 26, Lemmas.u32_to_nat_inj(c, 26, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 27n:
      %Equal.sym(U32, c, 27, Lemmas.u32_to_nat_inj(c, 27, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 28n:
      %Equal.sym(U32, c, 28, Lemmas.u32_to_nat_inj(c, 28, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 29n:
      %Equal.sym(U32, c, 29, Lemmas.u32_to_nat_inj(c, 29, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 30n:
      %Equal.sym(U32, c, 30, Lemmas.u32_to_nat_inj(c, 30, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 31n:
      %Equal.sym(U32, c, 31, Lemmas.u32_to_nat_inj(c, 31, e)) : Model.octets(Text.emit.control(_, rest))
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case 32n+p:
      Empty.absurd(Model.octets(Text.emit.control(c, rest)), MNat.lt_zero(p)(hk))

def octets.role(r: Json.Escape, +c: U32, +rest: List<&2, U32>, +er: {Json.escape.role(c) == r : Json.Escape}, +hc: {Bytes.b8(c) == c : U32}, +h: Model.octets(rest)) -> Model.octets(Text.emit.of(r, c, rest)):
  match r:
    case Json.Quote{}:
      ({==}, ({==}, h))
    case Json.Backslash{}:
      ({==}, ({==}, h))
    case Json.Raw{}:
      (hc, h)
    case Json.Control{}:
      ctl.oct(U32.to_nat(c), c, rest, {==}, StrScan.nat.lt(c, 32, StrScan.ctl.inv(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32), c, {==}, er)), h)

def octets.body(+S: List<&2, U32>, +T: List<&2, U32>, +hs: Model.octets(S), +ht: Model.octets(T)) -> Model.octets(Text.quoted.body(S, T)):
  match S:
    case Nil{}:
      ({==}, ht)
    case +c <> +s:
      match hs:
        case Tuple{+hc, +more}:
          octets.role(Json.escape.role(c), c, Text.quoted.body(s, T), {==}, hc, octets.body(s, T, more, ht))

def octets.punct(first: Bool, +o: Tr.Token, +X: List<&2, U32>, +ho: Model.octets(Wire.emit.token(o, X)), +hx: Model.octets(X)) -> Model.octets(Wire.emit.token(Tr.punct(first, o), X)):
  match first:
    case True{}:
      ho
    case False{}:
      ({==}, hx)

def octets.render(+m: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>, +pay: Model.payloads(m), +ht: Model.octets(Wire.render(tail))) -> Model.octets(Wire.render(Tr.emit(m, first, tail))):
  match m:
    case Tr.Leaf{Tr.SNull{}}:
      ({==}, ({==}, ({==}, ({==}, ht))))
    case Tr.Leaf{Tr.SFlag{True{}}}:
      ({==}, ({==}, ({==}, ({==}, ht))))
    case Tr.Leaf{Tr.SFlag{False{}}}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ht)))))
    case Tr.Leaf{Tr.SNumber{+s}}:
      octets.app(s, Wire.render(tail), pay, ht)
    case Tr.Leaf{Tr.SText{+s}}:
      match pay:
        case Tuple{+os, u}:
          ({==}, octets.body(s, Wire.render(tail), os, ht))
    case Tr.ArrayOf{Nil{}}:
      match first:
        case True{}:
          ({==}, ({==}, ht))
        case False{}:
          ({==}, ht)
    case Tr.ArrayOf{+h <> +ts}:
      match pay:
        case Tuple{+ph, +pt}:
          +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
          +inner = octets.render(h, True{}, src, ph, octets.render(Tr.ArrayOf{ts}, False{}, tail, pt, ht))
          octets.punct(first, Tr.BeginArray{}, Wire.render(Tr.emit(h, True{}, src)), ({==}, inner), inner)
    case Tr.ObjectOf{Nil{}}:
      match first:
        case True{}:
          ({==}, ({==}, ht))
        case False{}:
          ({==}, ht)
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts}:
      match pay:
        case Tuple{Tuple{+ok, u}, Tuple{+pw, +pt}}:
          +src = Tr.emit(Tr.ObjectOf{ts}, False{}, tail)
          +R = Wire.render(Tr.emit(w, True{}, src))
          +inner = octets.render(w, True{}, src, pw, octets.render(Tr.ObjectOf{ts}, False{}, tail, pt, ht))
          +key : Model.octets(Text.quoted(k, 58 <> R)) = ({==}, octets.body(k, 58 <> R, ok, ({==}, inner)))
          octets.punct(first, Tr.BeginObject{}, Text.quoted(k, 58 <> R), ({==}, key), key)

# Every payload fits the writer
# -----------------------------

def shrink(+a: Nat, +b: Nat, +lim: Nat, +h: MNat.le(a, b), +size: MNat.lt(Nat.add(b, 3n), lim)) -> MNat.lt(Nat.add(a, 3n), lim):
  MNat.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), lim, MNat.add_le_add_right(a, b, 3n, h), size)

def grow.punct(first: Bool, +o: Tr.Token, +X: List<&2, U32>, +ho: MNat.le(Scan.len(X), Scan.len(Wire.emit.token(o, X)))) -> MNat.le(Scan.len(X), Scan.len(Wire.emit.token(Tr.punct(first, o), X))):
  match first:
    case True{}:
      ho
    case False{}:
      MNat.le_succ(Scan.len(X))

def inputs.of(+m: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>, +lim: Nat, +pay: Model.payloads(m), +size: MNat.lt(Nat.add(Scan.len(Wire.render(Tr.emit(m, first, tail))), 3n), lim)) -> Enc.inputs(m, lim):
  match m:
    case Tr.Leaf{Tr.SNull{}}:
      Unit{}
    case Tr.Leaf{Tr.SFlag{b}}:
      Unit{}
    case Tr.Leaf{Tr.SNumber{+s}}:
      +L = Scan.len(List.append(&2, U32, s, Wire.render(tail)))
      (pay, V.fit.of(s, L, lim, Seg.grow.pre(s, Wire.render(tail)), size))
    case Tr.Leaf{Tr.SText{+s}}:
      match pay:
        case Tuple{+os, u}:
          +L = Scan.len(Text.quoted(s, Wire.render(tail)))
          (os, V.fit.of(s, L, lim, Seg.len.quoted(s, Wire.render(tail)), size))
    case Tr.ArrayOf{Nil{}}:
      Unit{}
    case Tr.ArrayOf{+h <> +ts}:
      match pay:
        case Tuple{+ph, +pt}:
          +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
          +I = Wire.render(Tr.emit(h, True{}, src))
          +L = Scan.len(Wire.emit.token(Tr.punct(first, Tr.BeginArray{}), I))
          +hi : MNat.le(Scan.len(I), L) = grow.punct(first, Tr.BeginArray{}, I, MNat.le_succ(Scan.len(I)))
          +hs : MNat.le(Scan.len(Wire.render(src)), L) = MNat.le_trans(Scan.len(Wire.render(src)), Scan.len(I), L, Seg.grow.emit(h, True{}, src), hi)
          (inputs.of(h, True{}, src, lim, ph, shrink(Scan.len(I), L, lim, hi, size)), inputs.of(Tr.ArrayOf{ts}, False{}, tail, lim, pt, shrink(Scan.len(Wire.render(src)), L, lim, hs, size)))
    case Tr.ObjectOf{Nil{}}:
      Unit{}
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts}:
      match pay:
        case Tuple{Tuple{+ok, u}, Tuple{+pw, +pt}}:
          +src = Tr.emit(Tr.ObjectOf{ts}, False{}, tail)
          +R = Wire.render(Tr.emit(w, True{}, src))
          +Q = Text.quoted(k, 58 <> R)
          +L = Scan.len(Wire.emit.token(Tr.punct(first, Tr.BeginObject{}), Q))
          +hq : MNat.le(Scan.len(Q), L) = grow.punct(first, Tr.BeginObject{}, Q, MNat.le_succ(Scan.len(Q)))
          +hk : MNat.le(Scan.len(k), L) = MNat.le_trans(Scan.len(k), Scan.len(Q), L, Seg.len.quoted(k, 58 <> R), hq)
          +hr : MNat.le(Scan.len(R), L) = MNat.le_trans(Scan.len(R), Scan.len(Q), L, MNat.le_trans(Scan.len(R), 1n+Scan.len(R), Scan.len(Q), MNat.le_succ(Scan.len(R)), Seg.grow.quoted(k, 58 <> R)), hq)
          +hs : MNat.le(Scan.len(Wire.render(src)), L) = MNat.le_trans(Scan.len(Wire.render(src)), Scan.len(R), L, Seg.grow.emit(w, True{}, src), hr)
          (ok, (V.fit.of(k, L, lim, hk, size), (inputs.of(w, True{}, src, lim, pw, shrink(Scan.len(R), L, lim, hr, size)), inputs.of(Tr.ObjectOf{ts}, False{}, tail, lim, pt, shrink(Scan.len(Wire.render(src)), L, lim, hs, size)))))

# Four parser steps per encoded byte are enough
# ---------------------------------------------

def c4(xs: List<&2, U32>) -> Nat:
  Nat.mul(Scan.len(xs), 4n)

def mul4.ge(+N: Nat) -> MNat.le(N, Nat.mul(N, 4n)):
  match N:
    case 0n:
      {==}
    case 1n+p:
      MNat.le_trans(p, Nat.mul(p, 4n), 3n+Nat.mul(p, 4n), mul4.ge(p), MNat.le_add_left(Nat.mul(p, 4n), 3n))

def c4.app(+a: List<&2, U32>, +b: List<&2, U32>) -> {c4(List.append(&2, U32, a, b)) == Nat.add(c4(a), c4(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case c <> +r:
      Equal.cong(Nat, Nat, x => 4n+x, c4(List.append(&2, U32, r, b)), Nat.add(c4(r), c4(b)), c4.app(r, b))

def pick.le(b: Bool, +x: Nat, +y: Nat, +B: Nat, +hx: MNat.le(x, B), +hy: MNat.le(y, B)) -> MNat.le(Bool.pick(Nat, b, x, y), B):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def steps.le(xs: List<&2, U32>, +st: U32) -> MNat.le(NumScan.steps(xs, st), 1n+Scan.len(xs)):
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      +L = Scan.len(t)
      pick.le(Bool.and(NumScan.loop(st), Json.digit(c)), NumScan.steps(t, st), 1n+NumScan.steps(t, Json.num.trans(st, c)), 2n+L,
        MNat.le_trans(NumScan.steps(t, st), 1n+L, 2n+L, steps.le(t, st), MNat.le_succ(1n+L)),
        steps.le(t, Json.num.trans(st, c)))

def ssteps.le(xs: List<&2, U32>, k: Nat) -> MNat.le(StrScan.ssteps(xs, k), 1n+Scan.len(xs)):
  match xs k:
    case Nil{} _:
      {==}
    case +c <> +t 1n+ +p:
      MNat.le_trans(StrScan.ssteps(t, p), 1n+Scan.len(t), 2n+Scan.len(t), ssteps.le(t, p), MNat.le_succ(1n+Scan.len(t)))
    case +c <> +t 0n:
      +L = Scan.len(t)
      pick.le(Json.plain(c), StrScan.ssteps(t, 0n), 1n+StrScan.ssteps(t, StrScan.extra(c)), 2n+L,
        MNat.le_trans(StrScan.ssteps(t, 0n), 1n+L, 2n+L, ssteps.le(t, 0n), MNat.le_succ(1n+L)),
        ssteps.le(t, StrScan.extra(c)))

def opens.le(first: Bool, +x: Nat) -> MNat.le(V.opens(first, x), 2n+x):
  match first:
    case True{}:
      MNat.le_refl(2n+x)
    case False{}:
      MNat.le_succ(x)

def punct.c4(first: Bool, +o: Tr.Token, +X: List<&2, U32>, +ho: {c4(Wire.emit.token(o, X)) == 4n+c4(X) : Nat}) -> {c4(Wire.emit.token(Tr.punct(first, o), X)) == 4n+c4(X) : Nat}:
  match first:
    case True{}:
      ho
    case False{}:
      {==}

# A string's parser steps fit in its quoted bytes.
def text.bound(+s: List<&2, U32>) -> MNat.le(1n+StrScan.ssteps(s, 0n), c4(Text.quoted(s, Nil{}))):
  +B = Text.quoted.body(s, Nil{})
  +cb = c4(B)
  +L = Scan.len(s)
  MNat.le_trans(1n+StrScan.ssteps(s, 0n), 2n+L, 4n+cb, ssteps.le(s, 0n),
    MNat.le_trans(L, 1n+L, 2n+cb, MNat.le_succ(L),
      MNat.le_trans(1n+L, Scan.len(B), 2n+cb, Text.min.body(s, Nil{}),
        MNat.le_trans(Scan.len(B), cb, 2n+cb, mul4.ge(Scan.len(B)), MNat.le_add_left(cb, 2n)))))

def num.bound(+c: U32, +s: List<&2, U32>) -> MNat.le(1n+NumScan.steps(c <> s, 0), c4(List.append(&2, U32, c <> s, Nil{}))):
  +C = c4(List.append(&2, U32, s, Nil{}))
  +L = Scan.len(s)
  MNat.le_trans(1n+NumScan.steps(c <> s, 0), 3n+L, 4n+C, steps.le(c <> s, 0),
    MNat.le_trans(L, C, 1n+C, MNat.le_trans(L, Scan.len(List.append(&2, U32, s, Nil{})), C, Seg.grow.pre(s, Nil{}), mul4.ge(Scan.len(List.append(&2, U32, s, Nil{})))), MNat.le_succ(C)))

def arr.c4(+h: Tr.Value, +ts: List<&2, Tr.Value>, +first: Bool) -> {c4(Wire.render(Tr.emit(Tr.ArrayOf{h <> ts}, first, Nil{}))) == 4n+Nat.add(c4(Wire.render(Tr.emit(h, True{}, Nil{}))), c4(Wire.render(Tr.emit(Tr.ArrayOf{ts}, False{}, Nil{})))) : Nat}:
  +src = Tr.emit(Tr.ArrayOf{ts}, False{}, Nil{})
  +X = Wire.render(Tr.emit(h, True{}, src))
  +A = Wire.render(Tr.emit(h, True{}, Nil{}))
  +B = Wire.render(src)
  %Equal.sym(Nat, c4(Wire.emit.token(Tr.punct(first, Tr.BeginArray{}), X)), 4n+c4(X), punct.c4(first, Tr.BeginArray{}, X, {==})) : {_ == 4n+Nat.add(c4(A), c4(B)) : Nat}
  %Equal.sym(List<&2, U32>, X, List.append(&2, U32, A, B), Seg.frag(h, True{}, src)) : {4n+c4(_) == 4n+Nat.add(c4(A), c4(B)) : Nat}
  %Equal.sym(Nat, c4(List.append(&2, U32, A, B)), Nat.add(c4(A), c4(B)), c4.app(A, B)) : {4n+_ == 4n+Nat.add(c4(A), c4(B)) : Nat}
  {==}

def obj.c4(+k: List<&2, U32>, +w: Tr.Value, +ts: List<&2, Tr.Field>, +first: Bool) -> {c4(Wire.render(Tr.emit(Tr.ObjectOf{Tr.Field{k, w} <> ts}, first, Nil{}))) == 4n+Nat.add(c4(Text.quoted(k, Nil{})), 4n+Nat.add(c4(Wire.render(Tr.emit(w, True{}, Nil{}))), c4(Wire.render(Tr.emit(Tr.ObjectOf{ts}, False{}, Nil{}))))) : Nat}:
  +src = Tr.emit(Tr.ObjectOf{ts}, False{}, Nil{})
  +X = Wire.render(Tr.emit(w, True{}, src))
  +A = Wire.render(Tr.emit(w, True{}, Nil{}))
  +B = Wire.render(src)
  +Q0 = Text.quoted(k, Nil{})
  +Q = Text.quoted(k, 58 <> X)
  -rhs = {4n+Nat.add(c4(Q0), 4n+Nat.add(c4(A), c4(B))) : Nat}
  %Equal.sym(Nat, c4(Wire.emit.token(Tr.punct(first, Tr.BeginObject{}), Q)), 4n+c4(Q), punct.c4(first, Tr.BeginObject{}, Q, {==})) : {_ == rhs : Nat}
  %Equal.sym(List<&2, U32>, Q, List.append(&2, U32, Q0, 58 <> X), Seg.quoted.app(k, 58 <> X)) : {4n+c4(_) == rhs : Nat}
  %Equal.sym(Nat, c4(List.append(&2, U32, Q0, 58 <> X)), Nat.add(c4(Q0), c4(58 <> X)), c4.app(Q0, 58 <> X)) : {4n+_ == rhs : Nat}
  %Equal.sym(List<&2, U32>, X, List.append(&2, U32, A, B), Seg.frag(w, True{}, src)) : {4n+Nat.add(c4(Q0), 4n+c4(_)) == rhs : Nat}
  %Equal.sym(Nat, c4(List.append(&2, U32, A, B)), Nat.add(c4(A), c4(B)), c4.app(A, B)) : {4n+Nat.add(c4(Q0), 4n+_) == rhs : Nat}
  {==}

def vbound(+m: Tr.Value, +first: Bool, +F: Nat, +valid: Wire.Value.valid(m)) -> MNat.le(V.vsteps(m, first, F), Nat.add(c4(Wire.render(Tr.emit(m, first, Nil{}))), F)):
  match m:
    case Tr.Leaf{Tr.SNull{}}:
      MNat.le_add_left(F, 15n)
    case Tr.Leaf{Tr.SFlag{True{}}}:
      MNat.le_add_left(F, 15n)
    case Tr.Leaf{Tr.SFlag{False{}}}:
      MNat.le_add_left(F, 19n)
    case Tr.Leaf{Tr.SNumber{Nil{}}}:
      Empty.absurd(MNat.le(1n+Nat.add(NumScan.steps(Nil{}, 0), F), Nat.add(c4(List.append(&2, U32, Nil{}, Nil{})), F)), NumScan.false_true(valid))
    case Tr.Leaf{Tr.SNumber{+c <> +s}}:
      MNat.add_le_add_right(1n+NumScan.steps(c <> s, 0), c4(List.append(&2, U32, c <> s, Nil{})), F, num.bound(c, s))
    case Tr.Leaf{Tr.SText{+s}}:
      MNat.add_le_add_right(1n+StrScan.ssteps(s, 0n), c4(Text.quoted(s, Nil{})), F, text.bound(s))
    case Tr.ArrayOf{Nil{}}:
      match first:
        case True{}:
          MNat.le_add_left(F, 6n)
        case False{}:
          MNat.le_add_left(F, 3n)
    case Tr.ArrayOf{+h <> +ts}:
      match valid:
        case Tuple{+vh, +vt}:
          +Vt = V.vsteps(Tr.ArrayOf{ts}, False{}, F)
          +Vh = V.vsteps(h, True{}, 1n+Vt)
          +Ch = c4(Wire.render(Tr.emit(h, True{}, Nil{})))
          +Ct = c4(Wire.render(Tr.emit(Tr.ArrayOf{ts}, False{}, Nil{})))
          +Z = Nat.add(Ch, Nat.add(Ct, F))
          %Equal.sym(Nat, c4(Wire.render(Tr.emit(Tr.ArrayOf{h <> ts}, first, Nil{}))), 4n+Nat.add(Ch, Ct), arr.c4(h, ts, first)) : MNat.le(V.opens(first, Vh), Nat.add(_, F))
          %Equal.sym(Nat, Nat.add(Nat.add(Ch, Ct), F), Z, MNat.add_assoc(Ch, Ct, F)) : MNat.le(V.opens(first, Vh), 4n+_)
          +hv : MNat.le(Vh, 1n+Z) = (
            %Equal.sym(Nat, 1n+Z, Nat.add(Ch, 1n+Nat.add(Ct, F)), MNat.add_succ_sym(Ch, Nat.add(Ct, F))) : MNat.le(Vh, _)
            MNat.le_trans(Vh, Nat.add(Ch, 1n+Vt), Nat.add(Ch, 1n+Nat.add(Ct, F)), vbound(h, True{}, 1n+Vt, vh), MNat.add_le_add_left(1n+Vt, 1n+Nat.add(Ct, F), Ch, vbound(Tr.ArrayOf{ts}, False{}, F, vt))))
          MNat.le_trans(V.opens(first, Vh), 2n+Vh, 4n+Z, opens.le(first, Vh), MNat.le_trans(Vh, 1n+Z, 2n+Z, hv, MNat.le_succ(1n+Z)))
    case Tr.ObjectOf{Nil{}}:
      match first:
        case True{}:
          MNat.le_add_left(F, 6n)
        case False{}:
          MNat.le_add_left(F, 3n)
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts}:
      match valid:
        case Tuple{+vw, +vt}:
          +Vt = V.vsteps(Tr.ObjectOf{ts}, False{}, F)
          +Vw = V.vsteps(w, True{}, 1n+Vt)
          +ss = StrScan.ssteps(k, 0n)
          +Y : Nat = 1n+Nat.add(ss, 1n+Vw)
          +Q = c4(Text.quoted(k, Nil{}))
          +Cw = c4(Wire.render(Tr.emit(w, True{}, Nil{})))
          +Ct = c4(Wire.render(Tr.emit(Tr.ObjectOf{ts}, False{}, Nil{})))
          +Z = Nat.add(Cw, Nat.add(Ct, F))
          +X = Nat.add(ss, Z)
          +NQ = Nat.add(Q, Z)
          %Equal.sym(Nat, c4(Wire.render(Tr.emit(Tr.ObjectOf{Tr.Field{k, w} <> ts}, first, Nil{}))), 4n+Nat.add(Q, 4n+Nat.add(Cw, Ct)), obj.c4(k, w, ts, first)) : MNat.le(V.opens(first, Y), Nat.add(_, F))
          %Equal.sym(Nat, Nat.add(Nat.add(Q, 4n+Nat.add(Cw, Ct)), F), Nat.add(Q, Nat.add(4n+Nat.add(Cw, Ct), F)), MNat.add_assoc(Q, 4n+Nat.add(Cw, Ct), F)) : MNat.le(V.opens(first, Y), 4n+_)
          %Equal.sym(Nat, Nat.add(Nat.add(Cw, Ct), F), Z, MNat.add_assoc(Cw, Ct, F)) : MNat.le(V.opens(first, Y), 4n+Nat.add(Q, 4n+_))
          %Equal.sym(Nat, Nat.add(Q, Nat.add(4n, Z)), Nat.add(4n, NQ), MNat.add_left_comm(Q, 4n, Z)) : MNat.le(V.opens(first, Y), 4n+_)
          +hv : MNat.le(Vw, 1n+Z) = (
            %Equal.sym(Nat, 1n+Z, Nat.add(Cw, 1n+Nat.add(Ct, F)), MNat.add_succ_sym(Cw, Nat.add(Ct, F))) : MNat.le(Vw, _)
            MNat.le_trans(Vw, Nat.add(Cw, 1n+Vt), Nat.add(Cw, 1n+Nat.add(Ct, F)), vbound(w, True{}, 1n+Vt, vw), MNat.add_le_add_left(1n+Vt, 1n+Nat.add(Ct, F), Cw, vbound(Tr.ObjectOf{ts}, False{}, F, vt))))
          +hl : MNat.le(Y, 3n+X) = (
            %MNat.add_left_comm(ss, 2n, Z) : MNat.le(Y, 1n+_)
            MNat.add_le_add_left(1n+Vw, 2n+Z, ss, hv))
          +hq : MNat.le(1n+X, NQ) = MNat.add_le_add_right(1n+ss, Q, Z, text.bound(k))
          MNat.le_trans(V.opens(first, Y), 2n+Y, 8n+NQ, opens.le(first, Y),
            MNat.le_trans(Y, 3n+X, 6n+NQ, hl,
              MNat.le_trans(X, 1n+X, 3n+NQ, MNat.le_succ(X), MNat.le_trans(1n+X, NQ, 3n+NQ, hq, MNat.le_add_left(NQ, 3n)))))
