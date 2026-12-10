import Base
import ./json.bend as Json
import ./LAWS.bend as Laws
import ./scan-proof.bend as Scan
import ./string-proof.bend as Text
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ./writer-proof.bend as Writer
import ./value-step-proof.bend as Seg
import ./value-lead-proof.bend as Step
import ./size-proof.bend as Size
import ./roundtrip-proof.bend as RT
import ./number-scan-proof.bend as NumScan
import ./value-scan-proof.bend as V
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as LocalBytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

# Each payload of a model fits a U32 length.
def Small(v: Tr.Value, +P: Nat) -> Data:
  match v:
    case Tr.Leaf{Tr.SNumber{s}}:
      MNat.lt(Nat.add(List.length(&2, U32, s), 3n), P)
    case Tr.Leaf{Tr.SText{s}}:
      MNat.lt(Nat.add(List.length(&2, U32, s), 3n), P)
    case Tr.Leaf{l}:
      Unit
    case Tr.ArrayOf{Nil{}}:
      Unit
    case Tr.ArrayOf{h <> t}:
      Sigma<&2, &2, Small(h, P), x => Small(Tr.ArrayOf{t}, P)>
    case Tr.ObjectOf{Nil{}}:
      Unit
    case Tr.ObjectOf{Tr.Field{k, h} <> t}:
      Sigma<&2, &2, MNat.lt(Nat.add(List.length(&2, U32, k), 3n), P), x => Sigma<&2, &2, Small(h, P), y => Small(Tr.ObjectOf{t}, P)>>

# A valid model of v.
def Rep(-v: Json.Val, +P: Nat) -> Type:
  &m: Tr.Value -> {Model.reify(m) == v : Json.Val} & Wire.Value.valid(m) & Model.payloads(m) & Small(m, P)

def ArrModel(-t: List<&1, Json.Val>, +P: Nat) -> Type:
  &ts: List<&2, Tr.Value> -> {Model.reify(Tr.ArrayOf{ts}) == Json.Arr{t} : Json.Val} & Wire.Value.valid(Tr.ArrayOf{ts}) & Model.payloads(Tr.ArrayOf{ts}) & Small(Tr.ArrayOf{ts}, P)

def ObjModel(-t: List<&1, Bytes.Bytes & Json.Val>, +P: Nat) -> Type:
  &fs: List<&2, Tr.Field> -> {Model.reify(Tr.ObjectOf{fs}) == Json.Obj{t} : Json.Val} & Wire.Value.valid(Tr.ObjectOf{fs}) & Model.payloads(Tr.ObjectOf{fs}) & Small(Tr.ObjectOf{fs}, P)

def is.arr(v: Json.Val) -> Type:
  match v:
    case Json.Arr{xs}:
      Unit
    case Json.Null{}:
      Empty
    case Json.Flag{b}:
      Empty
    case Json.Num{s}:
      Empty
    case Json.Str{s}:
      Empty
    case Json.Obj{kvs}:
      Empty

def is.obj(v: Json.Val) -> Type:
  match v:
    case Json.Obj{kvs}:
      Unit
    case Json.Null{}:
      Empty
    case Json.Flag{b}:
      Empty
    case Json.Num{s}:
      Empty
    case Json.Str{s}:
      Empty
    case Json.Arr{xs}:
      Empty

def arr.clash(-x: Json.Val, -t: List<&1, Json.Val>, e: {x == Json.Arr{t} : Json.Val}) -> is.arr(x):
  %Equal.sym(Json.Val, x, Json.Arr{t}, e) : is.arr(_)
  Unit{}

def obj.clash(-x: Json.Val, -t: List<&1, Bytes.Bytes & Json.Val>, e: {x == Json.Obj{t} : Json.Val}) -> is.obj(x):
  %Equal.sym(Json.Val, x, Json.Obj{t}, e) : is.obj(_)
  Unit{}

# A model whose value is an array is an array model.
def as.array(+m: Tr.Value, -t: List<&1, Json.Val>, +e: {Model.reify(m) == Json.Arr{t} : Json.Val}, +valid: Wire.Value.valid(m), +pay: Model.payloads(m), +P: Nat, +sm: Small(m, P)) -> ArrModel(t, P):
  match m:
    case Tr.ArrayOf{+ts}:
      (ts, (e, (valid, (pay, sm))))
    case Tr.Leaf{Tr.SNull{}}:
      Empty.absurd(ArrModel(t, P), arr.clash(Json.Null{}, t, e))
    case Tr.Leaf{Tr.SFlag{+b}}:
      Empty.absurd(ArrModel(t, P), arr.clash(Json.Flag{b}, t, e))
    case Tr.Leaf{Tr.SNumber{+s}}:
      Empty.absurd(ArrModel(t, P), arr.clash(Json.Num{Model.pack(s)}, t, e))
    case Tr.Leaf{Tr.SText{+s}}:
      Empty.absurd(ArrModel(t, P), arr.clash(Json.Str{Model.pack(s)}, t, e))
    case Tr.ObjectOf{+fs}:
      Empty.absurd(ArrModel(t, P), arr.clash(Json.Obj{Step.fields(fs)}, t, Equal.trans(Json.Val, Json.Obj{Step.fields(fs)}, Model.reify(Tr.ObjectOf{fs}), Json.Arr{t}, Equal.sym(Json.Val, Model.reify(Tr.ObjectOf{fs}), Json.Obj{Step.fields(fs)}, Step.reify.object(fs)), e)))

def as.object(+m: Tr.Value, -t: List<&1, Bytes.Bytes & Json.Val>, +e: {Model.reify(m) == Json.Obj{t} : Json.Val}, +valid: Wire.Value.valid(m), +pay: Model.payloads(m), +P: Nat, +sm: Small(m, P)) -> ObjModel(t, P):
  match m:
    case Tr.ObjectOf{+fs}:
      (fs, (e, (valid, (pay, sm))))
    case Tr.Leaf{Tr.SNull{}}:
      Empty.absurd(ObjModel(t, P), obj.clash(Json.Null{}, t, e))
    case Tr.Leaf{Tr.SFlag{+b}}:
      Empty.absurd(ObjModel(t, P), obj.clash(Json.Flag{b}, t, e))
    case Tr.Leaf{Tr.SNumber{+s}}:
      Empty.absurd(ObjModel(t, P), obj.clash(Json.Num{Model.pack(s)}, t, e))
    case Tr.Leaf{Tr.SText{+s}}:
      Empty.absurd(ObjModel(t, P), obj.clash(Json.Str{Model.pack(s)}, t, e))
    case Tr.ArrayOf{+ts}:
      Empty.absurd(ObjModel(t, P), obj.clash(Json.Arr{Step.vals(ts)}, t, Equal.trans(Json.Val, Json.Arr{Step.vals(ts)}, Model.reify(Tr.ArrayOf{ts}), Json.Obj{t}, Equal.sym(Json.Val, Model.reify(Tr.ArrayOf{ts}), Json.Arr{Step.vals(ts)}, Step.reify.array(ts)), e)))

def num.rep(-s: Bytes.Bytes, +P: Nat, ok: Laws.Number(s, P)) -> Rep(Json.Num{s}, P):
  match ok:
    case Tuple{+xs, Tuple{e, Tuple{octs, Tuple{nv, small}}}}:
      (Tr.Leaf{Tr.SNumber{xs}}, ((%e : {Json.Num{Model.pack(xs)} == Json.Num{_} : Json.Val}; {==}), (nv, (octs, small))))

def str.rep(-s: Bytes.Bytes, +P: Nat, ok: Laws.Text(s, P)) -> Rep(Json.Str{s}, P):
  match ok:
    case Tuple{+xs, Tuple{e, Tuple{tv, small}}}:
      (Tr.Leaf{Tr.SText{xs}}, ((%e : {Json.Str{Model.pack(xs)} == Json.Str{_} : Json.Val}; {==}), (Unit{}, (tv, small))))

def arr.cons(+mh: Tr.Value, -h: Json.Val, -t: List<&1, Json.Val>, +eh: {Model.reify(mh) == h : Json.Val}, +vh: Wire.Value.valid(mh), +ph: Model.payloads(mh), +P: Nat, +sh: Small(mh, P), a: ArrModel(t, P)) -> Rep(Json.Arr{h <> t}, P):
  match a:
    case Tuple{+ts, Tuple{e, Tuple{vt, Tuple{pt, st}}}}:
      +m = {Tr.ArrayOf{mh <> ts} : Tr.Value}
      +eq : {Model.reify(m) == Json.Arr{h <> t} : Json.Val} = (
        %eh : {Model.array.cons(Model.reify(mh), Model.reify(Tr.ArrayOf{ts})) == Model.array.cons(_, Json.Arr{t}) : Json.Val}
        %e : {Model.array.cons(Model.reify(mh), Model.reify(Tr.ArrayOf{ts})) == Model.array.cons(Model.reify(mh), _) : Json.Val}
        {==})
      (m, (eq, ((vh, vt), ((ph, pt), (sh, st)))))

def arr.join(-h: Json.Val, -t: List<&1, Json.Val>, +P: Nat, rh: Rep(h, P), rt: Rep(Json.Arr{t}, P)) -> Rep(Json.Arr{h <> t}, P):
  match rh rt:
    case Tuple{+mh, Tuple{eh, Tuple{vh, Tuple{ph, sh}}}} Tuple{+mt, Tuple{et, Tuple{vt, Tuple{pt, st}}}}:
      arr.cons(mh, h, t, eh, vh, ph, P, sh, as.array(mt, t, et, vt, pt, P, st))

def obj.cons(+xk: List<&2, U32>, +mh: Tr.Value, -k: Bytes.Bytes, -h: Json.Val, -t: List<&1, Bytes.Bytes & Json.Val>, +ek: {Model.pack(xk) == k : Bytes.Bytes}, +tk: Model.Text.valid(xk), +P: Nat, +sk: MNat.lt(Nat.add(List.length(&2, U32, xk), 3n), P),
  +eh: {Model.reify(mh) == h : Json.Val}, +vh: Wire.Value.valid(mh), +ph: Model.payloads(mh), +sh: Small(mh, P), a: ObjModel(t, P)) -> Rep(Json.Obj{(k, h) <> t}, P):
  match a:
    case Tuple{+fs, Tuple{e, Tuple{vt, Tuple{pt, st}}}}:
      +m = {Tr.ObjectOf{Tr.Field{xk, mh} <> fs} : Tr.Value}
      +eq : {Model.reify(m) == Json.Obj{(k, h) <> t} : Json.Val} = (
        %ek : {Model.object.cons(Model.pack(xk), Model.reify(mh), Model.reify(Tr.ObjectOf{fs})) == Model.object.cons(_, h, Json.Obj{t}) : Json.Val}
        %eh : {Model.object.cons(Model.pack(xk), Model.reify(mh), Model.reify(Tr.ObjectOf{fs})) == Model.object.cons(Model.pack(xk), _, Json.Obj{t}) : Json.Val}
        %e : {Model.object.cons(Model.pack(xk), Model.reify(mh), Model.reify(Tr.ObjectOf{fs})) == Model.object.cons(Model.pack(xk), Model.reify(mh), _) : Json.Val}
        {==})
      (m, (eq, ((vh, vt), ((tk, (ph, pt)), (sk, (sh, st))))))

def obj.join(-k: Bytes.Bytes, -h: Json.Val, -t: List<&1, Bytes.Bytes & Json.Val>, +P: Nat, okk: Laws.Text(k, P), rh: Rep(h, P), rt: Rep(Json.Obj{t}, P)) -> Rep(Json.Obj{(k, h) <> t}, P):
  match okk rh rt:
    case Tuple{+xk, Tuple{ek, Tuple{tk, sk}}} Tuple{+mh, Tuple{eh, Tuple{vh, Tuple{ph, sh}}}} Tuple{+mt, Tuple{et, Tuple{vt, Tuple{pt, st}}}}:
      obj.cons(xk, mh, k, h, t, ek, tk, P, sk, eh, vh, ph, sh, as.object(mt, t, et, vt, pt, P, st))

# Every valid value has a valid model.
def bridge(v: Json.Val, +P: Nat, ok: Laws.Valid(v, P)) -> Rep(v, P):
  match v:
    case Json.Null{}:
      (Tr.Leaf{Tr.SNull{}}, ({==}, (Unit{}, (Unit{}, Unit{}))))
    case Json.Flag{+b}:
      (Tr.Leaf{Tr.SFlag{b}}, ({==}, (Unit{}, (Unit{}, Unit{}))))
    case Json.Num{s}:
      num.rep(s, P, ok)
    case Json.Str{s}:
      str.rep(s, P, ok)
    case Json.Arr{Nil{}}:
      (Tr.ArrayOf{Nil{}}, ({==}, (Unit{}, (Unit{}, Unit{}))))
    case Json.Arr{h <> t}:
      match ok:
        case Tuple{oh, ot}:
          arr.join(h, t, P, bridge(h, P, oh), bridge(Json.Arr{t}, P, ot))
    case Json.Obj{Nil{}}:
      (Tr.ObjectOf{Nil{}}, ({==}, (Unit{}, (Unit{}, Unit{}))))
    case Json.Obj{(k, h) <> t}:
      match ok:
        case Tuple{okk, Tuple{oh, ot}}:
          obj.join(k, h, t, P, okk, bridge(h, P, oh), bridge(Json.Obj{t}, P, ot))

# The size bound covers the model encoding
# ----------------------------------------

def blen.pack(+xs: List<&2, U32>, +P: Nat, +hu: MNat.le(P, Lemmas.pow2(32n)), +h: MNat.lt(Nat.add(Scan.len(xs), 3n), P)) -> {Laws.blen(Model.pack(xs)) == Scan.len(xs) : Nat}:
  +S = Model.byte.text(xs)
  +hS : MNat.lt(Nat.add(String.length(S), 3n), P) = (%Equal.sym(Nat, String.length(S), Scan.len(xs), Seg.text.len(xs)) : MNat.lt(Nat.add(_, 3n), P); h)
  %Writer.count.same(S, 0) : {U32.to_nat(_) == Scan.len(xs) : Nat}
  Equal.trans(Nat, U32.to_nat(LocalBytes.count(S, 0)), String.length(S), Scan.len(xs), Packed.canonical_length(S, P, hS, hu), Seg.text.len(xs))

def ctl.len(hex: Bool, +code: U32, +c: U32, +X: List<&2, U32>) -> MNat.le(Scan.len(Text.emit.control.of(hex, code, c, X)), 6n+Scan.len(X)):
  match hex:
    case True{}:
      MNat.le_refl(6n+Scan.len(X))
    case False{}:
      MNat.le_add_left(Scan.len(X), 4n)

def emit.len(r: Json.Escape, +c: U32, +X: List<&2, U32>) -> MNat.le(Scan.len(Text.emit.of(r, c, X)), 6n+Scan.len(X)):
  match r:
    case Json.Quote{}:
      MNat.le_add_left(Scan.len(X), 4n)
    case Json.Backslash{}:
      MNat.le_add_left(Scan.len(X), 4n)
    case Json.Raw{}:
      MNat.le_add_left(Scan.len(X), 5n)
    case Json.Control{}:
      ctl.len(U32.is_eq(Json.escape.control.code(c), 117), Json.escape.control.code(c), c, X)

def body.len(+s: List<&2, U32>) -> MNat.le(Scan.len(Text.quoted.body(s, Nil{})), 1n+Nat.mul(Scan.len(s), 6n)):
  match s:
    case Nil{}:
      {==}
    case +c <> +t:
      +B = Text.quoted.body(t, Nil{})
      MNat.le_trans(Scan.len(Text.emit(c, B)), 6n+Scan.len(B), 7n+Nat.mul(Scan.len(t), 6n), emit.len(Json.escape.role(c), c, B), body.len(t))

def punct.len(first: Bool, +o: Tr.Token, +X: List<&2, U32>, +ho: {Scan.len(Wire.emit.token(o, X)) == 1n+Scan.len(X) : Nat}) -> {Scan.len(Wire.emit.token(Tr.punct(first, o), X)) == 1n+Scan.len(X) : Nat}:
  match first:
    case True{}:
      ho
    case False{}:
      {==}

def lenb(+m: Tr.Value, +first: Bool, +P: Nat, +hu: MNat.le(P, Lemmas.pow2(32n)), +sm: Small(m, P)) -> MNat.le(Scan.len(Wire.render(Tr.emit(m, first, Nil{}))), Laws.size(Model.reify(m))):
  match m:
    case Tr.Leaf{Tr.SNull{}}:
      {==}
    case Tr.Leaf{Tr.SFlag{True{}}}:
      {==}
    case Tr.Leaf{Tr.SFlag{False{}}}:
      {==}
    case Tr.Leaf{Tr.SNumber{+s}}:
      %Equal.sym(Nat, Laws.blen(Model.pack(s)), Scan.len(s), blen.pack(s, P, hu, sm)) : MNat.le(Scan.len(List.append(&2, U32, s, Nil{})), _)
      %Equal.sym(List<&2, U32>, List.append(&2, U32, s, Nil{}), s, MList.append_nil(&2, U32, s)) : MNat.le(Scan.len(_), Scan.len(s))
      MNat.le_refl(Scan.len(s))
    case Tr.Leaf{Tr.SText{+s}}:
      %Equal.sym(Nat, Laws.blen(Model.pack(s)), Scan.len(s), blen.pack(s, P, hu, sm)) : MNat.le(Scan.len(Text.quoted(s, Nil{})), 2n+Nat.mul(_, 6n))
      body.len(s)
    case Tr.ArrayOf{Nil{}}:
      match first:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tr.ArrayOf{+h <> +ts}:
      match sm:
        case Tuple{+sh, +st}:
          +src = Tr.emit(Tr.ArrayOf{ts}, False{}, Nil{})
          +X = Wire.render(Tr.emit(h, True{}, src))
          +A = Wire.render(Tr.emit(h, True{}, Nil{}))
          +B = Wire.render(src)
          +L = Scan.len(Wire.emit.token(Tr.punct(first, Tr.BeginArray{}), X))
          +rhs : Nat = 1n+Nat.add(Laws.size(Model.reify(h)), Laws.size(Model.reify(Tr.ArrayOf{ts})))
          %Equal.sym(Json.Val, Model.reify(Tr.ArrayOf{h <> ts}), Json.Arr{Step.vals(h <> ts)}, Step.reify.array(h <> ts)) : MNat.le(L, Laws.size(_))
          %Step.reify.array(ts) : MNat.le(L, 1n+Nat.add(Laws.size(Model.reify(h)), Laws.size(_)))
          %Equal.sym(Nat, L, 1n+Scan.len(X), punct.len(first, Tr.BeginArray{}, X, {==})) : MNat.le(_, rhs)
          %Equal.sym(List<&2, U32>, X, List.append(&2, U32, A, B), Seg.frag(h, True{}, src)) : MNat.le(1n+Scan.len(_), rhs)
          %Equal.sym(Nat, Scan.len(List.append(&2, U32, A, B)), Nat.add(Scan.len(A), Scan.len(B)), Scan.len.append(A, B)) : MNat.le(1n+_, rhs)
          MNat.add_le_add(Scan.len(A), Scan.len(B), Laws.size(Model.reify(h)), Laws.size(Model.reify(Tr.ArrayOf{ts})), lenb(h, True{}, P, hu, sh), lenb(Tr.ArrayOf{ts}, False{}, P, hu, st))
    case Tr.ObjectOf{Nil{}}:
      match first:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts}:
      match sm:
        case Tuple{+sk, Tuple{+sw, +st}}:
          +src = Tr.emit(Tr.ObjectOf{ts}, False{}, Nil{})
          +R = Wire.render(Tr.emit(w, True{}, src))
          +A = Wire.render(Tr.emit(w, True{}, Nil{}))
          +B = Wire.render(src)
          +Q0 = Text.quoted(k, Nil{})
          +Q = Text.quoted(k, 58 <> R)
          +L = Scan.len(Wire.emit.token(Tr.punct(first, Tr.BeginObject{}), Q))
          +sz = Nat.add(Laws.size(Model.reify(w)), Laws.size(Model.reify(Tr.ObjectOf{ts})))
          +rhs : Nat = 1n+Nat.add(2n+Nat.mul(Scan.len(k), 6n), 1n+sz)
          %Equal.sym(Json.Val, Model.reify(Tr.ObjectOf{Tr.Field{k, w} <> ts}), Json.Obj{Step.fields(Tr.Field{k, w} <> ts)}, Step.reify.object(Tr.Field{k, w} <> ts)) : MNat.le(L, Laws.size(_))
          %Step.reify.object(ts) : MNat.le(L, 1n+Nat.add(2n+Nat.mul(Laws.blen(Model.pack(k)), 6n), 1n+Nat.add(Laws.size(Model.reify(w)), Laws.size(_))))
          %Equal.sym(Nat, Laws.blen(Model.pack(k)), Scan.len(k), blen.pack(k, P, hu, sk)) : MNat.le(L, 1n+Nat.add(2n+Nat.mul(_, 6n), 1n+sz))
          %Equal.sym(Nat, L, 1n+Scan.len(Q), punct.len(first, Tr.BeginObject{}, Q, {==})) : MNat.le(_, rhs)
          %Equal.sym(List<&2, U32>, Q, List.append(&2, U32, Q0, 58 <> R), Seg.quoted.app(k, 58 <> R)) : MNat.le(1n+Scan.len(_), rhs)
          %Equal.sym(Nat, Scan.len(List.append(&2, U32, Q0, 58 <> R)), Nat.add(Scan.len(Q0), Scan.len(58 <> R)), Scan.len.append(Q0, 58 <> R)) : MNat.le(1n+_, rhs)
          %Equal.sym(List<&2, U32>, R, List.append(&2, U32, A, B), Seg.frag(w, True{}, src)) : MNat.le(1n+Nat.add(Scan.len(Q0), 1n+Scan.len(_)), rhs)
          %Equal.sym(Nat, Scan.len(List.append(&2, U32, A, B)), Nat.add(Scan.len(A), Scan.len(B)), Scan.len.append(A, B)) : MNat.le(1n+Nat.add(Scan.len(Q0), 1n+_), rhs)
          MNat.add_le_add(Scan.len(Q0), 1n+Nat.add(Scan.len(A), Scan.len(B)), 2n+Nat.mul(Scan.len(k), 6n), 1n+sz, body.len(k),
            MNat.add_le_add(Scan.len(A), Scan.len(B), Laws.size(Model.reify(w)), Laws.size(Model.reify(Tr.ObjectOf{ts})), lenb(w, True{}, P, hu, sw), lenb(Tr.ObjectOf{ts}, False{}, P, hu, st)))

# The law, for any limit at 2^32, under the chosen parser configuration.
def finish.with(-v: Json.Val, +P: Nat, r: Rep(v, P), +hu: MNat.le(P, Lemmas.pow2(32n)), +fits: MNat.lt(Nat.add(Laws.size(v), 3n), P), +cfg: NumScan.Config,
  depth: @+m: Tr.Value -> {Model.reify(m) == v : Json.Val} -> V.Depth(m, cfg, 0)) ->
  {RT.parse(cfg, Json.encode.bytes(v)) == Some{v} : Maybe<&1, Json.Val>}:
  match r:
    case Tuple{+m, Tuple{e0, Tuple{v0, Tuple{p0, s0}}}}:
      +e : {Model.reify(m) == v : Json.Val} = e0
      +valid : Wire.Value.valid(m) = v0
      +pay : Model.payloads(m) = p0
      +sm : Small(m, P) = s0
      +E = Wire.encode(m)
      +fits2 : MNat.lt(Nat.add(Laws.size(Model.reify(m)), 3n), P) = (%Equal.sym(Json.Val, Model.reify(m), v, e) : MNat.lt(Nat.add(Laws.size(_), 3n), P); fits)
      +sz : MNat.lt(Nat.add(Scan.len(E), 3n), P) = Size.shrink(Scan.len(E), Laws.size(Model.reify(m)), P, lenb(m, True{}, P, hu, sm), fits2)
      %e : {RT.parse(cfg, Json.encode.bytes(_)) == Some{v} : Maybe<&1, Json.Val>}
      %e : {RT.parse(cfg, Json.encode.bytes(Model.reify(m))) == Some{_} : Maybe<&1, Json.Val>}
      RT.model.roundtrip(m, valid, pay, P, hu, sz, cfg, depth(m, e))

def finish(-v: Json.Val, +P: Nat, r: Rep(v, P), +hu: MNat.le(P, Lemmas.pow2(32n)), +fits: MNat.lt(Nat.add(Laws.size(v), 3n), P)) ->
  {Json.parse.bytes(Json.encode.bytes(v)) == Some{v} : Maybe<&1, Json.Val>}:
  finish.with(v, P, r, hu, fits, NumScan.Loose{}, +m => e => V.loose(m, 0))

# The strict parser checks the cap even for empty containers.
def Within(v: Json.Val, +cap: U32, +d: U32) -> Type:
  match v:
    case Json.Arr{Nil{}}:
      {U32.is_lt(d, cap) == True{} : Bool}
    case Json.Arr{h <> t}:
      {U32.is_lt(d, cap) == True{} : Bool} & Within(h, cap, U32.add(d, 1)) & Within(Json.Arr{t}, cap, d)
    case Json.Obj{Nil{}}:
      {U32.is_lt(d, cap) == True{} : Bool}
    case Json.Obj{(k, h) <> t}:
      {U32.is_lt(d, cap) == True{} : Bool} & Within(h, cap, U32.add(d, 1)) & Within(Json.Obj{t}, cap, d)
    case _:
      Unit

def depth.parts(-A: Type, -B: Type, -C: Type, -D: Type, -E: Type, h: A & B & C, head: B -> D, tail: C -> E) -> A & D & E:
  match h:
    case Tuple{guard, Tuple{b, c}}:
      (guard, (head(b), tail(c)))

def depth.model(+m: Tr.Value, +cap: U32, +d: U32, h: Within(Model.reify(m), cap, d)) -> V.Depth(m, NumScan.Strict{cap}, d):
  match m:
    case Tr.Leaf{l}:
      Unit{}
    case Tr.ArrayOf{Nil{}}:
      h
    case Tr.ArrayOf{+x <> +xs}:
      sh : Within(Json.Arr{Model.reify(x) <> Step.vals(xs)}, cap, d) = (%Step.reify.array(x <> xs) : Within(_, cap, d); h)
      depth.parts({U32.is_lt(d, cap) == True{} : Bool}, Within(Model.reify(x), cap, U32.add(d, 1)), Within(Json.Arr{Step.vals(xs)}, cap, d),
        V.Depth(x, NumScan.Strict{cap}, U32.add(d, 1)), V.Depth(Tr.ArrayOf{xs}, NumScan.Strict{cap}, d), sh,
        a => depth.model(x, cap, U32.add(d, 1), a),
        b => depth.model(Tr.ArrayOf{xs}, cap, d, (%Equal.sym(Json.Val, Model.reify(Tr.ArrayOf{xs}), Json.Arr{Step.vals(xs)}, Step.reify.array(xs)) : Within(_, cap, d); b)))
    case Tr.ObjectOf{Nil{}}:
      h
    case Tr.ObjectOf{Tr.Field{+k, +x} <> +xs}:
      sh : Within(Json.Obj{(Model.pack(k), Model.reify(x)) <> Step.fields(xs)}, cap, d) = (%Step.reify.object(Tr.Field{k, x} <> xs) : Within(_, cap, d); h)
      depth.parts({U32.is_lt(d, cap) == True{} : Bool}, Within(Model.reify(x), cap, U32.add(d, 1)), Within(Json.Obj{Step.fields(xs)}, cap, d),
        V.Depth(x, NumScan.Strict{cap}, U32.add(d, 1)), V.Depth(Tr.ObjectOf{xs}, NumScan.Strict{cap}, d), sh,
        a => depth.model(x, cap, U32.add(d, 1), a),
        b => depth.model(Tr.ObjectOf{xs}, cap, d, (%Equal.sym(Json.Val, Model.reify(Tr.ObjectOf{xs}), Json.Obj{Step.fields(xs)}, Step.reify.object(xs)) : Within(_, cap, d); b)))

def strict.rep(-v: Json.Val, +cap: U32, +P: Nat, hu: MNat.le(P, Lemmas.pow2(32n)), r: Rep(v, P), fits: MNat.lt(Nat.add(Laws.size(v), 3n), P), h: Within(v, cap, 0)) ->
  {Json.parse.strict.bytes(Json.encode.bytes(v), cap) == Some{v} : Maybe<&1, Json.Val>}:
  finish.with(v, P, r, hu, fits, NumScan.Strict{cap}, +m => e =>
    depth.model(m, cap, 0, (%Equal.sym(Json.Val, Model.reify(m), v, e) : Within(_, cap, 0); h)))

def strict(v: Json.Val, +cap: U32, +P: Nat, hu: MNat.le(P, Lemmas.pow2(32n)), ok: Laws.Valid(v, P), fits: MNat.lt(Nat.add(Laws.size(v), 3n), P), h: Within(v, cap, 0)) ->
  {Json.parse.strict.bytes(Json.encode.bytes(v), cap) == Some{v} : Maybe<&1, Json.Val>}:
  strict.rep(v, cap, P, hu, bridge(v, P, ok), fits, h)
