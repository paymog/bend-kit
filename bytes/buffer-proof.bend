# slice, append and concat on canonical buffers, through the copy model.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ./copy-model.bend as Copy
import ./buffer-contract.bend as Contract
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ./buffer-model.bend as Buffer
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./slice-proof.bend as Slice

def slice_model.tree(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Contract.right(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n)) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}), Slice.slice_bridge(len, t, start, n)) : {Contract.right(_) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}
  Slice.slice_str.tree(len, t, start, n, h, limit, hn, hu)

def slice_canonical.tree2(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.snd(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n))) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}), Slice.slice_bridge(len, t, start, n)) : {Bytes.canonical(Bytes.snd(_)) == True{} : Bool}
  Slice.slice_canonical.tree(len, t, start, n, h, limit, hn, hu)

def slice_model.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Contract.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_model.tree(len, t, start, n, ht, limit, hn, hu)
      %et : {Contract.right(Bytes.slice(Bytes.Bytes{len, _}, start, n)) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, _}), U32.to_nat(start)), U32.to_nat(n)) : String}
      proof

# slice copies the window String.take(String.drop(s, start), n) of a canonical buffer's bytes.
def slice_model(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Contract.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  slice_model.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

def slice_canonical.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Bytes.snd(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_canonical.tree2(len, t, start, n, ht, limit, hn, hu)
      %et : {Bytes.canonical(Bytes.snd(Bytes.slice(Bytes.Bytes{len, _}, start, n))) == True{} : Bool}
      proof

# slice of a canonical buffer is canonical.
def slice_canonical(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.snd(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  slice_canonical.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

def append_str.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Bytes.to_string(_) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}
  Ops.fst({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, Buffer.append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_canonical.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Bytes.canonical(_) == True{} : Bool}
  Ops.snd({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, Buffer.append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_model.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Bytes.to_string(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Bytes.to_string(Bytes.Bytes{la, xa}) ++ Bytes.to_string(Bytes.Bytes{lb, xb}) : String}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_str.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Bytes.to_string(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == Bytes.to_string(Bytes.Bytes{la, _}) ++ Bytes.to_string(Bytes.Bytes{lb, xb}) : String}
      %eb : {Bytes.to_string(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, ta)}) ++ Bytes.to_string(Bytes.Bytes{lb, _}) : String}
      proof

# On canonical buffers, append's bytes are the left bytes then the right bytes.
def append_model(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Bytes.to_string(Bytes.Bytes{la, xa}) ++ Bytes.to_string(Bytes.Bytes{lb, xb}) : String}:
  append_model.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

# append on two from_string buffers is ++ on their octets.
def canonical_append(+a: String, +b: String, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))) == Packed.mask(a) ++ Packed.mask(b) : String}:
  +la = Bytes.count(a, 0)
  +lb = Bytes.count(b, 0)
  +sum = Nat.add(String.length(a), String.length(b))
  +ha = MNat.lt_of_le_of_lt(Nat.add(String.length(a), 3n), Nat.add(sum, 3n), limit, MNat.add_le_add_right(String.length(a), sum, 3n, MNat.le_add_right(String.length(a), String.length(b))), hn)
  +hb = MNat.lt_of_le_of_lt(Nat.add(String.length(b), 3n), Nat.add(sum, 3n), limit, MNat.add_le_add_right(String.length(b), sum, 3n, MNat.le_add_left(String.length(b), String.length(a))), hn)
  +hc : MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit) = (
    %Equal.sym(Nat, U32.to_nat(la), String.length(a), Packed.canonical_length(a, limit, ha, hu)) : MNat.lt(Nat.add(Nat.add(_, U32.to_nat(lb)), 3n), limit)
    %Equal.sym(Nat, U32.to_nat(lb), String.length(b), Packed.canonical_length(b, limit, hb, hu)) : MNat.lt(Nat.add(Nat.add(String.length(a), _), 3n), limit)
    hn)
  Equal.trans(String, Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))), Bytes.to_string(Bytes.from_string(a)) ++ Bytes.to_string(Bytes.from_string(b)), Packed.mask(a) ++ Packed.mask(b),
    append_model(la, Bytes.from.go(a, Bytes.alloc(la), 0, 0), lb, Bytes.from.go(b, Bytes.alloc(lb), 0, 0), Reverse.canonical_from_string(a, limit, ha, hu), Reverse.canonical_from_string(b, limit, hb, hu), limit, hc, hu),
    (%Equal.sym(String, Bytes.to_string(Bytes.from_string(a)), Packed.mask(a), Packed.canonical_roundtrip(a, limit, ha, hu)) : {_ ++ Bytes.to_string(Bytes.from_string(b)) == Packed.mask(a) ++ Packed.mask(b) : String}
     %Equal.sym(String, Bytes.to_string(Bytes.from_string(b)), Packed.mask(b), Packed.canonical_roundtrip(b, limit, hb, hu)) : {Packed.mask(a) ++ _ == Packed.mask(a) ++ Packed.mask(b) : String}
     {==}))

def append_canonical.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_canonical.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == True{} : Bool}
      %eb : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == True{} : Bool}
      proof

# append of canonical buffers is canonical.
def append_canonical(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  append_canonical.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

# A list of buffers as (len, tree) pairs, so the proof can read it more than once.
def rl(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>) -> List<&1, Bytes.Bytes>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{Tuple{l, t}, r}:
      Con{Bytes.Bytes{l, Tree.reify(U32, t)}, rl(r)}

def ListSnap(-xs: List<&1, Bytes.Bytes>) -> Type:
  &ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>> -> {rl(ys) == xs : List<&1, Bytes.Bytes>} & Unit

def list_snap.con(+l: U32, -buf: Array<U32>, -t: List<&1, Bytes.Bytes>, sb: Tree.Snapshot(U32, buf), st: ListSnap(t)) -> ListSnap(Con{Bytes.Bytes{l, buf}, t}):
  match sb st:
    case Tuple{+tb, Tuple{+eb, ub}} Tuple{+ys, Tuple{+ey, uy}}:
      (Con{(l, tb), ys}, (
        %Equal.sym(Array<U32>, Tree.reify(U32, tb), buf, eb) : {Con{Bytes.Bytes{l, _}, rl(ys)} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        %Equal.sym(List<&1, Bytes.Bytes>, rl(ys), t, ey) : {Con{Bytes.Bytes{l, buf}, _} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        {==}), Unit{})

def list_snap(xs: List<&1, Bytes.Bytes>) -> ListSnap(xs):
  match xs:
    case Nil{}:
      (Nil{}, {==}, Unit{})
    case Con{x, t}:
      Bytes.Bytes{+l, buf} = x
      list_snap.con(l, buf, t, Tree.snapshot(U32, buf), list_snap(t))

def tsum(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> U32:
  match ys:
    case Nil{}:
      n
    case Con{Tuple{+l, t}, r}:
      tsum(r, U32.add(n, l))

def concat_total(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> {Bytes.concat.total(rl(ys), n) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +t}, +r}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(r), U32.add(n, l)), (rl(r), tsum(r, U32.add(n, l))), concat_total(r, U32.add(n, l))) : {Bytes.concat.total.con(Bytes.Bytes{l, Tree.reify(U32, t)}, _) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}
      {==}

def tsum_nat(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +h: MNat.lt(Nat.add(U32.to_nat(n), Contract.total(rl(ys))), limit)) -> {U32.to_nat(tsum(ys, n)) == Nat.add(U32.to_nat(n), Contract.total(rl(ys))) : Nat}:
  match ys:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), MNat.add_zero(U32.to_nat(n)))
    case Con{Tuple{+l, +t}, +r}:
      +nn = U32.to_nat(n)
      +ln = U32.to_nat(l)
      +rt = Contract.total(rl(r))
      +ea : {Nat.add(nn, Nat.add(ln, rt)) == Nat.add(Nat.add(nn, ln), rt) : Nat} = MNat.add_assoc_sym(nn, ln, rt)
      +h1 : MNat.lt(Nat.add(nn, ln), Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(Nat.add(nn, ln), limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(Nat.add(nn, ln), Nat.add(nn, Nat.add(ln, rt)), limit, (%Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea) : MNat.le(Nat.add(nn, ln), _); MNat.le_add_right(Nat.add(nn, ln), rt)), h), hu)
      +es = Lemmas.u32_add_nat(n, l, h1)
      +hr : MNat.lt(Nat.add(U32.to_nat(U32.add(n, l)), rt), limit) = (%Equal.sym(Nat, U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es) : MNat.lt(Nat.add(_, rt), limit); %ea : MNat.lt(_, limit); h)
      +ih = tsum_nat(r, U32.add(n, l), limit, hu, hr)
      Equal.trans(Nat, U32.to_nat(tsum(r, U32.add(n, l))), Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(nn, Nat.add(ln, rt)), ih,
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(Nat.add(nn, ln), rt), Nat.add(nn, Nat.add(ln, rt)), Equal.cong(Nat, Nat, k => Nat.add(k, rt), U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es), Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea)))

# What concat.go leaves behind after writing ys from prefix p on.
def GoOut(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String) -> Type:
  &t2: Tree.Tree<U32> -> {Bytes.concat.go(rl(ys), Tree.reify(U32, ot), at) == Tree.reify(U32, t2) : Array<U32>} & (Model.Shape3(d, t2) & ({Model.take_s(Nat.add(String.length(p), Contract.total(rl(ys))), Model.bytes_of(t2)) == p ++ Contract.cat(rl(ys)) : String} & Lane.Zero(Lane.drop_s(Nat.add(String.length(p), Contract.total(rl(ys))), Model.bytes_of(t2)))))

def go_close(+l: U32, +tb: Tree.Tree<U32>, +r: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, +px: String, +elx: {String.length(px) == U32.to_nat(l) : Nat}, +ex: {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String}, ih: GoOut(r, Packed.copy(l, tb, ot, 0, at), U32.add(at, l), d, p ++ px)) -> GoOut(Con{(l, tb), r}, ot, at, d, p):
  match ih:
    case Tuple{+t2, Tuple{+e1, Tuple{s2, Tuple{+e2, z2}}}}:
      +ln = U32.to_nat(l)
      +rt = Contract.total(rl(r))
      +rc = Contract.cat(rl(r))
      +pl = String.length(p)
      +ei : {Nat.add(String.length(p ++ px), rt) == Nat.add(pl, Nat.add(ln, rt)) : Nat} = Equal.trans(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(Nat.add(pl, ln), rt), Nat.add(pl, Nat.add(ln, rt)),
        Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(p ++ px), Nat.add(pl, ln), Equal.trans(Nat, String.length(p ++ px), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, elx))),
        MNat.add_assoc(pl, ln, rt))
      +ec : {(p ++ px) ++ rc == p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc) : String} = Equal.trans(String, (p ++ px) ++ rc, p ++ (px ++ rc), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), Packed.append_assoc(p, px, rc), Equal.cong(String, String, k => p ++ (k ++ rc), px, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), ex))
      (t2,
        ((%Equal.sym(Array<U32> & Array<U32>, Bytes.copy(l, Tree.reify(U32, tb), Tree.reify(U32, ot), 0, at), (Tree.reify(U32, tb), Tree.reify(U32, Packed.copy(l, tb, ot, 0, at))), Packed.copy_bridge(l, tb, ot, 0, at)) : {Bytes.concat.go(rl(r), Bytes.dst(_), U32.add(at, l)) == Tree.reify(U32, t2) : Array<U32>}
          e1),
         (s2,
          (Equal.trans(String, Model.take_s(Nat.add(pl, Nat.add(ln, rt)), Model.bytes_of(t2)), Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc),
             Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), Nat.add(pl, Nat.add(ln, rt)), Nat.add(String.length(p ++ px), rt), Equal.sym(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(pl, Nat.add(ln, rt)), ei)),
             Equal.trans(String, Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), (p ++ px) ++ rc, p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), e2, ec)),
           (%ei : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2)))))

def concat_go(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, hall: Contract.all_canonical(rl(ys)), hs: Model.Shape3(d, ot), +et: {Model.take_s(String.length(p), Model.bytes_of(ot)) == p : String}, z: Lane.Zero(Lane.drop_s(String.length(p), Model.bytes_of(ot))), +eat: {U32.to_nat(at) == String.length(p) : Nat}, +hd: MNat.lt(d, 31n), +cap: MNat.le(Nat.add(String.length(p), Contract.total(rl(ys))), Nat.mul(Lemmas.pow2(d), 4n)), +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(p), Contract.total(rl(ys))), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> GoOut(ys, ot, at, d, p):
  match ys:
    case Nil{}:
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      (ot, ({==}, (hs, (Equal.trans(String, Model.take_s(Nat.add(pl, 0n), bo), Model.take_s(pl, bo), p ++ SNil{}, Equal.cong(Nat, String, k => Model.take_s(k, bo), Nat.add(pl, 0n), pl, MNat.add_zero(pl)), Equal.trans(String, Model.take_s(pl, bo), p, p ++ SNil{}, et, Equal.sym(String, p ++ SNil{}, p, Packed.append_nil(p)))),
        (%MNat.add_zero_sym(pl) : Lane.Zero(Lane.drop_s(_, bo)); z)))))
    case Con{Tuple{+l, +tb}, +r}:
      (hx, hr) = hall
      (h1, hsr) = hs
      (h2, h3) = hsr
      +ln = U32.to_nat(l)
      +atn = U32.to_nat(at)
      +rt = Contract.total(rl(r))
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      +dl = Bytes.depth(Bytes.words(l))
      +hcl = Model.and_right(U32.is_le(l, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, tb), l), hx)
      +whole = Nat.add(pl, Nat.add(ln, rt))
      +hlw : MNat.le(ln, whole) = MNat.le_trans(ln, Nat.add(ln, rt), whole, MNat.le_add_right(ln, rt), MNat.le_add_left(Nat.add(ln, rt), pl))
      +hl : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(whole, 3n), limit, MNat.add_le_add_right(ln, whole, 3n, hlw), hn)
      +lnl : MNat.lt(ln, limit) = MNat.lt_of_le_of_lt(ln, Nat.add(ln, 3n), limit, MNat.le_add_right(ln, 3n), hl)
      +hpl : MNat.le(Nat.add(pl, ln), whole) = MNat.add_le_add_left(ln, Nat.add(ln, rt), pl, MNat.le_add_right(ln, rt))
      +pll : MNat.lt(Nat.add(pl, ln), limit) = MNat.lt_of_le_of_lt(Nat.add(pl, ln), Nat.add(whole, 3n), limit, MNat.le_trans(Nat.add(pl, ln), whole, Nat.add(whole, 3n), hpl, MNat.le_add_right(whole, 3n)), hn)
      +capl = Reverse.cap_of(l, limit, hl, hu)
      +cd : MNat.le(Nat.add(atn, ln), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, atn, pl, eat) : MNat.le(Nat.add(_, ln), Nat.mul(Lemmas.pow2(d), 4n)); MNat.le_trans(Nat.add(pl, ln), whole, Nat.mul(Lemmas.pow2(d), 4n), hpl, cap))
      +ud : MNat.lt(Nat.add(atn, ln), limit) = (%Equal.sym(Nat, atn, pl, eat) : MNat.lt(Nat.add(_, ln), limit); pll)
      +rr = Packed.copy(l, tb, ot, 0, at)
      +cm = Copy.copy_model(l, dl, d, tb, ot, 0, at, Reverse.shape_of_canon(dl, tb, l, hcl), h1, Reverse.depth_of(l, limit, hl, hu), hd, capl, cd, limit, hu, lnl, ud)
      +px = Model.take_s(ln, Model.bytes_of(tb))
      +lpx : {String.length(px) == ln : Nat} = Model.length_take(ln, Model.bytes_of(tb), (%Equal.sym(Nat, String.length(Model.bytes_of(tb)), Nat.mul(Lemmas.pow2(dl), 4n), Model.len_bytes(dl, tb, Reverse.shape_of_canon(dl, tb, l, hcl))) : MNat.le(ln, _); capl))
      +ex : {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String} = Equal.sym(String, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), px, Ops.str_tree(l, tb, Reverse.shape_of_canon(dl, tb, l, hcl), limit, hl, hu))
      +rest = Lane.drop_s(Nat.add(pl, ln), bo)
      +q = p ++ px
      +er : {Model.bytes_of(rr) == q ++ rest : String} = Equal.trans(String, Model.bytes_of(rr), Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), q ++ rest, cm,
        Equal.trans(String, Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(Nat, String, k => Model.take_s(k, bo) ++ (px ++ Lane.drop_s(Nat.add(k, String.length(px)), bo)), atn, pl, eat),
          Equal.trans(String, Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(String, String, k => k ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), Model.take_s(pl, bo), p, et),
            Equal.trans(String, p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ rest), q ++ rest, Equal.cong(Nat, String, k => p ++ (px ++ Lane.drop_s(Nat.add(pl, k), bo)), String.length(px), ln, lpx),
              Equal.sym(String, q ++ rest, p ++ (px ++ rest), Packed.append_assoc(p, px, rest))))))
      +lq : {String.length(q) == Nat.add(pl, ln) : Nat} = Equal.trans(Nat, String.length(q), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, lpx))
      +et2 : {Model.take_s(String.length(q), Model.bytes_of(rr)) == q : String} = Equal.trans(String, Model.take_s(String.length(q), Model.bytes_of(rr)), Model.take_s(String.length(q), q ++ rest), q, Equal.cong(String, String, k => Model.take_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.take_append_len(q, rest))
      +zrest : Lane.Zero(rest) = Ops.zero_rw(rest, Lane.drop_s(ln, Lane.drop_s(pl, bo)), Pad.drop_add(pl, ln, bo), Pad.zero_drop(ln, Lane.drop_s(pl, bo), z))
      z2 : Lane.Zero(Lane.drop_s(String.length(q), Model.bytes_of(rr))) = Ops.zero_rw(Lane.drop_s(String.length(q), Model.bytes_of(rr)), rest, Equal.trans(String, Lane.drop_s(String.length(q), Model.bytes_of(rr)), Lane.drop_s(String.length(q), q ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.drop_append_len(q, rest)), zrest)
      +eat2 : {U32.to_nat(U32.add(at, l)) == String.length(q) : Nat} = Equal.trans(Nat, U32.to_nat(U32.add(at, l)), Nat.add(atn, ln), String.length(q), Lemmas.u32_add_nat(at, l, MNat.lt_of_lt_of_le(Nat.add(atn, ln), limit, Lemmas.pow2(32n), ud, hu)),
        Equal.trans(Nat, Nat.add(atn, ln), Nat.add(pl, ln), String.length(q), Equal.cong(Nat, Nat, k => Nat.add(k, ln), atn, pl, eat), Equal.sym(Nat, String.length(q), Nat.add(pl, ln), lq)))
      +ew : {Nat.add(String.length(q), rt) == whole : Nat} = Equal.trans(Nat, Nat.add(String.length(q), rt), Nat.add(Nat.add(pl, ln), rt), whole, Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(q), Nat.add(pl, ln), lq), MNat.add_assoc(pl, ln, rt))
      +cap2 : MNat.le(Nat.add(String.length(q), rt), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); cap)
      +hn2 : MNat.lt(Nat.add(Nat.add(String.length(q), rt), 3n), limit) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.lt(Nat.add(_, 3n), limit); hn)
      ih = concat_go(r, rr, U32.add(at, l), d, q, hr, Model.triple(d, rr, Packed.copy_shape(d, l, tb, ot, 0, at, h2)), et2, z2, eat2, hd, cap2, limit, hn2, hu)
      go_close(l, tb, r, ot, at, d, p, px, lpx, ex, ih)

def concat_close(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +en: {U32.to_nat(n) == Contract.total(rl(ys)) : Nat}, +hnn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), go: GoOut(ys, Packed.fresh(Bytes.depth(Bytes.words(n))), 0, Bytes.depth(Bytes.words(n)), SNil{})) -> {Bytes.to_string(Bytes.concat.of((rl(ys), n))) == Contract.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of((rl(ys), n))) == True{} : Bool}:
  match go:
    case Tuple{+t2, Tuple{+e1, Tuple{Tuple{s2a, Tuple{s2b, s2c}}, Tuple{+e2, z2}}}}:
      +d = Bytes.depth(Bytes.words(n))
      +tn = Contract.total(rl(ys))
      ((%Packed.fresh_bridge(d) : {Bytes.to_string(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == Contract.cat(rl(ys)) : String}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.to_string(Bytes.Bytes{n, _}) == Contract.cat(rl(ys)) : String}
        Equal.trans(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t2)}), Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Contract.cat(rl(ys)), Ops.str_tree(n, t2, s2a, limit, hnn, hu),
          Equal.trans(String, Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Model.take_s(tn, Model.bytes_of(t2)), Contract.cat(rl(ys)), Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), U32.to_nat(n), tn, en), e2))),
       (%Packed.fresh_bridge(d) : {Bytes.canonical(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == True{} : Bool}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.canonical(Bytes.Bytes{n, _}) == True{} : Bool}
        Reverse.canonical_tree(n, t2, limit, hnn, hu, s2b, (%Equal.sym(Nat, U32.to_nat(n), tn, en) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2))))

def concat_tree(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +limit: Nat, hall: Contract.all_canonical(rl(ys)), +hn: MNat.lt(Nat.add(Contract.total(rl(ys)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.concat(rl(ys))) == Contract.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}:
  +tn = Contract.total(rl(ys))
  +n = tsum(ys, 0)
  +tl : MNat.lt(tn, limit) = MNat.lt_of_le_of_lt(tn, Nat.add(tn, 3n), limit, MNat.le_add_right(tn, 3n), hn)
  +en = tsum_nat(ys, 0, limit, hu, tl)
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), tn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +d = Bytes.depth(Bytes.words(n))
  +cap : MNat.le(Nat.add(0n, tn), Nat.mul(Lemmas.pow2(d), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); Reverse.cap_of(n, limit, hnn, hu))
  go = concat_go(ys, Packed.fresh(d), 0, d, SNil{}, hall, Model.triple(d, Packed.fresh(d), Packed.fresh_shape(d)), {==}, Pad.zero_fresh(d), {==}, Reverse.depth_of(n, limit, hnn, hu), cap, limit, hn, hu)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(ys), 0), (rl(ys), n), concat_total(ys, 0)) : {Bytes.to_string(Bytes.concat.of(_)) == Contract.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of(_)) == True{} : Bool}
  concat_close(ys, n, limit, hu, en, hnn, go)

def concat_model.snap(-xs: List<&1, Bytes.Bytes>, valid: Contract.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Contract.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Bytes.to_string(Bytes.concat(xs)) == Contract.cat(xs) : String}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Contract.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Contract.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Contract.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Contract.total(_), 3n), limit); hn)
      +pr = Ops.fst({Bytes.to_string(Bytes.concat(rl(ys))) == Contract.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Bytes.to_string(Bytes.concat(_)) == Contract.cat(_) : String}
      pr

# concat's bytes are the pieces' bytes in order.
def concat_model(xs: List<&1, Bytes.Bytes>, valid: Contract.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Contract.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.concat(xs)) == Contract.cat(xs) : String}:
  concat_model.snap(xs, valid, limit, hn, hu, list_snap(xs))

def concat_canonical.snap(-xs: List<&1, Bytes.Bytes>, valid: Contract.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Contract.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Contract.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Contract.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Contract.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Contract.total(_), 3n), limit); hn)
      +pr = Ops.snd({Bytes.to_string(Bytes.concat(rl(ys))) == Contract.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Bytes.canonical(Bytes.concat(_)) == True{} : Bool}
      pr

# concat of canonical buffers is canonical.
def concat_canonical(xs: List<&1, Bytes.Bytes>, valid: Contract.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Contract.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  concat_canonical.snap(xs, valid, limit, hn, hu, list_snap(xs))
