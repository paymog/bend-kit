import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ./protobuf.bend as P
import ./state-view-proof.bend as S
import ./field-wire-proof.bend as Field
import ./decode-trace-proof.bend as Trace
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W

def size(+fs: List<&2, S.FieldView>) -> Nat:
  String.length(Field.bytes(fs))

def wire(f: S.FieldView) -> String:
  match f:
    case S.FVarint{n, w}: Field.tag(n, 0) ++ Varint.wire(w)
    case S.FFixed32{n, w}: Field.tag(n, 5) ++ Lane.lanes(4n, w)
    case S.FFixed64{n, P.Word64{h, l}}: Field.tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))
    case S.FBlob{n, +len, t}: Field.tag(n, 2) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, t))
    case S.FGroup{+n, g}: Field.tag(n, 3) ++ (Field.bytes(g) ++ Field.tag(n, 4))

def prefix(f: S.FieldView, +a: List<&2, S.FieldView>) -> {Field.bytes(Con{f, a}) == wire(f) ++ Field.bytes(a) : String}:
  match f:
    case S.FVarint{n, w}: {==}
    case S.FFixed32{n, w}: {==}
    case S.FFixed64{n, P.Word64{h, l}}: {==}
    case S.FBlob{n, len, t}: {==}
    case S.FGroup{+n, +g}:
      +open = Field.tag(n, 3)
      +inner = Field.bytes(g)
      +close = Field.tag(n, 4)
      +tail = Field.bytes(a)
      %Equal.sym(String, (open ++ (inner ++ close)) ++ tail, open ++ ((inner ++ close) ++ tail), Packed.append_assoc(open, inner ++ close, tail)) :
        {open ++ (inner ++ (close ++ tail)) == _ : String}
      %Packed.append_assoc(inner, close, tail) :
        {open ++ _ == open ++ ((inner ++ close) ++ tail) : String}
      {==}

def push(+f: S.FieldView, +a: List<&2, S.FieldView>) -> {size(Con{f, a}) == Nat.add(String.length(wire(f)), size(a)) : Nat}:
  %Equal.sym(String, Field.bytes(Con{f, a}), wire(f) ++ Field.bytes(a), prefix(f, a)) : {String.length(_) == Nat.add(String.length(wire(f)), size(a)) : Nat}
  Packed.length_append(wire(f), Field.bytes(a))

def moved(+f: S.FieldView, +xs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>) ->
    {Nat.add(size(xs), size(Con{f, a})) == Nat.add(size(Con{f, xs}), size(a)) : Nat}:
  +w = String.length(wire(f))
  +x = size(xs)
  +y = size(a)
  %Equal.sym(Nat, size(Con{f, a}), Nat.add(w, y), push(f, a)) : {Nat.add(x, _) == Nat.add(size(Con{f, xs}), y) : Nat}
  %Equal.sym(Nat, size(Con{f, xs}), Nat.add(w, x), push(f, xs)) : {Nat.add(x, Nat.add(w, y)) == Nat.add(_, y) : Nat}
  %Equal.sym(Nat, Nat.add(w, x), Nat.add(x, w), N.add_comm(w, x)) : {Nat.add(x, Nat.add(w, y)) == Nat.add(_, y) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(x, w), y), Nat.add(x, Nat.add(w, y)), N.add_assoc(x, w, y))

def reverse_size(fs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>) ->
    {size(Trace.accumulate(fs, a)) == Nat.add(size(fs), size(a)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +tail}:
      Equal.trans(Nat, size(Trace.accumulate(tail, Con{f, a})), Nat.add(size(tail), size(Con{f, a})), Nat.add(size(Con{f, tail}), size(a)),
        reverse_size(tail, Con{f, a}), moved(f, tail, a))

def reverse_eq(fs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>) ->
    {List.reverse.go(&1, P.Field, S.reify(fs), S.reify(a)) == S.reify(Trace.accumulate(fs, a)) : List<&1, P.Field>}:
  match fs:
    case Nil{}: {==}
    case Con{S.FVarint{n, w}, tail}: reverse_eq(tail, Con{S.FVarint{n, w}, a})
    case Con{S.FFixed32{n, w}, tail}: reverse_eq(tail, Con{S.FFixed32{n, w}, a})
    case Con{S.FFixed64{n, w}, tail}: reverse_eq(tail, Con{S.FFixed64{n, w}, a})
    case Con{S.FBlob{n, len, t}, tail}: reverse_eq(tail, Con{S.FBlob{n, len, t}, a})
    case Con{S.FGroup{n, g}, tail}: reverse_eq(tail, Con{S.FGroup{n, g}, a})

def reverse_valid(fs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>, +d: Nat, src: Field.Valid(fs, d), dst: Field.Valid(a, d)) ->
    Field.Valid(Trace.accumulate(fs, a), d):
  match fs:
    case Nil{}: dst
    case Con{S.FVarint{n, w}, tail}:
      (num, rest) = src
      reverse_valid(tail, Con{S.FVarint{n, w}, a}, d, rest, (num, dst))
    case Con{S.FFixed32{n, w}, tail}:
      (num, rest) = src
      reverse_valid(tail, Con{S.FFixed32{n, w}, a}, d, rest, (num, dst))
    case Con{S.FFixed64{n, w}, tail}:
      (num, rest) = src
      reverse_valid(tail, Con{S.FFixed64{n, w}, a}, d, rest, (num, dst))
    case Con{S.FBlob{n, len, t}, tail}:
      (num, (canonical, rest)) = src
      reverse_valid(tail, Con{S.FBlob{n, len, t}, a}, d, rest, (num, (canonical, dst)))
    case Con{S.FGroup{n, g}, tail}:
      match d:
        case 0n: Empty.absurd(Field.Valid(Trace.accumulate(Con{S.FGroup{n, g}, tail}, a), 0n), src)
        case 1n+p:
          (num, (valid, rest)) = src
          reverse_valid(tail, Con{S.FGroup{n, g}, a}, 1n+p, rest, (num, (valid, dst)))

def opening(st: List<&2, S.FrameView>) -> Nat:
  match st:
    case Nil{}: 0n
    case Con{S.FFrame{n, outer, parent}, tail}:
      Nat.add(String.length(Field.tag(n, 3)), Nat.add(size(outer), opening(tail)))

def spent(+st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>) -> Nat:
  Nat.add(size(a), opening(st))

def ValidStack(+root: Nat, +d: Nat, st: List<&2, S.FrameView>) -> Type:
  match st:
    case Nil{}: {d == root : Nat}
    case Con{S.FFrame{n, outer, parent}, tail}:
      {parent == 1n+d : Nat} & Field.valid(n) & Field.Valid(outer, parent) & ValidStack(root, parent, tail)

def spend(+a: Nat, +b: Nat, +i: Nat, +j: Nat, paid: N.le(a, i), step: N.le(Nat.add(b, i), j)) -> N.le(Nat.add(b, a), j):
  N.le_trans(Nat.add(b, a), Nat.add(b, i), j, N.add_le_add_left(a, i, b, paid), step)

def push_spent(+f: S.FieldView, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>) ->
    {spent(st, Con{f, a}) == Nat.add(String.length(wire(f)), spent(st, a)) : Nat}:
  %Equal.sym(Nat, size(Con{f, a}), Nat.add(String.length(wire(f)), size(a)), push(f, a)) :
    {Nat.add(_, opening(st)) == Nat.add(String.length(wire(f)), spent(st, a)) : Nat}
  N.add_assoc(String.length(wire(f)), size(a), opening(st))

def joined_cost(+pre: String, +post: String, +p: Nat, +q: Nat, +r: Nat,
    head: N.le(Nat.add(String.length(pre), p), q), body: N.le(Nat.add(String.length(post), q), r)) ->
    N.le(Nat.add(String.length(pre ++ post), p), r):
  +a = String.length(pre)
  +b = String.length(post)
  %Equal.sym(Nat, String.length(pre ++ post), Nat.add(a, b), Packed.length_append(pre, post)) : N.le(Nat.add(_, p), r)
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), N.add_comm(a, b)) : N.le(Nat.add(_, p), r)
  %Equal.sym(Nat, Nat.add(Nat.add(b, a), p), Nat.add(b, Nat.add(a, p)), N.add_assoc(b, a, p)) : N.le(_, r)
  spend(Nat.add(a, p), b, q, r, head, body)

def group_string_size(+n: U32, +g: List<&2, S.FieldView>) ->
    {String.length(wire(S.FGroup{n, g})) == Nat.add(String.length(Field.tag(n, 3)), Nat.add(size(g), String.length(Field.tag(n, 4)))) : Nat}:
  +a = Field.tag(n, 3)
  +b = Field.bytes(g)
  +c = Field.tag(n, 4)
  %Equal.sym(Nat, String.length(a ++ (b ++ c)), Nat.add(String.length(a), String.length(b ++ c)), Packed.length_append(a, b ++ c)) :
    {_ == Nat.add(String.length(a), Nat.add(String.length(b), String.length(c))) : Nat}
  %Equal.sym(Nat, String.length(b ++ c), Nat.add(String.length(b), String.length(c)), Packed.length_append(b, c)) :
    {Nat.add(String.length(a), _) == Nat.add(String.length(a), Nat.add(String.length(b), String.length(c))) : Nat}
  {==}

def group_order(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(c, Nat.add(b, a)) : Nat}:
  %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), N.add_comm(b, c)) : {Nat.add(a, _) == Nat.add(c, Nat.add(b, a)) : Nat}
  %N.add_assoc(a, c, b) : {_ == Nat.add(c, Nat.add(b, a)) : Nat}
  %Equal.sym(Nat, Nat.add(a, c), Nat.add(c, a), N.add_comm(a, c)) : {Nat.add(_, b) == Nat.add(c, Nat.add(b, a)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(c, a), b), Nat.add(c, Nat.add(a, b)), N.add_assoc(c, a, b)) : {_ == Nat.add(c, Nat.add(b, a)) : Nat}
  %N.add_comm(a, b) : {Nat.add(c, Nat.add(a, b)) == Nat.add(c, _) : Nat}
  {==}

def close_spent(+n: U32, +d: Nat, +st: List<&2, S.FrameView>, +outer: List<&2, S.FieldView>, +a: List<&2, S.FieldView>) ->
    {spent(st, Con{S.FGroup{n, Trace.accumulate(a, Nil{})}, outer}) ==
      Nat.add(String.length(Field.tag(n, 4)), spent(Con{S.FFrame{n, outer, d}, st}, a)) : Nat}:
  +g = Trace.accumulate(a, Nil{})
  +f : S.FieldView = S.FGroup{n, g}
  +op = String.length(Field.tag(n, 3))
  +cl = String.length(Field.tag(n, 4))
  +s = size(a)
  +out = spent(st, outer)
  %Equal.sym(Nat, spent(st, Con{f, outer}), Nat.add(String.length(wire(f)), out), push_spent(f, st, outer)) :
    {_ == Nat.add(cl, Nat.add(s, Nat.add(op, out))) : Nat}
  %Equal.sym(Nat, String.length(wire(f)), Nat.add(op, Nat.add(size(g), cl)), group_string_size(n, g)) :
    {Nat.add(_, out) == Nat.add(cl, Nat.add(s, Nat.add(op, out))) : Nat}
  %Equal.sym(Nat, size(g), s, Equal.trans(Nat, size(g), Nat.add(s, 0n), s, reverse_size(a, Nil{}), N.add_zero(s))) :
    {Nat.add(Nat.add(op, Nat.add(_, cl)), out) == Nat.add(cl, Nat.add(s, Nat.add(op, out))) : Nat}
  %Equal.sym(Nat, Nat.add(op, Nat.add(s, cl)), Nat.add(cl, Nat.add(s, op)), group_order(op, s, cl)) :
    {Nat.add(_, out) == Nat.add(cl, Nat.add(s, Nat.add(op, out))) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(cl, Nat.add(s, op)), out), Nat.add(cl, Nat.add(Nat.add(s, op), out)), N.add_assoc(cl, Nat.add(s, op), out)) :
    {_ == Nat.add(cl, Nat.add(s, Nat.add(op, out))) : Nat}
  %N.add_assoc(s, op, out) : {Nat.add(cl, Nat.add(Nat.add(s, op), out)) == Nat.add(cl, _) : Nat}
  {==}
