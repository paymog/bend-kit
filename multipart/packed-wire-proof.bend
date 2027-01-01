import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/LAWS.bend as Laws
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/append-proof.bend as Packed
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-concat-proof.bend as Cat
import ./wire-frame-proof.bend as Wire
import ./encode-frame-proof.bend as Enc
import ./frame-fuel-proof.bend as Fuel

def Octets(+ps: List<&2, Enc.Part>, +b: String) -> Type:
  match ps:
    case Nil{}: {Packed.mask(Wire.text(Nil{}, b)) == Wire.text(Nil{}, b) : String}
    case Con{Enc.Part{+n, +f, +c, +p}, +rest}:
      {Packed.mask(Mp.enc.head(b, n, f, c)) == Mp.enc.head(b, n, f, c) : String} & Octets(rest, b)

def total(+xs: List<&2, Bytes.View>) -> Nat:
  Laws.total(Buffer.rl(Cat.trees(xs)))

def cat(+xs: List<&2, Bytes.View>) -> String:
  Laws.cat(Buffer.rl(Cat.trees(xs)))

def Described(+xs: List<&2, Bytes.View>, +s: String) -> Type:
  {total(xs) == String.length(s) : Nat} & {cat(xs) == s : String} & Laws.all_canonical(Buffer.rl(Cat.trees(xs)))

def Piece(+p: Bytes.View, +s: String) -> Type:
  {Bytes.count(p) == String.length(s) : Nat} & {Bytes.observe(p) == s : String} & Bytes.Canonical(p)

def cons(+p: Bytes.View, +t: List<&2, Bytes.View>, +s: String, +rest: String, h: Piece(p, s), d: Described(t, rest)) -> Described(Con{p, t}, s ++ rest):
  Bytes.View{+n, +tree} = p
  (len, (seen, clean)) = h
  (size, (text, canonical)) = d
  +body : Bytes.View = Bytes.View{n, tree}
  ((%Equal.sym(Nat, Bytes.count(body), String.length(s), len) : {Nat.add(_, total(t)) == String.length(s ++ rest) : Nat}
    %Equal.sym(Nat, total(t), String.length(rest), size) : {Nat.add(String.length(s), _) == String.length(s ++ rest) : Nat}
    Equal.sym(Nat, String.length(s ++ rest), Nat.add(String.length(s), String.length(rest)), Packed.length_append(s, rest))),
    ((%Equal.sym(String, Bytes.observe(body), s, seen) : {_ ++ cat(t) == s ++ rest : String}
      %Equal.sym(String, cat(t), rest, text) : {s ++ _ == s ++ rest : String}
      {==}), (clean, canonical)))

def fresh(+s: String, octets: {Packed.mask(s) == s : String}, proof: {Bytes.count(Slice.packed(s)) == String.length(s) : Nat} &
    {Bytes.observe(Slice.packed(s)) == Packed.mask(s) : String} & Bytes.Canonical(Slice.packed(s))) -> Piece(Slice.packed(s), s):
  (len, (text, valid)) = proof
  (len, (Equal.trans(String, Bytes.observe(Slice.packed(s)), Packed.mask(s), s, text, octets), valid))

def left_room(+a: String, +b: String, +bound: Nat, fit: Bytes.room(String.length(a ++ b), bound)) -> Bytes.room(String.length(a), bound):
  Bytes.room_le(String.length(a), String.length(a ++ b), bound,
    (%Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : N.le(String.length(a), _)
    N.le_add_right(String.length(a), String.length(b))), fit)

def right_room(+a: String, +b: String, +bound: Nat, fit: Bytes.room(String.length(a ++ b), bound)) -> Bytes.room(String.length(b), bound):
  Bytes.room_le(String.length(b), String.length(a ++ b), bound, Fuel.right(String.length(b), a, b, N.le_refl(String.length(b))), fit)

def describe(+ps: List<&2, Enc.Part>, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(String.length(Wire.text(ps, b)), bound),
    valid: Enc.Allowed(ps, Wire.delimiter(b), bound), octets: Octets(ps, b)) -> Described(Enc.pieces(ps, b, Nil{}), Wire.text(ps, b)):
  match ps valid:
    case Nil{} Unit{}:
      +s = Wire.text(Nil{}, b)
      %Packed.append_nil(s) : Described(Enc.pieces(Nil{}, b, Nil{}), _)
      cons(Slice.packed(s), Nil{}, s, "", fresh(s, octets, Slice.observe(s, bound, room, wide)), ({==}, ({==}, Unit{})))
    case Con{Enc.Part{+n, +f, +c, +p}, +t} Tuple{ctype, Tuple{miss, Tuple{+clean, Tuple{fit, rest}}}}:
      (head_octets, rest_octets) = octets
      +h = Mp.enc.head(b, n, f, c)
      +s = Bytes.observe(p)
      +tail = Wire.text(t, b)
      +line : String = "\r\n"
      +r = line ++ tail
      +hroom = left_room(h, s ++ r, bound, room)
      +rroom = right_room(s, r, bound, right_room(h, s ++ r, bound, room))
      +lineroom = left_room(line, tail, bound, rroom)
      ld = cons(Slice.packed(line), Enc.pieces(t, b, Nil{}), line, tail, fresh(line, {==}, Slice.observe(line, bound, lineroom, wide)),
        describe(t, b, bound, wide, right_room(line, tail, bound, rroom), rest, rest_octets))
      pd = cons(p, Con{Slice.packed(line), Enc.pieces(t, b, Nil{})}, s, r,
        (Equal.sym(Nat, String.length(s), Bytes.count(p), Bytes.visible_length(p, bound, clean, fit, wide)), ({==}, clean)), ld)
      cons(Slice.packed(h), Con{p, Con{Slice.packed(line), Enc.pieces(t, b, Nil{})}}, h, s ++ r,
        fresh(h, head_octets, Slice.observe(h, bound, hroom, wide)), pd)

def Explained(+v: Bytes.View, +s: String) -> Type:
  {Bytes.count(v) == String.length(s) : Nat} & {Bytes.observe(v) == s : String} & Bytes.Canonical(v)

def concatenate(+xs: List<&2, Bytes.View>, +s: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), room: Bytes.room(String.length(s), bound),
    proof: Described(xs, s)) -> Explained(Cat.concat(xs), s):
  (+size, (text, valid)) = proof
  +n = total(xs)
  +more : Bytes.room(n, bound) = (%Equal.sym(Nat, n, String.length(s), size) : Bytes.room(_, bound); room)
  +small = N.lt_of_le_of_lt(n, Nat.add(n, 3n), bound, N.le_add_right(n, 3n), more)
  %size :
    {Bytes.count(Cat.concat(xs)) == _ : Nat} & {Bytes.observe(Cat.concat(xs)) == s : String} & Bytes.Canonical(Cat.concat(xs))
  %text :
    {Bytes.count(Cat.concat(xs)) == n : Nat} & {Bytes.observe(Cat.concat(xs)) == _ : String} & Bytes.Canonical(Cat.concat(xs))
  (Buffer.tsum_nat(Cat.trees(xs), 0, bound, wide, small), Cat.facts(xs, bound, valid, more, wide))

def packet(+ps: List<&2, Enc.Part>, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(String.length(Wire.text(ps, b)), bound),
    valid: Enc.Allowed(ps, Wire.delimiter(b), bound), octets: Octets(ps, b)) -> Explained(Cat.concat(Enc.pieces(ps, b, Nil{})), Wire.text(ps, b)):
  concatenate(Enc.pieces(ps, b, Nil{}), Wire.text(ps, b), bound, wide, room, describe(ps, b, bound, wide, room, valid, octets))
