import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes

def items(xs: List<&1, Mp.Item>, -ys: List<&1, Mp.Item>, ps: List<&1, Mp.Part>) ->
    {Mp.collect(List.append(&1, Mp.Item, xs, ys), ps) == Mp.collect(ys, Mp.collect(xs, ps)) : List<&1, Mp.Part>}:
  match xs:
    case Nil{}: {==}
    case Con{Mp.Tail{}, rest}: items(rest, ys, ps)
    case Con{Mp.Body{b}, rest}: items(rest, ys, Mp.collect.add(ps, b))
    case Con{Mp.Head{n, f, ct}, rest}: items(rest, ys, Con{Mp.Part{n, f, ct, B.new(0)}, ps})

# Body chunks are concatenated into the current part without looking ahead at
# remaining items. Later headers therefore cannot observe the split point.
def fuse(+n: String, +filename: Maybe<&2, String>, +ctype: Maybe<&2, String>, +body: Bytes.View, +part1: Bytes.View, +part2: Bytes.View,
    -tail: List<&1, Mp.Part>, -rest: List<&1, Mp.Item>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    ha: Bytes.Canonical(body), hb: Bytes.Canonical(part1), hc: Bytes.Canonical(part2),
    room: Bytes.room(Nat.add(Bytes.count(body), Nat.add(Bytes.count(part1), Bytes.count(part2))), bound)) ->
    {Mp.collect(Con{Mp.Body{Bytes.wire(part1)}, Con{Mp.Body{Bytes.wire(part2)}, rest}}, Con{Mp.Part{n, filename, ctype, Bytes.wire(body)}, tail}) ==
      Mp.collect(Con{Mp.Body{B.append(Bytes.wire(part1), Bytes.wire(part2))}, rest}, Con{Mp.Part{n, filename, ctype, Bytes.wire(body)}, tail}) : List<&1, Mp.Part>}:
  -left = B.append(B.append(Bytes.wire(body), Bytes.wire(part1)), Bytes.wire(part2))
  -right = B.append(Bytes.wire(body), B.append(Bytes.wire(part1), Bytes.wire(part2)))
  Equal.cong(B.Bytes, List<&1, Mp.Part>, buf => Mp.collect(rest, Con{Mp.Part{n, filename, ctype, buf}, tail}), left, right,
    Bytes.assoc(body, part1, part2, bound, wide, ha, hb, hc, room))
