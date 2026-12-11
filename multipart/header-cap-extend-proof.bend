import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/copy-model.bend as Copy
import ../bytes/search-resume-proof.bend as Resume
import ./search-index-proof.bend as Index

def weaken(+x: Nat, +y: Nat, r: Maybe<&2, Nat>, xy: N.le(x, y), old: Index.Lower(y, r)) -> Index.Lower(x, r):
  match r:
    case None{}: Unit{}
    case Some{+j}: N.le_trans(x, y, j, xy, old)

def late(+prefix: String, +tail: String, +cap: Nat,
    +big: N.lt(Nat.add(3n, cap), String.length(prefix)),
    missed: {Search.seek(prefix, "\r\n\r\n", 0n) == None{} : Maybe<&2, Nat>}) ->
    Index.Lower(1n+cap, Search.seek(prefix ++ tail, "\r\n\r\n", 0n)):
  +n = String.length(prefix)
  +start = Nat.sub(n, 3n)
  +s = prefix ++ tail
  +k : String = "\r\n\r\n"
  +bound : N.le(1n+cap, start) = Copy.le_sub_of_add_le(3n, 1n+cap, n, N.succ_le_of_lt(3n+cap, n, big))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, k, 0n), Search.seek(s, k, start), Resume.resume(3n, k, prefix, tail, {==}, missed)) : Index.Lower(1n+cap, _)
  weaken(1n+cap, start, Search.seek(s, k, start), bound, Index.lower(k, s, start))
