import Base
import ./pure.bend as Http
import ./chunk-proof.bend as Chunk
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Bounds on accumulated decoded octets, including when decoding stops before the last byte.
def size(out: Http.Dco) -> Nat:
  Http.Dco{st, acc, rest} = out
  String.length(acc)

def Cost(+n: Nat, +s: String, out: Http.Dco) -> Type:
  MNat.le(n, size(out)) & MNat.le(size(out), Nat.add(String.length(s), n))

def keep(+s: String, +n: Nat, +out: Http.Dco, bounds: Cost(n, s, out)) ->
    MNat.le(n, size(out)) & MNat.le(size(out), 1n+Nat.add(String.length(s), n)):
  (lower, upper) = bounds
  +m = Nat.add(String.length(s), n)
  (lower, MNat.le_trans(size(out), m, 1n+m, upper, MNat.le_add_left(m, 1n)))

def put(+s: String, +n: Nat, +out: Http.Dco, bounds: Cost(1n+n, s, out)) ->
    MNat.le(n, size(out)) & MNat.le(size(out), 1n+Nat.add(String.length(s), n)):
  (lower, upper) = bounds
  (MNat.le_trans(n, 1n+n, size(out), MNat.le_add_left(n, 1n), lower),
    (%MNat.add_succ(String.length(s), n) : MNat.le(size(out), _); upper))

def feed(+s: String, +st: Http.Dc, +acc: String) -> Cost(String.length(acc), s, Http.dc.feed(s, st, acc)):
  match s:
    case SNil{}:
      +n = String.length(acc)
      (MNat.le_refl(n), MNat.le_refl(n))
    case SCon{+h, +t}:
      match st:
        case Http.DcDone{}:
          +n = String.length(acc)
          (MNat.le_refl(n), MNat.le_add_left(n, 1n+String.length(t)))
        case Http.DcBad{}:
          +n = String.length(acc)
          (MNat.le_refl(n), MNat.le_add_left(n, 1n+String.length(t)))
        case Http.DcData{k}:
          +next = Http.dc.data(k, 1)
          put(t, String.length(acc), Http.dc.feed(t, next, SCon{h, acc}), feed(t, next, SCon{h, acc}))
        case Http.DcSize{a, b}:
          +next = Http.dc.step(Http.DcSize{a, b}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))
        case Http.DcExt{a}:
          +next = Http.dc.step(Http.DcExt{a}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))
        case Http.DcSizeLf{a}:
          +next = Http.dc.step(Http.DcSizeLf{a}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))
        case Http.DcDataCr{}:
          +next = Http.dc.step(Http.DcDataCr{}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))
        case Http.DcDataLf{}:
          +next = Http.dc.step(Http.DcDataLf{}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))
        case Http.DcTr{j}:
          +next = Http.dc.step(Http.DcTr{j}, Http.dc.byte(h))
          keep(t, String.length(acc), Http.dc.feed(t, next, acc), feed(t, next, acc))

def lower(+n: Nat, +s: String, -out: Http.Dco, bounds: Cost(n, s, out)) -> MNat.le(n, size(out)):
  (lo, hi) = bounds
  lo

def resume_grows(+out: Http.Dco, +s: String) -> MNat.le(size(out), size(Chunk.resume(out, s))):
  Http.Dco{st, +acc, rest} = out
  match st:
    case Http.DcDone{}:
      MNat.le_refl(String.length(acc))
    case Http.DcBad{}:
      MNat.le_refl(String.length(acc))
    case Http.DcSize{a, b}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcSize{a, b}, acc), feed(s, Http.DcSize{a, b}, acc))
    case Http.DcExt{a}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcExt{a}, acc), feed(s, Http.DcExt{a}, acc))
    case Http.DcSizeLf{a}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcSizeLf{a}, acc), feed(s, Http.DcSizeLf{a}, acc))
    case Http.DcData{k}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcData{k}, acc), feed(s, Http.DcData{k}, acc))
    case Http.DcDataCr{}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcDataCr{}, acc), feed(s, Http.DcDataCr{}, acc))
    case Http.DcDataLf{}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcDataLf{}, acc), feed(s, Http.DcDataLf{}, acc))
    case Http.DcTr{j}:
      lower(String.length(acc), s, Http.dc.feed(s, Http.DcTr{j}, acc), feed(s, Http.DcTr{j}, acc))

def prefix_grows(+a: String, +b: String, +st: Http.Dc, +acc: String) ->
    MNat.le(size(Http.dc.feed(a, st, acc)), size(Http.dc.feed(a ++ b, st, acc))):
  %Equal.sym(Http.Dco, Http.dc.feed(a ++ b, st, acc), Chunk.resume(Http.dc.feed(a, st, acc), b), Chunk.split_feed(a, b, st, acc)) :
    MNat.le(size(Http.dc.feed(a, st, acc)), size(_))
  resume_grows(Http.dc.feed(a, st, acc), b)

# Decoded bytes already held, plus every unprocessed byte, fit in the packed buffer domain.
def Budget(+wire: Nat, +used: Nat, +limit: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(wire, used), 3n), limit)

def budget_le(+w: Nat, +m: Nat, +n: Nat, +limit: Nat, le: MNat.le(m, n), ok: Budget(w, n, limit)) -> Budget(w, m, limit):
  +a = Nat.add(w, m)
  +b = Nat.add(w, n)
  MNat.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), limit,
    MNat.add_le_add_right(a, b, 3n, MNat.add_le_add_left(m, n, w, le)), ok)

def budget_swing(+x: Nat, +y: Nat, +n: Nat, +limit: Nat, bound: Budget(Nat.add(x, y), n, limit)) ->
    Budget(y, Nat.add(x, n), limit):
  %MNat.add_assoc(y, x, n) : Budget(0n, _, limit)
  %MNat.add_comm(x, y) : Budget(_, n, limit)
  bound

def budget_next(+read: String, +tail: String, +before: Nat, +out: Http.Dco, +limit: Nat,
    ok: Budget(String.length(read ++ tail), before, limit), size_cost: Cost(before, Packed.mask(read), out)) ->
    Budget(String.length(tail), size(out), limit):
  (lo, hi) = size_cost
  +a = String.length(read)
  +b = String.length(tail)
  budget_le(b, size(out), Nat.add(a, before), limit,
    (%Packed.mask_length(read) : MNat.le(size(out), Nat.add(_, before)); hi),
    budget_swing(a, b, before, limit, (%Packed.length_append(read, tail) : Budget(_, before, limit); ok)))

def used_bound(+w: Nat, +n: Nat, +limit: Nat, ok: Budget(w, n, limit)) -> MNat.lt(Nat.add(n, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(Nat.add(w, n), 3n), limit,
    MNat.add_le_add_right(n, Nat.add(w, n), 3n, MNat.le_add_left(n, w)), ok)

def wire_bound(+w: Nat, +n: Nat, +limit: Nat, ok: Budget(w, n, limit)) -> MNat.lt(Nat.add(w, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(w, 3n), Nat.add(Nat.add(w, n), 3n), limit,
    MNat.add_le_add_right(w, Nat.add(w, n), 3n, MNat.le_add_right(w, n)), ok)
