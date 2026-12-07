import Base
import ./json.bend as Json
import ./value-model.bend as Model
import ./writer-proof.bend as Writer
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Bytes.from.go and the streaming writer fill words in the same lane order.
# Separate that fact from the writer's capacity changes.
def Space(xs: List<&2, U32>, +cap: U32, +i: U32) -> Type:
  match xs:
    case Nil{}:
      Unit
    case c <> t:
      {False{} == U32.is_eq(U32.shrn(i, 2n), cap) : Bool} & Space(t, cap, U32.add(i, 1))

def flush(w: Json.W) -> Array<U32>:
  match w:
    case Json.W{buf, cap, +i, +carry}:
      +r = U32.and(i, 3)
      Bytes.flush(U32.is_ne(r, 0), buf, U32.shrn(i, 2n), U32.shrn(carry, U32.to_nat(U32.mul(U32.and(U32.sub(4, r), 3), 8))))

def store.steady(full: Bool, -buf: Array<U32>, +cap: U32, +i: U32, +carry: U32, h: {False{} == U32.is_eq(U32.shrn(i, 2n), cap) : Bool}) -> {Json.W{Bytes.flush(full, buf, U32.shrn(i, 2n), carry), cap, U32.add(i, 1), Bool.pick(U32, full, 0, carry)} == Json.w.store(full, buf, cap, i, carry) : Json.W}:
  match full:
    case False{}:
      {==}
    case True{}:
      +k = U32.shrn(i, 2n)
      %h : {Json.W{Array.set(U32, buf, k, carry), cap, U32.add(i, 1), 0} == Json.W{Array.set(U32, Json.w.room(_, buf, k), k, carry), Bool.pick(U32, _, U32.mul(cap, 2), cap), U32.add(i, 1), 0} : Json.W}
      {==}

def feed.steady(+xs: List<&2, U32>, -buf: Array<U32>, +cap: U32, +i: U32, +carry: U32, space: Space(xs, cap, i), octets: Model.octets(xs)) -> {Bytes.from.go(Model.byte.text(xs), buf, i, carry) == flush(Writer.feed(xs, Json.W{buf, cap, i, carry})) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      match space octets:
        case Tuple{here, more} Tuple{byte, tail}:
          +full = U32.is_eq(U32.and(i, 3), 3)
          +k = U32.shrn(i, 2n)
          +n = U32.add(i, 1)
          +w = U32.or(U32.shrn(carry, 8n), U32.shln(c, 24n))
          %Equal.sym(U32, Bytes.b8(c), c, byte) : {Bytes.from.go(Model.byte.text(t), Bytes.flush(full, buf, k, U32.or(U32.shrn(carry, 8n), U32.shln(_, 24n))), n, Bool.pick(U32, full, 0, U32.or(U32.shrn(carry, 8n), U32.shln(_, 24n)))) == flush(Writer.feed(t, Json.w.store(full, buf, cap, i, w))) : Array<U32>}
          %store.steady(full, buf, cap, i, w, here) : {Bytes.from.go(Model.byte.text(t), Bytes.flush(full, buf, k, w), n, Bool.pick(U32, full, 0, w)) == flush(Writer.feed(t, _)) : Array<U32>}
          feed.steady(t, Bytes.flush(full, buf, k, w), cap, n, Bool.pick(U32, full, 0, w), more, tail)
