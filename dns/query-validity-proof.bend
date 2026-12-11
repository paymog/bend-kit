import Base
import ./pure.bend as D
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def labels(+name: String) -> List<&2, String>:
  String.split(D.strip_dot(name), '.')

def Valid(+name: String) -> Bool:
  +xs = labels(name)
  Bool.and(D.labels.ok(xs), Nat.is_le(D.labels.len(xs), 254n))

def Made(m: Maybe<&1, Bytes.Bytes>) -> Bool:
  match m:
    case None{}: False{}
    case Some{b}: True{}

def result(id: U32, xs: List<&2, String>, size: Nat, ok: Bool) -> {Made(D.query.if(id, xs, size, ok)) == ok : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def accepted(id: U32, +name: String) -> {Made(D.query(id, name)) == Valid(name) : Bool}:
  +xs = labels(name)
  result(id, xs, D.labels.len(xs), Valid(name))
