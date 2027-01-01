import Base
import ./LAWS.bend as Laws
import ./base58.bend as B58
import ./model.bend as M
import ./model-proof.bend as MP
import ./tables-proof.bend as T
import ./rebase-proof.bend as R

def encode_same(+s: String) -> {B58.encode(s) == M.encode(s) : String}:
  +o = B58.octets(s)
  Equal.trans(String, B58.text(B58.to_58(o)), M.text(B58.to_58(o)), M.text(M.rebase(o, 58n, 256n)), T.text_same(B58.to_58(o)),
    Equal.cong(List<&2, Nat>, String, d => M.text(d), B58.to_58(o), M.rebase(o, 58n, 256n), R.rebase_same(o, 56n, 3n, 256n, 2n)))

def decode.of_same(m: Maybe<&2, List<&2, Nat>>) -> {B58.decode.of(m) == M.decode.of(m) : Maybe<&2, String>}:
  match m:
    case None{}:
      {==}
    case Some{+ds}:
      Equal.cong(List<&2, Nat>, Maybe<&2, String>, d => Some{B58.chars(d)}, B58.to_256(ds), M.rebase(ds, 256n, 58n),
        R.rebase_same(ds, 254n, 2n, 58n, 3n))

def decode_same(+s: String) -> {B58.decode(s) == M.decode(s) : Maybe<&2, String>}:
  %T.digits_same(s) : {B58.decode.of(B58.digits(s)) == M.decode.of(_) : Maybe<&2, String>}
  decode.of_same(B58.digits(s))

def Laws.roundtrip(s, ok):
  %Equal.sym(String, B58.encode(s), M.encode(s), encode_same(s)) : {B58.decode(_) == Some{s} : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, String>, B58.decode(M.encode(s)), M.decode(M.encode(s)), decode_same(M.encode(s))) : {_ == Some{s} : Maybe<&2, String>}
  MP.roundtrip(s, ok)

def Laws.canonical(s, o, h):
  %Equal.sym(String, B58.encode(o), M.encode(o), encode_same(o)) : {_ == s : String}
  MP.canonical(s, o, Equal.trans(Maybe<&2, String>, M.decode(s), B58.decode(s), Some{o},
    Equal.sym(Maybe<&2, String>, B58.decode(s), M.decode(s), decode_same(s)), h))
