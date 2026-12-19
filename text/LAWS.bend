import Base
import ./text.bend as T
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./patch-apply-proof.bend as Patch
import ./patch-line-proof.bend as Line
import ./indel-model-proof.bend as Indel
import ./myers-minimality-proof.bend as Myers
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Word

# ---- diff: any replay of moves gives both inputs back, so every diff does.
law walk_before:
  for ~A: Data
  for ms: List<&2, T.Move>
  for +a: List<&2, A>
  for b: List<&2, A>
  {T.before(A, T.walk(A, ms, a, b)) == a : List<&2, A>}

law walk_after:
  for ~A: Data
  for ms: List<&2, T.Move>
  for a: List<&2, A>
  for +b: List<&2, A>
  {T.after(A, T.walk(A, ms, a, b)) == b : List<&2, A>}

law diff_before:
  for ~A: Data
  for ~eq: A -> A -> Bool
  for +a: List<&2, A>
  for +b: List<&2, A>
  {T.before(A, T.diff(~A, ~eq, a, b)) == a : List<&2, A>}

# Applying a diff reproduces the target.
law diff_after:
  for ~A: Data
  for ~eq: A -> A -> Bool
  for +a: List<&2, A>
  for +b: List<&2, A>
  {T.after(A, T.diff(~A, ~eq, a, b)) == b : List<&2, A>}

# The packed character diff attains the insertion/deletion optimum.
law diff_chars_cost:
  for +a: String
  for +b: String
  for +limit: Nat
  for word_limit: {limit == Word.pow2(32n) : Nat}
  for fit: Myers.InputRoom<String.to_list(a),String.to_list(b),limit>
  {Indel.price(T.diff_chars(a,b)) == Indel.optimal(String.to_list(a),String.to_list(b)) : Nat}

# Among aligned scripts that recover both inputs, none uses fewer changes.
law diff_chars_minimal:
  for +a: String
  for +b: String
  for +limit: Nat
  for word_limit: {limit == Word.pow2(32n) : Nat}
  for fit: Myers.InputRoom<String.to_list(a),String.to_list(b),limit>
  for +script: List<&2,T.Edit<Char>>
  for aligned: Indel.Aligned(script)
  for before: {T.before(Char,script) == String.to_list(a) : List<&2,Char>}
  for after: {T.after(Char,script) == String.to_list(b) : List<&2,Char>}
  N.le(Indel.price(T.diff_chars(a,b)),Indel.price(script))

# The new lines of a line diff join back to the new text, final newline included.
law diff_lines_after:
  for a: String
  for +b: String
  {String.concat(T.after(String, T.diff_lines(a, b))) == b : String}

law lines_join:
  for s: String
  {String.concat(T.lines(s)) == s : String}

# Apply the actual patch text at exact source positions, with its length as parser fuel.
law unified_roundtrip:
  for +old_name: String
  for +new_name: String
  for +old: String
  for +new: String
  for +ctx: U32
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for old_header: Line.NoLF(old_name)
  for new_header: Line.NoLF(new_name)
  for fit: N.lt(Nat.add(1n,List.length(&2,String,T.lines(old))),limit)
  {Patch.apply(String.length(T.unified(old_name,new_name,T.diff_lines(old,new),ctx)),
    T.unified(old_name,new_name,T.diff_lines(old,new),ctx),T.lines(old)) ==
    Some{T.lines(new)} : Maybe<&2,List<&2,String>>}

# The sum bound ensures the U32 distance recurrence cannot wrap.
def distance_fits(+a: String,+b: String,+limit: Nat) -> Data:
  N.lt(Nat.add(List.length(&2,Char,String.to_list(a)),List.length(&2,Char,String.to_list(b))),limit)

law distance_reflexive:
  for +s: String
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for h: distance_fits(s,s,limit)
  {T.distance(s,s) == 0 : U32}

law distance_separates:
  for +a: String
  for +b: String
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for h: distance_fits(a,b,limit)
  for z: {T.distance(a,b) == 0 : U32}
  {a == b : String}

law distance_symmetric:
  for +a: String
  for +b: String
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for h: distance_fits(a,b,limit)
  {T.distance(a,b) == T.distance(b,a) : U32}

law distance_triangle:
  for +a: String
  for +b: String
  for +c: String
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for ab: distance_fits(a,b,limit)
  for bc: distance_fits(b,c,limit)
  for ac: distance_fits(a,c,limit)
  N.le(U32.to_nat(T.distance(a,c)),Nat.add(U32.to_nat(T.distance(a,b)),U32.to_nat(T.distance(b,c))))
