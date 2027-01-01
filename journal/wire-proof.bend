import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ../bytes/lane-proof.bend as Lane
import ../runner/codec-proof.bend as WordCodec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as MList
import bend-mathlib@0.8.0.0/nat.bend as N

def codes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, rest}:
      Con{c, codes(rest)}

def octets(+w: U32) -> List<&2, U32>:
  codes(Lane.lanes(4n, w))

def wire_header(+len: U32, +inv: U32, +sum: U32, rest: List<&2, U32>) -> List<&2, U32>:
  W.cat(octets(len), W.cat(octets(inv), W.cat(octets(sum), rest)))

def symbolic_header(+len: U32, +inv: U32, +sum: U32) -> List<&2, U32>:
  [len, 0, 0, 0, inv, 0, 0, 0, sum, 0, 0, 0]

def field_octets(+w: U32, +rest: List<&2, U32>) -> {W.field(W.cat(octets(w), rest)) == w : U32}:
  WordCodec.get.word.exact(w)

def header_octets(+len: U32, +inv: U32, +sum: U32, +rest: List<&2, U32>) ->
    {W.header(wire_header(len, inv, sum, rest)) == symbolic_header(len, inv, sum) : List<&2, U32>}:
  +a = W.cat(octets(inv), W.cat(octets(sum), rest))
  +b = W.cat(octets(sum), rest)
  %Equal.sym(U32, W.field(W.cat(octets(len), a)), len, field_octets(len, a)) :
    {W.take(symbolic_header(_, W.field(a), W.field(b)), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  %Equal.sym(U32, W.field(a), inv, field_octets(inv, b)) :
    {W.take(symbolic_header(len, _, W.field(b)), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  %Equal.sym(U32, W.field(b), sum, field_octets(sum, rest)) :
    {W.take(symbolic_header(len, inv, _), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  {==}

def lift_frame_of(n: Nat, +len: U32, +inv: U32, +sum: U32, +payload: List<&2, U32>, +rest: List<&2, U32>, same: {U32.to_nat(len) == W.len(payload) : Nat}) ->
    {W.lift(1n+n, wire_header(len, inv, sum, W.cat(payload, rest))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}:
  +body = W.cat(payload, rest)
  +xs = wire_header(len, inv, sum, body)
  %MList.drop_zero_sym(&2, U32, body) :
    {W.cat(W.header(xs), W.cat(W.take(_, U32.to_nat(W.field(xs))), W.lift(n, W.drop(_, U32.to_nat(W.field(xs)))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.header(xs), symbolic_header(len, inv, sum), header_octets(len, inv, sum, body)) :
    {W.cat(_, W.cat(W.take(body, U32.to_nat(W.field(xs))), W.lift(n, W.drop(body, U32.to_nat(W.field(xs)))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(U32, W.field(xs), len, field_octets(len, W.cat(octets(inv), W.cat(octets(sum), body)))) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(W.take(body, U32.to_nat(_)), W.lift(n, W.drop(body, U32.to_nat(_))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(Nat, U32.to_nat(len), W.len(payload), same) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(W.take(body, _), W.lift(n, W.drop(body, _)))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.take(body, W.len(payload)), payload, MList.take_left(&2, U32, payload, rest)) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(_, W.lift(n, W.drop(body, W.len(payload))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.drop(body, W.len(payload)), rest, MList.drop_left(&2, U32, payload, rest)) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, _))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  {==}

def take_lengths(xs: List<&2, U32>, ys: List<&2, U32>) -> {W.len(W.take(xs, W.len(ys))) == W.len(W.take(ys, W.len(xs))) : Nat}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, t}:
      {==}
    case Con{x, s} Nil{}:
      {==}
    case Con{x, s} Con{y, t}:
      Equal.cong(Nat, Nat, n => 1n+n, W.len(W.take(s, W.len(t))), W.len(W.take(t, W.len(s))), take_lengths(s, t))

def header_length(+xs: List<&2, U32>) -> {W.len(W.header(xs)) == W.len(W.take(xs, 12n)) : Nat}:
  take_lengths(symbolic_header(W.field(xs), W.field(W.drop(xs, 4n)), W.field(W.drop(xs, 8n))), xs)

def append_length(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>,
    ea: {W.len(a) == W.len(c) : Nat}, eb: {W.len(b) == W.len(d) : Nat}) -> {W.len(W.cat(a, b)) == W.len(W.cat(c, d)) : Nat}:
  %MList.length_append_sym(&2, U32, c, d) : {W.len(W.cat(a, b)) == _ : Nat}
  %ea : {W.len(W.cat(a, b)) == Nat.add(_, W.len(d)) : Nat}
  %eb : {W.len(W.cat(a, b)) == Nat.add(W.len(a), _) : Nat}
  MList.length_append(&2, U32, a, b)

def lift_head_length(+xs: List<&2, U32>, +body: List<&2, U32>, eb: {W.len(body) == W.len(W.drop(xs, 12n)) : Nat}) ->
    {W.len(W.cat(W.header(xs), body)) == W.len(xs) : Nat}:
  %MList.take_append_drop(&2, U32, xs, 12n) : {W.len(W.cat(W.header(xs), body)) == W.len(_) : Nat}
  append_length(W.header(xs), body, W.take(xs, 12n), W.drop(xs, 12n), header_length(xs), eb)

def lift_length(n: Nat, +xs: List<&2, U32>) -> {W.len(W.lift(n, xs)) == W.len(xs) : Nat}:
  match n xs:
    case _ Nil{}:
      {==}
    case 0n Con{+a, +t}:
      +s : List<&2, U32> = Con{a, t}
      lift_head_length(s, W.drop(s, 12n), {==})
    case 1n+ +p Con{+a, +t}:
      +s : List<&2, U32> = Con{a, t}
      +k = U32.to_nat(W.field(s))
      +b = W.drop(s, 12n)
      +pre = W.take(b, k)
      +suf = W.drop(b, k)
      +body = W.cat(pre, W.lift(p, suf))
      lift_head_length(s, body, (
        %MList.take_append_drop(&2, U32, b, k) : {W.len(body) == W.len(_) : Nat}
        append_length(pre, W.lift(p, suf), pre, suf, {==}, lift_length(p, suf))))

def codes_length(+s: String) -> {W.len(codes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, W.len(codes(t)), String.length(t), codes_length(t))

def codes_cat(+s: String, +t: String) -> {codes(s ++ t) == W.cat(codes(s), codes(t)) : List<&2, U32>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{c, xs}, codes(r ++ t), W.cat(codes(r), codes(t)), codes_cat(r, t))

def codes_take(n: Nat, +s: String) -> {codes(String.take(s, n)) == W.take(codes(s), n) : List<&2, U32>}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+ +p SCon{Chr{+c}, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{c, xs}, codes(String.take(t, p)), W.take(codes(t), p), codes_take(p, t))

def codes_drop(n: Nat, +s: String) -> {codes(String.drop(s, n)) == W.drop(codes(s), n) : List<&2, U32>}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{Chr{c}, t}:
      codes_drop(p, t)

def raw_header(+xs: List<&2, U32>) -> List<&2, U32>:
  symbolic_header(W.field(xs), W.field(W.drop(xs, 4n)), W.field(W.drop(xs, 8n)))

def first_field(+xs: List<&2, U32>, +body: List<&2, U32>, h: N.le(8n, W.len(xs))) ->
    {J.list.field(W.cat(W.header(xs), body)) == W.field(xs) : U32}:
  %N.add_sub_of_le(8n, W.len(xs), h) : {J.list.field(W.cat(W.take(raw_header(xs), _), body)) == W.field(xs) : U32}
  {==}

def second_field(+xs: List<&2, U32>, +body: List<&2, U32>, h: N.le(8n, W.len(xs))) ->
    {J.list.field(W.drop(W.cat(W.header(xs), body), 4n)) == W.field(W.drop(xs, 4n)) : U32}:
  %N.add_sub_of_le(8n, W.len(xs), h) : {J.list.field(W.drop(W.cat(W.take(raw_header(xs), _), body), 4n)) == W.field(W.drop(xs, 4n)) : U32}
  {==}

def last_field(+xs: List<&2, U32>, +body: List<&2, U32>, h: N.le(12n, W.len(xs))) ->
    {J.list.field(W.drop(W.cat(W.header(xs), body), 8n)) == W.field(W.drop(xs, 8n)) : U32}:
  %N.add_sub_of_le(12n, W.len(xs), h) : {J.list.field(W.drop(W.cat(W.take(raw_header(xs), _), body), 8n)) == W.field(W.drop(xs, 8n)) : U32}
  {==}

def body_after_header(+xs: List<&2, U32>, +body: List<&2, U32>, h: N.le(12n, W.len(xs))) ->
    {W.drop(W.cat(W.header(xs), body), 12n) == body : List<&2, U32>}:
  %N.add_sub_of_le(12n, W.len(xs), h) : {W.drop(W.cat(W.take(raw_header(xs), _), body), 12n) == body : List<&2, U32>}
  MList.drop_zero(&2, U32, body)
