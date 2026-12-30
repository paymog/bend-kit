import Base
import bend-kit-bytes@0.4.3.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ./multipart.bend as Mp
import ./scan-proof.bend as Scan
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-concat-proof.bend as Cat
import ./packed-search-extend-proof.bend as Find

type Part is Data:
  Part{name: String, filename: Maybe<&2, String>, ctype: Maybe<&2, String>, body: Bytes.View}

def wire(p: Part) -> Mp.Part:
  Part{n, f, c, b} = p
  Mp.Part{n, f, c, Bytes.wire(b)}

def parts(ps: List<&2, Part>) -> List<&1, Mp.Part>:
  match ps:
    case Nil{}: Nil{}
    case Con{p, t}: Con{wire(p), parts(t)}

def rev_pieces(ps: List<&2, Part>, +boundary: String, acc: List<&2, Bytes.View>) -> List<&2, Bytes.View>:
  match ps:
    case Nil{}: Con{Slice.packed("--" ++ boundary ++ "--\r\n"), acc}
    case Con{Part{n, f, c, b}, t}:
      rev_pieces(t, boundary, Con{Slice.packed("\r\n"), Con{b, Con{Slice.packed(Mp.enc.head(boundary, n, f, c)), acc}}})

def Allowed(+ps: List<&2, Part>, +delim: String, +bound: Nat) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{Part{n, f, c, +b}, +t}:
      {Mp.enc.ctype.ok(c) == True{} : Bool} &
      {Search.seek(Bytes.observe(b), delim, 0n) == None{} : Maybe<&2, Nat>} &
      Bytes.Canonical(b) & Bytes.room(Bytes.count(b), bound) & Allowed(t, delim, bound)

def reverse_wires(+xs: List<&2, Bytes.View>, +acc: List<&2, Bytes.View>) ->
    {List.reverse.go(&1, B.Bytes, Cat.wires(xs), Cat.wires(acc)) == Cat.wires(List.reverse.go(&2, Bytes.View, xs, acc)) : List<&1, B.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +t}: reverse_wires(t, Con{x, acc})

def finish(+b: String, +acc: List<&2, Bytes.View>) ->
    {Mp.enc.fin(b, Done{Cat.wires(acc)}) == Done{Bytes.wire(Cat.concat(List.reverse(&2, Bytes.View, rev_pieces(Nil{}, b, acc))))} : Result<&1, &1, String, B.Bytes>}:
  +close = "--" ++ b ++ "--\r\n"
  +rev : List<&2, Bytes.View> = Con{Slice.packed(close), acc}
  +xs = List.reverse(&2, Bytes.View, rev)
  %Equal.sym(B.Bytes, B.from_string(close), Bytes.wire(Slice.packed(close)), Slice.from_string(close)) :
    {Done{B.concat(List.reverse(&1, B.Bytes, Con{_, Cat.wires(acc)}))} == Done{Bytes.wire(Cat.concat(xs))} : Result<&1, &1, String, B.Bytes>}
  %Equal.sym(List<&1, B.Bytes>, List.reverse(&1, B.Bytes, Cat.wires(rev)), Cat.wires(xs), reverse_wires(rev, Nil{})) :
    {Done{B.concat(_)} == Done{Bytes.wire(Cat.concat(xs))} : Result<&1, &1, String, B.Bytes>}
  %Equal.sym(B.Bytes, B.concat(Cat.wires(xs)), Bytes.wire(Cat.concat(xs)), Cat.bridge(xs)) :
    {Done{_} == Done{Bytes.wire(Cat.concat(xs))} : Result<&1, &1, String, B.Bytes>}
  {==}

def push(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +body: Bytes.View, +b: String, +delim: String, +acc: List<&2, Bytes.View>,
    allowed: {Mp.enc.ctype.ok(c) == True{} : Bool}, miss: {B.find(Bytes.wire(body), delim) == (Bytes.wire(body), None{}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.enc.part(Done{Cat.wires(acc)}, wire(Part{n, f, c, body}), b, delim) ==
      Done{Cat.wires(Con{Slice.packed("\r\n"), Con{body, Con{Slice.packed(Mp.enc.head(b, n, f, c)), acc}}})} : Result<&1, &1, String, List<&1, B.Bytes>>}:
  +h = Mp.enc.head(b, n, f, c)
  -t = Cat.wires(acc)
  -xs = Cat.wires(Con{Slice.packed("\r\n"), Con{body, Con{Slice.packed(h), acc}}})
  %Equal.sym(B.Bytes & Maybe<&2, U32>, Mp.search(delim, Bytes.wire(body)), B.find(Bytes.wire(body), delim), Scan.find(delim, Bytes.wire(body))) :
    {Mp.enc.body(Mp.enc.ctype.ok(c), _, h, t) == Done{xs} : Result<&1, &1, String, List<&1, B.Bytes>>}
  %Equal.sym(Bool, Mp.enc.ctype.ok(c), True{}, allowed) :
    {Mp.enc.body(_, B.find(Bytes.wire(body), delim), h, t) == Done{xs} : Result<&1, &1, String, List<&1, B.Bytes>>}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(body), delim), (Bytes.wire(body), None{}), miss) :
    {Mp.enc.found(_, h, t) == Done{xs} : Result<&1, &1, String, List<&1, B.Bytes>>}
  %Equal.sym(B.Bytes, B.from_string("\r\n"), Bytes.wire(Slice.packed("\r\n")), Slice.from_string("\r\n")) :
    {Done{Con{_, Con{Bytes.wire(body), Con{B.from_string(h), t}}}} == Done{xs} : Result<&1, &1, String, List<&1, B.Bytes>>}
  %Equal.sym(B.Bytes, B.from_string(h), Bytes.wire(Slice.packed(h)), Slice.from_string(h)) :
    {Done{Con{Bytes.wire(Slice.packed("\r\n")), Con{Bytes.wire(body), Con{_, t}}}} == Done{xs} : Result<&1, &1, String, List<&1, B.Bytes>>}
  {==}

def go(+ps: List<&2, Part>, +b: String, +delim: String, +acc: List<&2, Bytes.View>, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(delim), bound), valid: Allowed(ps, delim, bound)) ->
    {Mp.enc.go(parts(ps), b, delim, Done{Cat.wires(acc)}) ==
      Done{Bytes.wire(Cat.concat(List.reverse(&2, Bytes.View, rev_pieces(ps, b, acc))))} : Result<&1, &1, String, B.Bytes>}:
  match ps valid:
    case Nil{} Unit{}: finish(b, acc)
    case Con{Part{+n, +f, +c, +body}, +rest} Tuple{ct, Tuple{miss, Tuple{canonical, Tuple{room, tail}}}}:
      +next : List<&2, Bytes.View> = Con{Slice.packed("\r\n"), Con{body, Con{Slice.packed(Mp.enc.head(b, n, f, c)), acc}}}
      step = push(n, f, c, body, b, delim, acc, ct, Find.miss(body, delim, bound, canonical, room, wide, nf, miss))
      %Equal.sym(Result<&1, &1, String, List<&1, B.Bytes>>, Mp.enc.part(Done{Cat.wires(acc)}, wire(Part{n, f, c, body}), b, delim),
          Done{Cat.wires(next)}, step) :
        {Mp.enc.go(parts(rest), b, delim, _) == Done{Bytes.wire(Cat.concat(List.reverse(&2, Bytes.View, rev_pieces(rest, b, next))))} : Result<&1, &1, String, B.Bytes>}
      go(rest, b, delim, next, bound, wide, nf, tail)

def encode(+b: String, +ps: List<&2, Part>, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    boundary: {Mp.boundary.ok(b) == True{} : Bool}, nf: N.lt(String.length("\r\n--" ++ b), bound), valid: Allowed(ps, "\r\n--" ++ b, bound)) ->
    {Mp.encode(b, parts(ps)) == Done{Bytes.wire(Cat.concat(List.reverse(&2, Bytes.View, rev_pieces(ps, b, Nil{}))))} : Result<&1, &1, String, B.Bytes>}:
  %Equal.sym(Bool, Mp.boundary.ok(b), True{}, boundary) :
    {Mp.encode.if(_, b, parts(ps)) == Done{Bytes.wire(Cat.concat(List.reverse(&2, Bytes.View, rev_pieces(ps, b, Nil{}))))} : Result<&1, &1, String, B.Bytes>}
  go(ps, b, "\r\n--" ++ b, Nil{}, bound, wide, nf, valid)

def pieces(ps: List<&2, Part>, +b: String, tail: List<&2, Bytes.View>) -> List<&2, Bytes.View>:
  match ps:
    case Nil{}: Con{Slice.packed("--" ++ b ++ "--\r\n"), tail}
    case Con{Part{n, f, c, body}, t}:
      Con{Slice.packed(Mp.enc.head(b, n, f, c)), Con{body, Con{Slice.packed("\r\n"), pieces(t, b, tail)}}}

def order(+ps: List<&2, Part>, +b: String, +stack: List<&2, Bytes.View>, +tail: List<&2, Bytes.View>) ->
    {List.reverse.go(&2, Bytes.View, rev_pieces(ps, b, stack), tail) ==
      List.reverse.go(&2, Bytes.View, stack, pieces(ps, b, tail)) : List<&2, Bytes.View>}:
  match ps:
    case Nil{}: {==}
    case Con{Part{+n, +f, +c, +body}, +rest}:
      order(rest, b, Con{Slice.packed("\r\n"), Con{body, Con{Slice.packed(Mp.enc.head(b, n, f, c)), stack}}}, tail)

def encode_forward(+b: String, +ps: List<&2, Part>, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    boundary: {Mp.boundary.ok(b) == True{} : Bool}, nf: N.lt(String.length("\r\n--" ++ b), bound), valid: Allowed(ps, "\r\n--" ++ b, bound)) ->
    {Mp.encode(b, parts(ps)) == Done{Bytes.wire(Cat.concat(pieces(ps, b, Nil{})))} : Result<&1, &1, String, B.Bytes>}:
  %order(ps, b, Nil{}, Nil{}) : {Mp.encode(b, parts(ps)) == Done{Bytes.wire(Cat.concat(_))} : Result<&1, &1, String, B.Bytes>}
  encode(b, ps, bound, wide, boundary, nf, valid)

def allowed_cons(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +body: Bytes.View, +rest: List<&2, Part>, +delim: String, +bound: Nat,
    +ct: {Mp.enc.ctype.ok(c) == True{} : Bool}, +miss: {Search.seek(Bytes.observe(body), delim, 0n) == None{} : Maybe<&2, Nat>},
    +canonical: Bytes.Canonical(body), +room: Bytes.room(Bytes.count(body), bound),
    both: Allowed(rest, delim, bound) & Allowed(rest, delim, bound)) ->
    Allowed(Con{Part{n, f, c, body}, rest}, delim, bound) & Allowed(Con{Part{n, f, c, body}, rest}, delim, bound):
  (a, b) = both
  ((ct, (miss, (canonical, (room, a)))), (ct, (miss, (canonical, (room, b)))))

def allowed_pair(+ps: List<&2, Part>, +delim: String, +bound: Nat, h: Allowed(ps, delim, bound)) ->
    Allowed(ps, delim, bound) & Allowed(ps, delim, bound):
  match ps h:
    case Nil{} Unit{}: (Unit{}, Unit{})
    case Con{Part{+n, +f, +c, +body}, +rest} Tuple{ct, Tuple{miss, Tuple{canonical, Tuple{room, tail}}}}:
      allowed_cons(n, f, c, body, rest, delim, bound, ct, miss, canonical, room, allowed_pair(rest, delim, bound, tail))
