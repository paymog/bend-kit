import Base
import ./regex.bend as R
import ./ast-required-end-proof.bend as End
import ./ast-reverse-proof.bend as Rev
import ./ast-reverse-compose-proof.bend as C
import ./byte-reverse-compile-proof.bend as Compile
import ./byte-reverse-reads-proof.bend as Read
import ./byte-reverse-derived-path-proof.bend as Trace
import ./byte-reverse-trail-proof.bend as Trail
import ./byte-literal-spelling-proof.bend as Offset
import ./emit-reverse-path-proof.bend as Emit
import ./pike-ast-fragment-proof.bend as Fragment
import ./pike-ast-invert-proof.bend as Invert
import ./closure-coverage-proof.bend as Closure
import ./capture-required-offset-proof.bend as Anchor
import ./capture-byte-required-proof.bend as Required
import ./pike-path-proof.bend as P
import ./pike-source-proof.bend as Origin
import ./pike-path-forward-proof.bend as F
import ./pike-required-witness-proof.bend as Witness
import ./pike-compile-witness-proof.bend as Match
import ./capture-str-restart-proof.bend as Restart
import ./capture-dfa-advance-proof.bend as A
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Pack
import ../bytes/bytes.bend as Local
import ../encoding/utf8-spec.bend as Utf8
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def reads(+whole: String, +pre: String, +lead: String, +rest: String, +c: U32, +limit: Nat, +top: Read.Capacity<limit>,
    +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), +ascii: {U32.is_lt(c, 128) == True{} : Bool},
    split: {whole == (pre ++ lead) ++ SCon{Chr{c}, rest} : String}) ->
    Read.Reads<SCon{Chr{c}, String.reverse(lead)}, Pack.from_string(Utf8.encode(whole)),
      (Offset.offset(Utf8.encode(pre ++ lead)) + 1 : U32), Offset.offset(Utf8.encode(pre))>:
  +enc = Utf8.encode(whole)
  +p = Utf8.encode(pre)
  +q = Utf8.encode(pre ++ lead)
  +r = Utf8.encode(rest)
  +last : String = SCon{Chr{c}, r}
  +split_bytes = Anchor.append.ascii(whole, pre ++ lead, c, rest, ascii, split)
  +lead_bytes = Align.encode.split(pre ++ lead, pre, lead, {==})
  +tail : Read.Reads<String.reverse(lead), Pack.from_string(enc), Offset.offset(q), Offset.offset(p)> = (
    %Equal.sym(String, q, p ++ Utf8.encode(lead), lead_bytes) : Read.Reads<String.reverse(lead), Pack.from_string(enc), Offset.offset(_), Offset.offset(p)>
    Read.packed(lead, enc, p, last, limit, top, cap,
      (%lead_bytes : {enc == _ ++ last : String}; split_bytes)))
  %Pack.advance_snoc(q, c) : Read.Reads<SCon{Chr{c}, String.reverse(lead)}, Pack.from_string(enc), _, Offset.offset(p)>
  Read.read.ascii(enc, q, r, c, String.reverse(lead), Offset.offset(p), limit, top, cap, ascii, split_bytes, tail)

def emitted(+p: R.Node, +c: U32, +rest: String, +tree: T.Tree<U32>, +i: U32, +base: U32, +bits: R.Bits,
    ready: Compile.Ready(Some{bits}, p), read: Read.Reads<SCon{Chr{c}, rest}, tree, i, base>,
    path: Emit.Output(p, SCon{Chr{c}, rest})) -> Trail.Search(tree, i, bits, base):
  (walk, accept) = path
  Trace.generated(c, rest, p, tree, i, base, bits, Fragment.exit(R.reverse.node(p), 0), ready, read, walk, accept)

def trace(+p: R.Node, +c: U32, +rest: String, +tree: T.Tree<U32>, +i: U32, +base: U32, +bits: R.Bits,
    +ready: Compile.Ready(Some{bits}, p), read: Read.Reads<SCon{Chr{c}, rest}, tree, i, base>,
    plain: {R.reverse.ok(p) == True{} : Bool}, path: C.Any(R.reverse.node(p), SCon{Chr{c}, rest}, None{}, SNil{})) -> Trail.Search(tree, i, bits, base):
  (+code, (+zero, (+tags, +eq))) = ready
  +xs = Compile.code(p)
  emitted(p, c, rest, tree, i, base, bits, (code, (zero, (tags, eq))), read,
    Emit.code(p, SCon{Chr{c}, rest}, 32n, Invert.Capacity{{==}}, Closure.cap(Closure.Context{xs, None{}, None{}}, code), plain, path))

def Route(+re: R.Regex, +whole: String, +pre: String, +c: U32, +reverse: Maybe<&2, R.Bits>) -> Data:
  +enc = Utf8.encode(whole)
  -buf : Bytes.Bytes = Bytes.Bytes{Local.count(enc, 0), T.reify(U32, Pack.from_string(enc))}
  Required.Checked<re, buf, Required.must(re, buf, reverse, c), Offset.offset(Utf8.encode(pre))>

def with.point(+reverse: Maybe<&2, R.Bits>, +re: R.Regex, +whole: String, +pre: String, +lead: String, +c: U32,
    point: Anchor.OffsetAt(whole, pre, lead, c),
    trail: Required.Witness(reverse, Pack.from_string(Utf8.encode(whole)), Offset.offset(Utf8.encode(pre ++ lead)), Offset.offset(Utf8.encode(pre)))) ->
    Route(re, whole, pre, c, reverse):
  ((inside, seen), _) = point
  +enc = Utf8.encode(whole)
  Required.route(reverse, re, Pack.from_string(enc), Local.count(enc, 0), c, Offset.offset(Utf8.encode(pre ++ lead)),
    Offset.offset(Utf8.encode(pre)), inside, seen, trail)

def anchored(+re: R.Regex, +whole: String, +pre: String, +lead: String, +rest: String, +c: U32, +bits: R.Bits, +p: R.Node,
    +limit: Nat, +top: Read.Capacity<limit>, +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit),
    +ascii: {U32.is_lt(c, 128) == True{} : Bool}, +split: {whole == (pre ++ lead) ++ SCon{Chr{c}, rest} : String},
    plain: {R.reverse.ok(p) == True{} : Bool}, path: C.Any(R.reverse.node(p), SCon{Chr{c}, String.reverse(lead)}, None{}, SNil{}),
    ready: Compile.Ready(Some{bits}, p)) -> Route(re, whole, pre, c, Some{bits}):
  +point = Anchor.placed(whole, pre, lead, rest, c, limit, Read.word(limit, top), cap, ascii, split)
  +enc = Utf8.encode(whole)
  +t = Pack.from_string(enc)
  +w = Offset.offset(Utf8.encode(pre ++ lead))
  +b = Offset.offset(Utf8.encode(pre))
  with.point(Some{bits}, re, whole, pre, lead, c, point,
    Trail.run(t, (w + 1 : U32), bits, b,
      trace(p, c, String.reverse(lead), t, (w + 1 : U32), b, bits, ready, reads(whole, pre, lead, rest, c, limit, top, cap, ascii, split), plain, path)))

def node(m: Maybe<&2, R.Node>) -> R.Node:
  match m:
    case None{}:
      R.NEmpty{}
    case Some{n}:
      n

def anchor(+re: R.Regex, +n: R.Node, +whole: String, +pre: String, +suffix: String, +c: U32, +bits: R.Bits, +p: R.Node, +limit: Nat,
    +top: Read.Capacity<limit>, +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit),
    +plain: {R.reverse.ok(n) == True{} : Bool}, +selected: {R.required.prefix(n) == Some{p} : Maybe<&2, R.Node>},
    full: {whole == pre ++ suffix : String}, ready: Compile.Ready(Some{bits}, p), found: Rev.Anchored(n, suffix, c)) ->
    Route(re, whole, pre, c, Some{bits}):
  (+e, (+lead, (+rest, (+eq, (+ascii, (part, proof)))))) = found
  +q = End.node(e, c)
  +split = Anchor.root.split(whole, pre, suffix, lead, rest, c, full, part)
  +same : {q == p : R.Node} = Equal.cong(Maybe<&2, R.Node>, R.Node, node, Some{q}, Some{p},
    Equal.trans(Maybe<&2, R.Node>, Some{q}, R.required.prefix(n), Some{p},
      Equal.sym(Maybe<&2, R.Node>, R.required.prefix(n), Some{q}, eq), selected))
  +path : C.Any(R.reverse.node(p), SCon{Chr{c}, String.reverse(lead)}, None{}, SNil{}) =
    (%same : C.Any(R.reverse.node(_), SCon{Chr{c}, String.reverse(lead)}, None{}, SNil{}); proof)
  anchored(re, whole, pre, lead, rest, c, bits, p, limit, top, cap, ascii, split,
    (%selected : Rev.PrefixOK(_); Rev.prefix(n, plain)), path, ready)

def direct(+re: R.Regex, +whole: String, +pre: String, +suffix: String, +c: U32, +limit: Nat, top: Read.Capacity<limit>,
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), full: {whole == pre ++ suffix : String},
    hit: Anchor.Occurs(suffix, c)) -> Route(re, whole, pre, c, None{}):
  (+lead, (+rest, (ascii, part))) = hit
  with.point(None{}, re, whole, pre, lead, c,
    Anchor.placed(whole, pre, lead, rest, c, limit, Read.word(limit, top), cap, ascii,
      Anchor.root.split(whole, pre, suffix, lead, rest, c, full, part)), Unit{})

def chosen(reverse: Maybe<&2, R.Bits>, +re: R.Regex, +n: R.Node, +whole: String, +pre: String, +suffix: String, +prev: Maybe<&2, Char>,
    +c: U32, +fuel: Nat, +limit: Nat, top: Read.Capacity<limit>, cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit),
    full: {whole == pre ++ suffix : String}, compiled: Compile.Produced(reverse, n), hit: End.Witness(n, fuel, suffix, prev, c)) ->
    Route(re, whole, pre, c, reverse):
  match reverse:
    case None{}:
      direct(re, whole, pre, suffix, c, limit, top, cap, full, Anchor.occurs(n, fuel, suffix, prev, c, hit))
    case Some{+bits}:
      (+plain, (+p, (selected, ready))) = compiled
      anchor(re, n, whole, pre, suffix, c, bits, p, limit, top, cap, plain, selected, full, ready, Rev.anchor(n, fuel, suffix, prev, c, plain, hit))

def previous(at: P.At) -> Maybe<&2, Char>:
  P.At{_, prev, _} = at
  prev

def Rooted(+re: R.Regex, +whole: String, +c: U32, at: P.At, root: P.Root(Origin.Source{whole, 0, None{}}, at)) -> Data:
  P.At{_, _, _} = at
  (+pre, _) = root
  Route(re, whole, pre, c, Compile.reverse(re))

def rooted(+re: R.Regex, +n: R.Node, +whole: String, +c: U32, +fuel: Nat, +limit: Nat, top: Read.Capacity<limit>,
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), at: P.At, root: P.Root(Origin.Source{whole, 0, None{}}, at),
    compiled: Compile.Produced(Compile.reverse(re), n), hit: End.Witness(n, fuel, P.text(at), previous(at), c)) ->
    Rooted(re, whole, c, at, root):
  P.At{_, +prev, +suffix} = at
  (+pre, (split, _)) = root
  chosen(Compile.reverse(re), re, n, whole, pre, suffix, prev, c, fuel, limit, top, cap, split, compiled, hit)

def Routed(+re: R.Regex, +whole: String, answer: A.Answer(), required: Maybe<&2, U32>) -> Data:
  match answer required:
    case Some{_} Some{c}:
      +Sigma<P.At, at => +Sigma<P.Root(Origin.Source{whole, 0, None{}}, at), root => Rooted(re, whole, c, at, root)>>
    case None{} _:
      Unit
    case Some{_} None{}:
      Unit

def successful(+re: R.Regex, +n: R.Node, +whole: String, +c: U32, +limit: Nat, top: Read.Capacity<limit>,
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), compiled: Compile.Produced(Compile.reverse(re), n),
    +start: P.At, +finish: F.Point, +root: P.Root(Origin.Source{whole, 0, None{}}, start),
    hit: Witness.RequiredAt(n, F.Point{start, 0, Restart.init(re)}, finish, Some{c})) ->
    +Sigma<P.Root(Origin.Source{whole, 0, None{}}, start), r => Rooted(re, whole, c, start, r)>:
  P.At{_, _, _} = start
  F.Point{_, _, _} = finish
  (_, (_, (_, (+fuel, proof)))) = hit
  (root, rooted(re, n, whole, c, fuel, limit, top, cap, start, root, compiled, proof))

def matched(answer: A.Answer(), required: Maybe<&2, U32>, +re: R.Regex, +n: R.Node, +whole: String, +limit: Nat, top: Read.Capacity<limit>,
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), compiled: Compile.Produced(Compile.reverse(re), n),
    eq: {R.required(n) == required : Maybe<&2, U32>},
    witness: Witness.Routed(Origin.Source{whole, 0, None{}}, n, Restart.init(re), answer)) ->
    Routed(re, whole, answer, required):
  match answer required:
    case Some{+caps} Some{+c}:
      (+end, (+pc, (+at, (root, hit)))) = witness
      (at, successful(re, n, whole, c, limit, top, cap, compiled, at, F.Point{end, pc, caps}, root,
        (%eq : Witness.RequiredAt(n, F.Point{at, 0, Restart.init(re)}, F.Point{end, pc, caps}, _); hit)))
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}

def required(re: R.Regex) -> Maybe<&2, U32>:
  R.Regex{_, _, _, _, _, _, _, _, c, _, _, _, _} = re
  c

def compiled(+re: R.Regex, +whole: String, +limit: Nat, top: Read.Capacity<limit>,
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), found: Match.Compiled(re, True{}, whole)) ->
    Routed(re, whole, Match.finish(re, whole), required(re)):
  (+n, (+groups, (+same, (ready, (_, hit))))) = found
  +want : {R.required(n) == required(re) : Maybe<&2, U32>} = Equal.cong(R.Regex, Maybe<&2, U32>, required, R.build(n, groups), re, same)
  matched(Match.finish(re, whole), required(re), re, n, whole, limit, top, cap, ready, want, hit)
