import Base
import ./tty.bend as Tty
import ./text.bend as T
import ./grapheme-proof.bend as G
import ./width-proof.bend as W
import bend-kit-unicode@0.1.0.0/unicode.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolP
import ./width.bend as Width
import bend-kit-unicode@0.1.0.0/tables.bend as Tables

def blanks(n: Nat) -> String:
  String.repeat(" ", n)

def ended(z: U.Gr) -> U32:
  T.width.go(G.finish(z), 0)

def space_state(cur: String, out: G.Clusters()) -> U.Gr:
  U.Gr{0, False{}, 0, 0, cur, out}

def space_cut(z: U.Gr) -> Bool:
  match z:
    case U.Gr{p, ri, ep, i, cur, out}: U.brk(p, 0, ri, ep, i)

def add_space(z: U.Gr) -> U.Gr:
  U.gr.step(z, 32)

def free_space(+cur: String, +out: G.Clusters()) -> G.Cut(space_state(cur, out), 32):
  {==}

def add_past(+t: String, +back: G.Clusters()) ->
    {ended(G.scan(t, G.pushed(G.seed(32), back))) ==
      U32.add(T.width.go(G.rev(back), 0), ended(G.scan(t, G.seed(32)))) : U32}:
  +x = G.rev(back)
  +y = G.finish(G.scan(t, G.seed(32)))
  %Equal.sym(G.Clusters(), G.finish(G.scan(t, G.pushed(G.seed(32), back))), G.cat(x, y), G.finish_scan_push(t, G.seed(32), back)) :
    {T.width.go(_, 0) == U32.add(T.width.go(x, 0), T.width.go(y, 0)) : U32}
  %Equal.sym(U32, T.width.go(G.cat(x, y), 0), T.width.go(y, T.width.go(x, 0)), W.fold_cat(x, y, 0)) :
    {_ == U32.add(T.width.go(x, 0), T.width.go(y, 0)) : U32}
  W.plus(y, T.width.go(x, 0))

def space_succ(+n: Nat) -> {U32.add(1, U32.from_nat(n)) == U32.from_nat(1n+n) : U32}:
  Equal.trans(U32, U32.add(1, U32.from_nat(n)), U32.add(U32.from_nat(n), 1), U32.inc(U32.from_nat(n)),
    W.comm(1, U32.from_nat(n)), L.u32_add_one(U32.from_nat(n)))

def space_width(n: Nat) -> {ended(G.scan(blanks(n), G.seed(32))) == U32.from_nat(1n+n) : U32}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      %Equal.sym(U32, ended(G.scan(blanks(m), G.pushed(G.seed(32), [" "]))), U32.add(1, ended(G.scan(blanks(m), G.seed(32)))), add_past(blanks(m), [" "])) :
        {_ == U32.from_nat(2n+m) : U32}
      %Equal.sym(U32, ended(G.scan(blanks(m), G.seed(32))), U32.from_nat(1n+m), space_width(m)) :
        {U32.add(1, _) == U32.from_nat(2n+m) : U32}
      space_succ(1n+m)

def positive_spaces(+n: Nat, +back: G.Clusters()) ->
    {ended(G.scan(blanks(n), G.pushed(G.seed(32), back))) == U32.add(T.width.go(G.rev(back), 0), U32.from_nat(1n+n)) : U32}:
  +w = T.width.go(G.rev(back), 0)
  Equal.trans(U32, ended(G.scan(blanks(n), G.pushed(G.seed(32), back))), U32.add(w, ended(G.scan(blanks(n), G.seed(32)))),
    U32.add(w, U32.from_nat(1n+n)), add_past(blanks(n), back),
    Equal.cong(U32, U32, x => U32.add(w, x), ended(G.scan(blanks(n), G.seed(32))), U32.from_nat(1n+n), space_width(n)))

def free_tail(n: Nat, +cur: String, +out: G.Clusters()) ->
    {ended(G.scan(blanks(n), space_state(cur, out))) == U32.add(ended(space_state(cur, out)), U32.from_nat(n)) : U32}:
  match n:
    case 0n: Equal.sym(U32, U32.add(ended(space_state(cur, out)), 0), ended(space_state(cur, out)), W.add_zero(ended(space_state(cur, out))))
    case 1n+ +m:
      %Equal.sym(U.Gr, add_space(space_state(cur, out)), G.pushed(G.seed(32), G.closed(space_state(cur, out))), free_space(cur, out)) :
        {ended(G.scan(blanks(m), _)) == U32.add(ended(space_state(cur, out)), U32.from_nat(1n+m)) : U32}
      positive_spaces(m, G.closed(space_state(cur, out)))

def no_vs(+s: String) -> {T.vs16(String.append(s, " ")) == T.vs16(s) : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(Bool, Bool, r => Bool.or(U32.is_eq(c, 65039), r), T.vs16(String.append(t, " ")), T.vs16(t), no_vs(t))

def cluster_space(+s: String, h: {String.is_empty(s) == False{} : Bool}) ->
    {T.cluster(String.append(s, " ")) == T.cluster(s) : U32}:
  match s:
    case SNil{}: Empty.absurd({1 == 0 : U32}, BoolP.true_ne_false()(h))
    case SCon{Chr{+c}, +t}:
      %Equal.sym(Bool, T.vs16(String.append(t, " ")), T.vs16(t), no_vs(t)) :
        {Bool.pick(U32, Bool.and(U32.is_eq(Width.w(c), 1), _), 2, Width.w(c)) == T.cluster(SCon{Chr{c}, t}) : U32}
      {==}

def reverse_acc(+s: String, +a: String, +b: String) ->
    {String.reverse.go(s, String.append(a, b)) == String.append(String.reverse.go(s, a), b) : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h, +t}: reverse_acc(t, SCon{h, a}, b)

def reverse_nonempty(+s: String, +c: Char, +a: String) -> {String.is_empty(String.reverse.go(s, SCon{c, a})) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{+h, +t}: reverse_nonempty(t, h, SCon{c, a})

def nonempty_reverse(+s: String, h: {String.is_empty(s) == False{} : Bool}) -> {String.is_empty(String.reverse(s)) == False{} : Bool}:
  match s:
    case SNil{}: h
    case SCon{+c, +t}: reverse_nonempty(t, c, "")

def add_last(+g: String, +past: G.Clusters()) ->
    {T.width.go(G.rev(Con{g, past}), 0) == U32.add(T.width.go(G.rev(past), 0), T.cluster(g)) : U32}:
  %Equal.sym(G.Clusters(), G.rev(Con{g, past}), G.cat(G.rev(past), [g]), G.rev_acc(past, Nil{}, [g])) :
    {T.width.go(_, 0) == U32.add(T.width.go(G.rev(past), 0), T.cluster(g)) : U32}
  W.fold_cat(G.rev(past), [g], 0)

def glued(+cur: String, +out: G.Clusters(), h: {String.is_empty(cur) == False{} : Bool}) ->
    {ended(space_state(SCon{' ', cur}, out)) == T.width.go(G.rev(Con{String.reverse(cur), out}), 0) : U32}:
  +g = String.reverse(cur)
  +e = cluster_space(g, nonempty_reverse(cur, h))
  %Equal.sym(String, String.reverse(SCon{' ', cur}), String.append(g, " "), reverse_acc(cur, "", " ")) :
    {T.width.go(G.rev(Con{_, out}), 0) == T.width.go(G.rev(Con{g, out}), 0) : U32}
  %Equal.sym(U32, T.width.go(G.rev(Con{String.append(g, " "), out}), 0), U32.add(T.width.go(G.rev(out), 0), T.cluster(String.append(g, " "))), add_last(String.append(g, " "), out)) :
    {_ == T.width.go(G.rev(Con{g, out}), 0) : U32}
  %Equal.sym(U32, T.width.go(G.rev(Con{g, out}), 0), U32.add(T.width.go(G.rev(out), 0), T.cluster(g)), add_last(g, out)) :
    {U32.add(T.width.go(G.rev(out), 0), T.cluster(String.append(g, " "))) == _ : U32}
  Equal.cong(U32, U32, x => U32.add(T.width.go(G.rev(out), 0), x), T.cluster(String.append(g, " ")), T.cluster(g), e)

def stopped(flag: Bool, keep: U32) ->
    {Bool.pick(U32, Bool.and(flag, False{}), 2, Bool.pick(U32, Bool.and(flag, False{}), keep, 0)) == 0 : U32}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def cursor(z: U.Gr) -> String:
  match z:
    case U.Gr{p, ri, ep, i, c, out}: c

def gathered(z: U.Gr) -> G.Clusters():
  match z:
    case U.Gr{p, ri, ep, i, c, out}: out

def step_white(+z: U.Gr) -> {add_space(z) == U.gr.cut(space_cut(z), 0, False{}, 0, 0, 32, cursor(z), gathered(z)) : U.Gr}:
  match z:
    case U.Gr{+p, +ri, +ep, +i, +cur, +out}:
      +b = U.brk(p, 0, ri, ep, i)
      %Equal.sym(U32, U.next.ep(0, ep), 0, stopped(U.eq(ep, 1), 1)) :
        {U.gr.cut(b, 0, False{}, _, U.next.incb(0, i), 32, cur, out) ==
          U.gr.cut(b, 0, False{}, 0, 0, 32, cur, out) : U.Gr}
      %Equal.sym(U32, U.next.incb(0, i), 0, stopped(U32.is_ne(i, 0), i)) :
        {U.gr.cut(b, 0, False{}, 0, _, 32, cur, out) == U.gr.cut(b, 0, False{}, 0, 0, 32, cur, out) : U.Gr}
      {==}

def nonempty_cut(b: Bool, +q: U32, +ri: Bool, +ep: U32, +i: U32, +c: U32, +cur: String, +out: G.Clusters()) ->
    {String.is_empty(cursor(U.gr.cut(b, q, ri, ep, i, c, cur, out))) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def nonempty_step(+z: U.Gr, +c: U32) -> {String.is_empty(cursor(U.gr.step(z, c))) == False{} : Bool}:
  match z:
    case U.Gr{+p, +ri, +ep, +i, +cur, +out}:
      +q = Tables.gb(c)
      nonempty_cut(U.brk(p, q, ri, ep, i), q, U.next.ri(p, q, ri), U.next.ep(q, ep), U.next.incb(q, i), c, cur, out)

def nonempty_scan(+s: String, +z: U.Gr, h: {String.is_empty(cursor(z)) == False{} : Bool}) ->
    {String.is_empty(cursor(G.scan(s, z))) == False{} : Bool}:
  match s:
    case SNil{}: h
    case SCon{Chr{+c}, +t}: nonempty_scan(t, U.gr.step(z, c), nonempty_step(z, c))

def gain(n: Nat, split: Bool) -> Nat:
  match n split:
    case 0n _: 0n
    case 1n+p True{}: 1n+p
    case 1n+p False{}: p

def first_space(b: Bool, +z: U.Gr, +n: Nat, e: {space_cut(z) == b : Bool}, h: {String.is_empty(cursor(z)) == False{} : Bool}) ->
    {ended(G.scan(blanks(1n+n), z)) == U32.add(ended(z), U32.from_nat(gain(1n+n, b))) : U32}:
  match b z:
    case True{} U.Gr{+p, +ri, +ep, +i, +cur, +out}:
      +s : U.Gr = U.Gr{p, ri, ep, i, cur, out}
      %Equal.sym(U.Gr, add_space(s), U.gr.cut(space_cut(s), 0, False{}, 0, 0, 32, cur, out), step_white(s)) :
        {ended(G.scan(blanks(n), _)) == U32.add(ended(s), U32.from_nat(1n+n)) : U32}
      %Equal.sym(Bool, space_cut(s), True{}, e) :
        {ended(G.scan(blanks(n), U.gr.cut(_, 0, False{}, 0, 0, 32, cur, out))) == U32.add(ended(s), U32.from_nat(1n+n)) : U32}
      positive_spaces(n, G.closed(s))
    case False{} U.Gr{+p, +ri, +ep, +i, +cur, +out}:
      +s : U.Gr = U.Gr{p, ri, ep, i, cur, out}
      %Equal.sym(U.Gr, add_space(s), U.gr.cut(space_cut(s), 0, False{}, 0, 0, 32, cur, out), step_white(s)) :
        {ended(G.scan(blanks(n), _)) == U32.add(ended(s), U32.from_nat(n)) : U32}
      %Equal.sym(Bool, space_cut(s), False{}, e) :
        {ended(G.scan(blanks(n), U.gr.cut(_, 0, False{}, 0, 0, 32, cur, out))) == U32.add(ended(s), U32.from_nat(n)) : U32}
      %glued(cur, out, h) : {ended(G.scan(blanks(n), space_state(SCon{' ', cur}, out))) == U32.add(_, U32.from_nat(n)) : U32}
      free_tail(n, SCon{' ', cur}, out)

def after(n: Nat, +z: U.Gr, h: {String.is_empty(cursor(z)) == False{} : Bool}) ->
    {ended(G.scan(blanks(n), z)) == U32.add(ended(z), U32.from_nat(gain(n, space_cut(z)))) : U32}:
  match n:
    case 0n: Equal.sym(U32, U32.add(ended(z), 0), ended(z), W.add_zero(ended(z)))
    case 1n+ +p: first_space(space_cut(z), z, p, {==}, h)

def space_break(+s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{+c}, t}: space_cut(G.scan(t, G.seed(c)))

def empty_width(n: Nat) -> {Tty.width(blanks(n)) == U32.add(0, U32.from_nat(gain(n, True{}))) : U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +u = U32.from_nat(1n+p)
      %Equal.sym(G.Clusters(), U.graphemes(blanks(1n+p)), G.finish(G.scan(blanks(p), G.seed(32))), G.opened(32, blanks(p))) :
        {T.width.go(_, 0) == U32.add(0, u) : U32}
      %Equal.sym(U32, ended(G.scan(blanks(p), G.seed(32))), u, space_width(p)) : {_ == U32.add(0, u) : U32}
      Equal.sym(U32, U32.add(0, u), u, Equal.trans(U32, U32.add(0, u), U32.add(u, 0), u, W.comm(0, u), W.add_zero(u)))

def append_spaces(+s: String, +n: Nat) ->
    {Tty.width(String.append(s, blanks(n))) == U32.add(Tty.width(s), U32.from_nat(gain(n, space_break(s)))) : U32}:
  match s:
    case SNil{}: empty_width(n)
    case SCon{Chr{+c}, +t}:
      +z = G.scan(t, G.seed(c))
      +r = U32.from_nat(gain(n, space_cut(z)))
      %Equal.sym(G.Clusters(), U.graphemes(SCon{Chr{c}, String.append(t, blanks(n))}), G.finish(G.scan(String.append(t, blanks(n)), G.seed(c))), G.opened(c, String.append(t, blanks(n)))) :
        {T.width.go(_, 0) == U32.add(Tty.width(SCon{Chr{c}, t}), r) : U32}
      %Equal.sym(U.Gr, G.scan(String.append(t, blanks(n)), G.seed(c)), G.scan(blanks(n), z), G.scan_cat(t, blanks(n), G.seed(c))) :
        {ended(_) == U32.add(Tty.width(SCon{Chr{c}, t}), r) : U32}
      %Equal.sym(G.Clusters(), U.graphemes(SCon{Chr{c}, t}), G.finish(z), G.opened(c, t)) :
        {ended(G.scan(blanks(n), z)) == U32.add(T.width.go(_, 0), r) : U32}
      after(n, z, nonempty_scan(t, G.seed(c), {==}))
