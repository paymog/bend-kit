import Base
import ./netip.bend as Netip
import ./show-v6-fields-proof.bend as F
import ./show-v6-decode-proof.bend as D
import ./show-string-proof.bend as S
import ./show-digit-proof.bend as Digit
import ./v6-render-index-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def not.ge(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(h))
    case GT{}:
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(h))

def neq.gt(+i: Nat, +e: Nat, h: N.lt(e, i)) -> {Nat.is_eq(i, e) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(i, e), Nat.is_eq(e, i), False{}, N.is_eq_comm(i, e), Digit.lt.nonmatch(e, i, h))

def field.before(+g: U32, +i: Nat, +s: Nat, +e: Nat, +hi: N.lt(i, s), hs: N.le(s, e)) ->
  {R.field(g, i, s, e) == Bool.pick(String, Nat.is_eq(i, 0n), "", ":") ++ Netip.hex.group(g) : String}:
  +noselect = not.ge(Nat.cmp(i, s), hi)
  +ne = Digit.lt.nonmatch(i, e, N.lt_of_lt_of_le(i, s, e, hi, hs))
  %Equal.sym(Bool, Nat.is_ge(i, s), False{}, noselect) :
    {R.put(g, Bool.and(_, Nat.is_lt(i, e)), Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e))) == Bool.pick(String, Nat.is_eq(i, 0n), "", ":") ++ Netip.hex.group(g) : String}
  %Equal.sym(Bool, Nat.is_eq(i, e), False{}, ne) :
    {Bool.pick(String, Bool.or(Nat.is_eq(i, 0n), _), "", ":") ++ Netip.hex.group(g) == Bool.pick(String, Nat.is_eq(i, 0n), "", ":") ++ Netip.hex.group(g) : String}
  %Equal.sym(Bool, Bool.or(Nat.is_eq(i, 0n), False{}), Nat.is_eq(i, 0n), B.or_false(Nat.is_eq(i, 0n))) :
    {Bool.pick(String, _, "", ":") ++ Netip.hex.group(g) == Bool.pick(String, Nat.is_eq(i, 0n), "", ":") ++ Netip.hex.group(g) : String}
  {==}

def field.after(+g: U32, +i: Nat, +s: Nat, +e: Nat, hi: N.le(e, i)) ->
  {R.field(g, i, s, e) == Bool.pick(String, Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e)), "", ":") ++ Netip.hex.group(g) : String}:
  +b = Nat.is_ge(i, s)
  %Equal.sym(Bool, Nat.is_lt(i, e), False{}, N.not_lt_of_le(e, i, hi)) :
    {R.put(g, Bool.and(b, _), Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e))) == Bool.pick(String, Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e)), "", ":") ++ Netip.hex.group(g) : String}
  %Equal.sym(Bool, Bool.and(b, False{}), False{}, B.and_false(b)) :
    {R.put(g, _, Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e))) == Bool.pick(String, Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e)), "", ":") ++ Netip.hex.group(g) : String}
  {==}

def field.first(+g: U32, +s: Nat, +e: Nat, h: N.lt(s, e)) -> {R.field(g, s, s, e) == "::" : String}:
  %Equal.sym(Bool, Nat.is_ge(s, s), True{}, N.ge_of_le(s, s, N.le_refl(s))) :
    {R.put(g, Bool.and(_, Nat.is_lt(s, e)), Nat.is_eq(s, s), Bool.or(Nat.is_eq(s, 0n), Nat.is_eq(s, e))) == "::" : String}
  %Equal.sym(Bool, Nat.is_lt(s, e), True{}, h) : {R.put(g, _, Nat.is_eq(s, s), Bool.or(Nat.is_eq(s, 0n), Nat.is_eq(s, e))) == "::" : String}
  %Equal.sym(Bool, Nat.is_eq(s, s), True{}, N.is_eq_refl(s)) : {Bool.pick(String, _, "::", "") == "::" : String}
  {==}

def field.inside(+g: U32, +i: Nat, +s: Nat, +e: Nat, +hs: N.lt(s, i), he: N.lt(i, e)) -> {R.field(g, i, s, e) == "" : String}:
  +b = N.ge_of_le(i, s, N.le_of_lt(s, i, hs))
  %Equal.sym(Bool, Nat.is_ge(i, s), True{}, b) :
    {R.put(g, Bool.and(_, Nat.is_lt(i, e)), Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e))) == "" : String}
  %Equal.sym(Bool, Nat.is_lt(i, e), True{}, he) : {R.put(g, _, Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e))) == "" : String}
  %Equal.sym(Bool, Nat.is_eq(i, s), False{}, neq.gt(i, s, hs)) : {Bool.pick(String, _, "::", "") == "" : String}
  {==}

def field.mark(+g: U32, +i: Nat, +s: Nat, +e: Nat, +h: N.lt(e, i)) -> {R.field(g, i, s, e) == SCon{F.colon(), Netip.hex.group(g)} : String}:
  %Equal.sym(String, R.field(g, i, s, e), Bool.pick(String, Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e)), "", ":") ++ Netip.hex.group(g), field.after(g, i, s, e, N.le_of_lt(e, i, h))) :
    {_ == SCon{F.colon(), Netip.hex.group(g)} : String}
  %Equal.sym(Bool, Nat.is_eq(i, 0n), False{}, neq.gt(i, 0n, N.lt_of_le_of_lt(0n, e, i, N.zero_le(e), h))) :
    {Bool.pick(String, Bool.or(_, Nat.is_eq(i, e)), "", ":") ++ Netip.hex.group(g) == SCon{F.colon(), Netip.hex.group(g)} : String}
  %Equal.sym(Bool, Nat.is_eq(i, e), False{}, neq.gt(i, e, h)) :
    {Bool.pick(String, _, "", ":") ++ Netip.hex.group(g) == SCon{F.colon(), Netip.hex.group(g)} : String}
  {==}

def field.bare(+g: U32, +s: Nat, +e: Nat) -> {R.field(g, e, s, e) == Netip.hex.group(g) : String}:
  %Equal.sym(String, R.field(g, e, s, e), Bool.pick(String, Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(e, e)), "", ":") ++ Netip.hex.group(g), field.after(g, e, s, e, N.le_refl(e))) :
    {_ == Netip.hex.group(g) : String}
  %Equal.sym(Bool, Nat.is_eq(e, e), True{}, N.is_eq_refl(e)) :
    {Bool.pick(String, Bool.or(Nat.is_eq(e, 0n), _), "", ":") ++ Netip.hex.group(g) == Netip.hex.group(g) : String}
  %Equal.sym(Bool, Bool.or(Nat.is_eq(e, 0n), True{}), True{}, B.or_true(Nat.is_eq(e, 0n))) :
    {Bool.pick(String, _, "", ":") ++ Netip.hex.group(g) == Netip.hex.group(g) : String}
  {==}

def grow.lt(+a: Nat, +b: Nat, h: N.lt(a, b)) -> N.lt(a, 1n+b):
  N.lt_trans(a, b, 1n+b, h, N.lt_succ_self(b))

def after.rest(+gs: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat, +h: N.lt(e, i)) -> {R.render(gs, i, s, e) == F.rest(gs) : String}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(String, R.field(x, i, s, e), SCon{F.colon(), Netip.hex.group(x)}, field.mark(x, i, s, e, h)) :
        {_ ++ R.render(t, 1n+i, s, e) == F.rest(x <> t) : String}
      Equal.cong(String, String, u => SCon{F.colon(), Netip.hex.group(x) ++ u}, R.render(t, 1n+i, s, e), F.rest(t), after.rest(t, 1n+i, s, e, grow.lt(e, i, h)))

def after(+gs: List<&2, U32>, +s: Nat, +e: Nat) -> {R.render(gs, e, s, e) == F.plain(gs) : String}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(String, R.field(x, e, s, e), Netip.hex.group(x), field.bare(x, s, e)) : {_ ++ R.render(t, 1n+e, s, e) == F.plain(x <> t) : String}
      Equal.cong(String, String, u => Netip.hex.group(x) ++ u, R.render(t, 1n+e, s, e), F.rest(t), after.rest(t, 1n+e, s, e, N.lt_succ_self(e)))

def end.lt(+i: Nat, +p: Nat, +e: Nat, ex: {Nat.add(i, 1n+p) == e : Nat}) -> N.lt(i, e):
  %ex : N.lt(i, _)
  N.lt_add_of_pos_right(i, p)

def end.next(+i: Nat, +p: Nat, +e: Nat, ex: {Nat.add(i, 1n+p) == e : Nat}) -> {Nat.add(1n+i, p) == e : Nat}:
  %N.add_succ(i, p) : {_ == e : Nat}
  ex

def inside.rest(+k: Nat, +post: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat, +ex: {Nat.add(i, k) == e : Nat}, +h: N.lt(s, i)) ->
  {R.render(D.app(D.zeros(k), post), i, s, e) == F.plain(post) : String}:
  match k:
    case 0n:
      +done = Equal.trans(Nat, i, Nat.add(i, 0n), e, N.add_zero_sym(i), ex)
      %Equal.sym(Nat, i, e, done) : {R.render(post, _, s, e) == F.plain(post) : String}
      after(post, s, e)
    case 1n+ +p:
      %Equal.sym(String, R.field(0, i, s, e), SNil{}, field.inside(0, i, s, e, h, end.lt(i, p, e, ex))) :
        {_ ++ R.render(D.app(D.zeros(p), post), 1n+i, s, e) == F.plain(post) : String}
      inside.rest(p, post, 1n+i, s, e, end.next(i, p, e, ex), grow.lt(s, i, h))

def inside(+p: Nat, +post: List<&2, U32>, +s: Nat, +e: Nat, +ex: {Nat.add(s, 1n+p) == e : Nat}) ->
  {R.render(D.app(D.zeros(1n+p), post), s, s, e) == "::" ++ F.plain(post) : String}:
  %Equal.sym(String, R.field(0, s, s, e), "::", field.first(0, s, e, end.lt(s, p, e, ex))) :
    {_ ++ R.render(D.app(D.zeros(p), post), 1n+s, s, e) == "::" ++ F.plain(post) : String}
  Equal.cong(String, String, u => "::" ++ u, R.render(D.app(D.zeros(p), post), 1n+s, s, e), F.plain(post),
    inside.rest(p, post, 1n+s, s, e, end.next(s, p, e, ex), N.lt_succ_self(s)))

def field.before.mark(+g: U32, +i: Nat, +s: Nat, +e: Nat, hi: N.lt(i, s), hp: N.lt(0n, i), he: N.le(s, e)) ->
  {R.field(g, i, s, e) == SCon{F.colon(), Netip.hex.group(g)} : String}:
  %Equal.sym(String, R.field(g, i, s, e), Bool.pick(String, Nat.is_eq(i, 0n), "", ":") ++ Netip.hex.group(g), field.before(g, i, s, e, hi, he)) :
    {_ == SCon{F.colon(), Netip.hex.group(g)} : String}
  %Equal.sym(Bool, Nat.is_eq(i, 0n), False{}, neq.gt(i, 0n, hp)) :
    {Bool.pick(String, _, "", ":") ++ Netip.hex.group(g) == SCon{F.colon(), Netip.hex.group(g)} : String}
  {==}

def before.rest(+pre: List<&2, U32>, +tail: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat, +fin: String,
  +eq: {Nat.add(i, D.len(pre)) == s : Nat}, +pos: N.lt(0n, i), +se: N.le(s, e), done: {R.render(tail, s, s, e) == fin : String}) ->
  {R.render(D.app(pre, tail), i, s, e) == F.rest(pre) ++ fin : String}:
  match pre:
    case Nil{}:
      +at = Equal.trans(Nat, i, Nat.add(i, 0n), s, N.add_zero_sym(i), eq)
      %Equal.sym(Nat, i, s, at) : {R.render(tail, _, s, e) == fin : String}
      done
    case Con{+x, +t}:
      +q = Netip.hex.group(x)
      +rest = F.rest(t)
      +left = R.render(D.app(t, tail), 1n+i, s, e)
      %Equal.sym(String, R.field(x, i, s, e), SCon{F.colon(), q}, field.before.mark(x, i, s, e, end.lt(i, D.len(t), s, eq), pos, se)) :
        {_ ++ left == F.rest(x <> t) ++ fin : String}
      %Equal.sym(String, left, rest ++ fin, before.rest(t, tail, 1n+i, s, e, fin, end.next(i, D.len(t), s, eq), grow.lt(0n, i, pos), se, done)) :
        {SCon{F.colon(), q} ++ _ == F.rest(x <> t) ++ fin : String}
      Equal.cong(String, String, u => SCon{F.colon(), u}, q ++ (rest ++ fin), (q ++ rest) ++ fin,
        Equal.sym(String, (q ++ rest) ++ fin, q ++ (rest ++ fin), S.append.assoc(q, rest, fin)))

def before.first(+x: U32, +pre: List<&2, U32>, +tail: List<&2, U32>, +e: Nat, +fin: String,
  +se: N.le(1n+D.len(pre), e), done: {R.render(tail, 1n+D.len(pre), 1n+D.len(pre), e) == fin : String}) ->
  {R.render(D.app(x <> pre, tail), 0n, 1n+D.len(pre), e) == F.plain(x <> pre) ++ fin : String}:
  +s : Nat = 1n+D.len(pre)
  +q = Netip.hex.group(x)
  +rest = F.rest(pre)
  +left = R.render(D.app(pre, tail), 1n, s, e)
  %Equal.sym(String, R.field(x, 0n, s, e), q, field.before(x, 0n, s, e, {==}, se)) : {_ ++ left == (q ++ rest) ++ fin : String}
  %Equal.sym(String, left, rest ++ fin, before.rest(pre, tail, 1n, s, e, fin, {==}, {==}, se, done)) : {q ++ _ == (q ++ rest) ++ fin : String}
  Equal.sym(String, (q ++ rest) ++ fin, q ++ (rest ++ fin), S.append.assoc(q, rest, fin))

def before.text(+pre: List<&2, U32>, +x: U32, +suffix: String) ->
  {F.before(x <> pre, suffix) == F.plain(x <> pre) ++ SCon{F.colon(), suffix} : String}:
  match pre:
    case Nil{}:
      +q = Netip.hex.group(x)
      +end : String = SCon{F.colon(), suffix}
      Equal.sym(String, (q ++ SNil{}) ++ end, q ++ end, S.append.assoc(q, SNil{}, end))
    case Con{+y, +t}:
      +q = Netip.hex.group(x)
      +next = F.plain(y <> t)
      +end : String = SCon{F.colon(), suffix}
      +rest : String = SCon{F.colon(), next}
      %Equal.sym(String, F.before(y <> t, suffix), next ++ end, before.text(t, y, suffix)) :
        {q ++ SCon{F.colon(), _} == (q ++ rest) ++ end : String}
      Equal.sym(String, (q ++ rest) ++ end, q ++ (rest ++ end), S.append.assoc(q, rest, end))

def compress(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat) ->
  {R.render(D.expanded(pre, 1n+p, post), 0n, D.len(pre), Nat.add(D.len(pre), 1n+p)) == F.gap(pre, post) : String}:
  match pre:
    case Nil{}:
      inside(p, post, 0n, 1n+p, {==})
    case Con{+x, +t}:
      +s : Nat = 1n+D.len(t)
      +e = Nat.add(s, 1n+p)
      +tail = D.app(D.zeros(1n+p), post)
      +last = F.plain(post)
      +fin = "::" ++ last
      Equal.trans(String, R.render(D.expanded(x <> t, 1n+p, post), 0n, s, e), F.plain(x <> t) ++ fin, F.gap(x <> t, post),
        before.first(x, t, tail, e, fin, N.le_add_right(s, 1n+p), inside(p, post, s, e, {==})),
        Equal.sym(String, F.gap(x <> t, post), F.plain(x <> t) ++ fin, before.text(t, x, SCon{F.colon(), last})))

def plain(+x: U32, +t: List<&2, U32>) -> {R.render(x <> t, 0n, 1n+D.len(t), 1n+D.len(t)) == F.plain(x <> t) : String}:
  +s : Nat = 1n+D.len(t)
  %Equal.sym(List<&2, U32>, x <> t, D.app(x <> t, Nil{}), Equal.sym(List<&2, U32>, D.app(x <> t, Nil{}), x <> t, D.app.nil(x <> t))) :
    {R.render(_, 0n, s, s) == F.plain(x <> t) : String}
  %S.append.nil(F.plain(x <> t)) : {R.render(D.app(x <> t, Nil{}), 0n, s, s) == _ : String}
  before.first(x, t, Nil{}, s, SNil{}, N.le_refl(s), {==})
