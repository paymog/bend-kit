import Base
import ./netip.bend as Netip
import ./show-string-proof.bend as S
import ./show-v6-fields-proof.bend as F
import bend-mathlib@0.8.0.0/bool.bend as B

def app(-T: Data, a: List<&2, T>, b: List<&2, T>) -> List<&2, T>:
  List.append(&2, T, a, b)

def empty.no_word(+x: U32, e: {Netip.hextet(SNil{}) == Some{x} : Maybe<&2, U32>}) -> Empty:
  +q = Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{x}, e)
  B.false_ne_true()(q)

def mid(+s: String, +g: U32, +w: Netip.Walk, e: {Netip.hextet(s) == Some{g} : Maybe<&2, U32>}) ->
  {Netip.v6.mid(Some{w}, s) == Some{Netip.walk.push(w, g)} : Maybe<&2, Netip.Walk>}:
  match s:
    case SNil{}:
      Empty.absurd({Netip.v6.mid(Some{w}, SNil{}) == Some{Netip.walk.push(w, g)} : Maybe<&2, Netip.Walk>}, empty.no_word(g, e))
    case SCon{+c, +t}:
      +s : String = SCon{c, t}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Walk>, m => Netip.v6.hex(w, m), Netip.hextet(s), Some{g}, e)

def last(+s: String, +g: U32, +w: Netip.Walk, e: {Netip.hextet(s) == Some{g} : Maybe<&2, U32>}, h: S.Clean(F.dot(), s)) ->
  {Netip.v6.last(Some{w}, s) == Some{Netip.walk.push(w, g)} : Maybe<&2, Netip.Walk>}:
  match s:
    case SNil{}:
      Empty.absurd({Netip.v6.last(Some{w}, SNil{}) == Some{Netip.walk.push(w, g)} : Maybe<&2, Netip.Walk>}, empty.no_word(g, e))
    case SCon{+c, +t}:
      +s : String = SCon{c, t}
      %Equal.sym(Bool, String.contains(s, "."), False{}, S.contains.none(F.dot(), s, h)) :
        {Netip.v6.last.kind(_, w, s) == Some{Netip.walk.push(w, g)} : Maybe<&2, Netip.Walk>}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Walk>, m => Netip.v6.hex(w, m), Netip.hextet(s), Some{g}, e)

def scan(fs: List<&2, String>, w: Netip.Walk) -> Maybe<&2, Netip.Walk>:
  match fs:
    case Nil{}:
      Some{w}
    case Con{h, t}:
      Netip.v6.go(t, h, Some{w})

def pushes(gs: List<&2, U32>, w: Netip.Walk) -> Netip.Walk:
  match gs:
    case Nil{}:
      w
    case Con{h, t}:
      pushes(t, Netip.walk.push(w, h))

def advance(+g: U32, +next: String, +tail: List<&2, String>, +w: Netip.Walk, h: {Netip.hextet(Netip.hex.group(g)) == Some{g} : Maybe<&2, U32>}) ->
  {scan(Netip.hex.group(g) <> next <> tail, w) == scan(next <> tail, Netip.walk.push(w, g)) : Maybe<&2, Netip.Walk>}:
  +s = Netip.hex.group(g)
  Equal.cong(Maybe<&2, Netip.Walk>, Maybe<&2, Netip.Walk>, st => Netip.v6.go(tail, next, st), Netip.v6.mid(Some{w}, s), Some{Netip.walk.push(w, g)}, mid(s, g, w, h))

def scan.plain(+gs: List<&2, U32>, +w: Netip.Walk, r: F.Ready(gs)) -> {scan(F.fields(gs), w) == Some{pushes(gs, w)} : Maybe<&2, Netip.Walk>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +tail}:
      match tail:
        case Nil{}:
          ((r, dot, slash, colon), unit) = r
          last(Netip.hex.group(g), g, w, r, dot)
        case Con{+q, +t}:
          ((rd, dot, slash, colon), rest) = r
          +w1 = Netip.walk.push(w, g)
          Equal.trans(Maybe<&2, Netip.Walk>, scan(F.fields(g <> q <> t), w), scan(F.fields(q <> t), w1), Some{pushes(q <> t, w1)},
            advance(g, Netip.hex.group(q), F.fields(t), w, rd), scan.plain(q <> t, w1, rest))

def advance.before(+gs: List<&2, U32>, +g: U32, +s: String, +fs: List<&2, String>, +w: Netip.Walk,
  rd: {Netip.hextet(Netip.hex.group(g)) == Some{g} : Maybe<&2, U32>}) ->
  {scan(app(String, F.fields(g <> gs), s <> fs), w) == scan(app(String, F.fields(gs), s <> fs), Netip.walk.push(w, g)) : Maybe<&2, Netip.Walk>}:
  match gs:
    case Nil{}:
      advance(g, s, fs, w, rd)
    case Con{+h, +t}:
      advance(g, Netip.hex.group(h), app(String, F.fields(t), s <> fs), w, rd)

def scan.before(+gs: List<&2, U32>, +s: String, +fs: List<&2, String>, +w: Netip.Walk, r: F.Ready(gs)) ->
  {scan(app(String, F.fields(gs), s <> fs), w) == scan(s <> fs, pushes(gs, w)) : Maybe<&2, Netip.Walk>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +tail}:
      ((rd, dot, slash, colon), rest) = r
      +w1 = Netip.walk.push(w, g)
      Equal.trans(Maybe<&2, Netip.Walk>, scan(app(String, F.fields(g <> tail), s <> fs), w), scan(app(String, F.fields(tail), s <> fs), w1), scan(s <> fs, pushes(tail, w1)),
        advance.before(tail, g, s, fs, w, rd), scan.before(tail, s, fs, w1, rest))

def begin(+s: String, +ss: List<&2, String>, +n: U32, h: {Netip.hextet(s) == Some{n} : Maybe<&2, U32>}) ->
  {Netip.v6(s <> ss) == Netip.v6.fin(scan(s <> ss, Netip.NoGap{Nil{}})) : Maybe<&2, Netip.Addr>}:
  match s:
    case SNil{}:
      Empty.absurd({Netip.v6(SNil{} <> ss) == Netip.v6.fin(scan(SNil{} <> ss, Netip.NoGap{Nil{}})) : Maybe<&2, Netip.Addr>}, empty.no_word(n, h))
    case SCon{c, t}:
      {==}

def acc(+gs: List<&2, U32>, a: List<&2, U32>) -> List<&2, U32>:
  List.reverse.go(&2, U32, gs, a)

def pushes.pre(+gs: List<&2, U32>, +pre: List<&2, U32>) -> {pushes(gs, Netip.NoGap{pre}) == Netip.NoGap{acc(gs, pre)} : Netip.Walk}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pushes.pre(t, x <> pre)

def pushes.post(+gs: List<&2, U32>, +pre: List<&2, U32>, +post: List<&2, U32>) -> {pushes(gs, Netip.Gap{pre, post}) == Netip.Gap{pre, acc(gs, post)} : Netip.Walk}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pushes.post(t, pre, x <> post)

def scan.post(+gs: List<&2, U32>, +pre: List<&2, U32>, h: F.Ready(gs)) ->
  {scan(F.parts(gs), Netip.Gap{pre, Nil{}}) == Some{Netip.Gap{pre, acc(gs, Nil{})}} : Maybe<&2, Netip.Walk>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Maybe<&2, Netip.Walk>, scan(F.fields(x <> t), Netip.Gap{pre, Nil{}}), Some{pushes(x <> t, Netip.Gap{pre, Nil{}})}, Some{Netip.Gap{pre, acc(x <> t, Nil{})}},
        scan.plain(x <> t, Netip.Gap{pre, Nil{}}, h),
        Equal.cong(Netip.Walk, Maybe<&2, Netip.Walk>, st => Some{st}, pushes(x <> t, Netip.Gap{pre, Nil{}}), Netip.Gap{pre, acc(x <> t, Nil{})}, pushes.post(x <> t, pre, Nil{})))

def scan.gap(+gs: List<&2, U32>, +pre: List<&2, U32>, r: F.Ready(gs)) ->
  {scan(SNil{} <> F.parts(gs), Netip.NoGap{pre}) == Some{Netip.Gap{pre, acc(gs, Nil{})}} : Maybe<&2, Netip.Walk>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      scan.post(x <> t, pre, r)

def no_gap(+g: U32, +t: List<&2, U32>, +r: F.Ready(g <> t)) ->
  {Netip.v6(F.fields(g <> t)) == Netip.v6.fill(Netip.NoGap{acc(g <> t, Nil{})}) : Maybe<&2, Netip.Addr>}:
  ((rd, dot, slash, colon), tail) = r
  +xs = F.fields(g <> t)
  +w : Netip.Walk = Netip.NoGap{Nil{}}
  +e = scan.plain(g <> t, w, r)
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.v6(xs), Netip.v6.fin(scan(xs, w)), begin(Netip.hex.group(g), F.fields(t), g, rd)) :
    {_ == Netip.v6.fill(Netip.NoGap{acc(g <> t, Nil{})}) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Maybe<&2, Netip.Walk>, scan(xs, w), Some{pushes(g <> t, w)}, e) :
    {Netip.v6.fin(_) == Netip.v6.fill(Netip.NoGap{acc(g <> t, Nil{})}) : Maybe<&2, Netip.Addr>}
  Equal.cong(Netip.Walk, Maybe<&2, Netip.Addr>, st => Netip.v6.fill(st), pushes(g <> t, w), Netip.NoGap{acc(g <> t, Nil{})}, pushes.pre(g <> t, Nil{}))

def with_gap.start(+post: List<&2, U32>, r: F.Ready(post)) ->
  {Netip.v6(F.gap.parts(Nil{}, post)) == Netip.v6.fill(Netip.Gap{Nil{}, acc(post, Nil{})}) : Maybe<&2, Netip.Addr>}:
  match post:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +w : Netip.Walk = Netip.Gap{Nil{}, Nil{}}
      Equal.cong(Maybe<&2, Netip.Walk>, Maybe<&2, Netip.Addr>, a => Netip.v6.fin(a), scan(F.parts(x <> t), w),
        Some{Netip.Gap{Nil{}, acc(x <> t, Nil{})}}, scan.post(x <> t, Nil{}, r))

def with_gap.after(+g: U32, +t: List<&2, U32>, +post: List<&2, U32>, +r: F.Ready(g <> t), h: F.Ready(post)) ->
  {Netip.v6(F.gap.parts(g <> t, post)) == Netip.v6.fill(Netip.Gap{acc(g <> t, Nil{}), acc(post, Nil{})}) : Maybe<&2, Netip.Addr>}:
  ((rd, dot, slash, colon), tail) = r
  +w : Netip.Walk = Netip.NoGap{Nil{}}
  +s : String = SNil{}
  +p = F.parts(post)
  +fs = F.gap.parts(g <> t, post)
  +after = pushes(g <> t, w)
  +pre = acc(g <> t, Nil{})
  +out : Netip.Walk = Netip.Gap{pre, acc(post, Nil{})}
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.v6(fs), Netip.v6.fin(scan(fs, w)),
    begin(Netip.hex.group(g), app(String, F.fields(t), s <> p), g, rd)) : {_ == Netip.v6.fill(out) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Maybe<&2, Netip.Walk>, scan(fs, w), scan(s <> p, after), scan.before(g <> t, s, p, w, r)) :
    {Netip.v6.fin(_) == Netip.v6.fill(out) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Walk, after, Netip.NoGap{pre}, pushes.pre(g <> t, Nil{})) :
    {Netip.v6.fin(scan(s <> p, _)) == Netip.v6.fill(out) : Maybe<&2, Netip.Addr>}
  Equal.cong(Maybe<&2, Netip.Walk>, Maybe<&2, Netip.Addr>, a => Netip.v6.fin(a), scan(s <> p, Netip.NoGap{pre}), Some{out}, scan.gap(post, pre, h))

def with_gap(+pre: List<&2, U32>, +post: List<&2, U32>, r: F.Ready(pre), h: F.Ready(post)) ->
  {Netip.v6(F.gap.parts(pre, post)) == Netip.v6.fill(Netip.Gap{acc(pre, Nil{}), acc(post, Nil{})}) : Maybe<&2, Netip.Addr>}:
  match pre:
    case Nil{}:
      with_gap.start(post, h)
    case Con{+g, +t}:
      with_gap.after(g, t, post, r, h)
