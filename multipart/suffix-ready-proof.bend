import Base
import bend-kit-bytes@0.4.2.0/bytes.bend as B
import bend-mathlib@0.8.0.0/bool.bend as Q
import ../bytes/append-proof.bend as Word
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ./multipart.bend as Mp
import ./suffix-proof.bend as Suffix
import ./header-text-proof.bend as Text

type Ready<-s: String, -first: Bool> is Type:
  Closing{+tail: String, eq: {s == "--" ++ tail : String}, initial: {first == True{} : Bool}}
  Opening{+pad: String, +tail: String, eq: {s == pad ++ ("\r\n" ++ tail) : String}, no_cr: Text.NoByte(pad, 13), no_dash: Text.NoByte(pad, 45)}

def impossible(-T: Type, +k: U32, ne: {U32.is_eq(k, 0) == False{} : Bool}, h: {k == 0 : U32}) -> T:
  k_zero : {U32.is_eq(k, 0) == True{} : Bool} = (
    %Equal.sym(U32, k, 0, h) : {U32.is_eq(_, 0) == True{} : Bool}
    {==})
  Empty.absurd(T, Q.false_ne_true()(Equal.trans(Bool, False{}, U32.is_eq(k, 0), True{}, Equal.sym(Bool, U32.is_eq(k, 0), False{}, ne), k_zero)))

def second(flag: Bool, +c: U32, +want: U32, e: {U32.is_eq(c, want) == flag : Bool}, h: {Bool.pick(U32, flag, 0, 1) == 0 : U32}) -> {c == want : U32}:
  match flag:
    case True{}: Word.u32_eq_true(c, want, e)
    case False{}: impossible({c == want : U32}, 1, {==}, h)

def opening(s: String, +first: Bool, h: {Mp.suffix.go(s, Mp.SLf{}) == 0 : U32}) -> Ready<SCon{Chr{13}, s}, first>:
  match s:
    case SNil{}: impossible(Ready<"\r", first>, 2, {==}, h)
    case SCon{Chr{+c}, +t}:
      Opening{"", t, Equal.cong(U32, String, j => SCon{Chr{13}, SCon{Chr{j}, t}}, c, 10,
        second(U32.is_eq(c, 10), c, 10, {==}, h)), Unit{}, Unit{}}

def closing(s: String, +first: Bool, yes: {first == True{} : Bool}, h: {Mp.suffix.go(s, Mp.SDash{}) == 0 : U32}) -> Ready<SCon{Chr{45}, s}, first>:
  match s:
    case SNil{}: impossible(Ready<"-", first>, 2, {==}, h)
    case SCon{Chr{+c}, +t}:
      Closing{t, Equal.cong(U32, String, j => SCon{Chr{45}, SCon{Chr{j}, t}}, c, 45,
        second(U32.is_eq(c, 45), c, 45, {==}, h)), yes}

def not_byte(+c: U32, +want: U32, +other: U32, eq: {c == want : U32}, ne: {U32.is_eq(want, other) == False{} : Bool}) ->
    {U32.is_eq(c, other) == False{} : Bool}:
  %Equal.sym(U32, c, want, eq) : {U32.is_eq(_, other) == False{} : Bool}
  ne

def padded(+c: U32, +t: String, +first: Bool, cr: {U32.is_eq(c, 13) == False{} : Bool}, dash: {U32.is_eq(c, 45) == False{} : Bool},
    ready: Ready<t, False{}>) -> Ready<SCon{Chr{c}, t}, first>:
  match ready:
    case Closing{tail, e, no}: Empty.absurd(Ready<SCon{Chr{c}, t}, first>, Q.false_ne_true()(no))
    case Opening{+pad, +rest, e, clear_cr, clear_dash}:
      Opening{SCon{Chr{c}, pad}, rest, Equal.cong(String, String, w => SCon{Chr{c}, w}, t, pad ++ ("\r\n" ++ rest), e),
        (cr, clear_cr), (dash, clear_dash)}

def dash_first(first: Bool, +c: U32, h: {Bool.and(first, U32.is_eq(c, 45)) == True{} : Bool}) -> {first == True{} : Bool}:
  match first:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool}, Q.false_ne_true()(h))

def dash_char(first: Bool, +c: U32, h: {Bool.and(first, U32.is_eq(c, 45)) == True{} : Bool}) -> {c == 45 : U32}:
  match first:
    case True{}: Word.u32_eq_true(c, 45, h)
    case False{}: Empty.absurd({c == 45 : U32}, Q.false_ne_true()(h))

def pad_char(space: Bool, +c: U32, +want: U32, space_test: {U32.is_eq(c, 32) == space : Bool},
    pad_test: {Bool.or(space, U32.is_eq(c, 9)) == True{} : Bool},
    sp: {U32.is_eq(32, want) == False{} : Bool}, tab: {U32.is_eq(9, want) == False{} : Bool}) -> {U32.is_eq(c, want) == False{} : Bool}:
  match space:
    case True{}: not_byte(c, 32, want, Word.u32_eq_true(c, 32, space_test), sp)
    case False{}: not_byte(c, 9, want, Word.u32_eq_true(c, 9, pad_test), tab)

def choose(dash: Bool, pad: Bool, cr: Bool, +c: U32, +t: String, +first: Bool,
    +d: {Bool.and(first, U32.is_eq(c, 45)) == dash : Bool},
    +w: {Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)) == pad : Bool}, r: {U32.is_eq(c, 13) == cr : Bool},
    h: {Mp.suffix.go(t, Suffix.stage(dash, pad, cr)) == 0 : U32},
    rec: {Mp.suffix(t, False{}) == 0 : U32} -> Ready<t, False{}>) -> Ready<SCon{Chr{c}, t}, first>:
  match dash pad cr:
    case True{} _ _:
      %Equal.sym(U32, c, 45, dash_char(first, c, d)) : Ready<SCon{Chr{_}, t}, first>
      closing(t, first, dash_first(first, c, d), h)
    case False{} True{} _:
      padded(c, t, first, pad_char(U32.is_eq(c, 32), c, 13, {==}, w, {==}, {==}),
        pad_char(U32.is_eq(c, 32), c, 45, {==}, w, {==}, {==}), rec(h))
    case False{} False{} True{}:
      %Equal.sym(U32, c, 13, Word.u32_eq_true(c, 13, r)) : Ready<SCon{Chr{_}, t}, first>
      opening(t, first, h)
    case False{} False{} False{}: impossible(Ready<SCon{Chr{c}, t}, first>, 1, {==}, Equal.trans(U32, 1, Mp.suffix.go(t, Mp.SData{}), 0, Equal.sym(U32, Mp.suffix.go(t, Mp.SData{}), 1, Suffix.at_data(t)), h))

def raw(s: String, +first: Bool, h: {Mp.suffix(s, first) == 0 : U32}) -> Ready<s, first>:
  match s first:
    case SNil{} True{}: impossible(Ready<"", True{}>, 2, {==}, h)
    case SNil{} False{}: impossible(Ready<"", False{}>, 2, {==}, h)
    case SCon{Chr{+c}, +t} True{}:
      choose(U32.is_eq(c, 45), Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), U32.is_eq(c, 13), c, t, True{},
        {==}, {==}, {==}, h, e => raw(t, False{}, e))
    case SCon{Chr{+c}, +t} False{}:
      choose(False{}, Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), U32.is_eq(c, 13), c, t, False{},
        {==}, {==}, {==}, h, e => raw(t, False{}, e))

def window_flag(clipped: Bool, +s: String, h: {Bool.pick(U32, clipped, 1, Mp.suffix(s, True{})) == 0 : U32}) -> Ready<s, True{}>:
  match clipped:
    case True{}: impossible(Ready<s, True{}>, 1, {==}, h)
    case False{}: raw(s, True{}, h)

def window_full(short: Bool, +s: String, h: {Mp.suffix.full(short, Mp.suffix(s, True{}), s) == 0 : U32}) -> Ready<s, True{}>:
  match short:
    case False{}: raw(s, True{}, h)
    case True{}: window_flag(U32.is_eq(B.count(s, 0), 64), s, h)

def window(+s: String, h: {Mp.suffix.win(s) == 0 : U32}) -> Ready<s, True{}>:
  window_full(U32.is_eq(Mp.suffix(s, True{}), 2), s, h)

def append(+s: String, +first: Bool, +more: String, h: Ready<s, first>) -> Ready<s ++ more, first>:
  match h:
    case Closing{+tail, eq, yes}:
      Closing{tail ++ more, Equal.cong(String, String, w => w ++ more, s, "--" ++ tail, eq), yes}
    case Opening{+pad, +tail, eq, cr, dash}:
      Opening{pad, tail ++ more,
        (%Equal.sym(String, s, pad ++ ("\r\n" ++ tail), eq) : {_ ++ more == pad ++ ("\r\n" ++ (tail ++ more)) : String}
        Word.append_assoc(pad, "\r\n" ++ tail, more)), cr, dash}

def take_drop(+s: String, +k: Nat) -> {String.take(s, k) ++ String.drop(s, k) == s : String}:
  %Equal.sym(String, String.take(s, k), Model.take_s(k, s), Slice.take_bridge(s, k)) : {_ ++ String.drop(s, k) == s : String}
  %Equal.sym(String, String.drop(s, k), Lane.drop_s(k, s), Slice.drop_bridge(s, k)) : {Model.take_s(k, s) ++ _ == s : String}
  Model.take_drop(k, s)

def whole(+s: String, h: {Mp.suffix.win(String.take(s, 64n)) == 0 : U32}) -> Ready<s, True{}>:
  %take_drop(s, 64n) : Ready<_, True{}>
  append(String.take(s, 64n), True{}, String.drop(s, 64n), window(String.take(s, 64n), h))

type SuffixKind<-k: U32> is Type:
  DelimiterKind{eq: {k == 0 : U32}}
  DataKind{eq: {k == 1 : U32}}
  PendingKind{eq: {k == 2 : U32}}

def pair_kind(yes: Bool) -> SuffixKind<Bool.pick(U32, yes, 0, 1)>:
  match yes:
    case True{}: DelimiterKind{{==}}
    case False{}: DataKind{{==}}

def dash_kind(s: String) -> SuffixKind<Mp.suffix.go(s, Mp.SDash{})>:
  match s:
    case SNil{}: PendingKind{{==}}
    case SCon{Chr{+c}, t}: pair_kind(U32.is_eq(c, 45))

def lf_kind(s: String) -> SuffixKind<Mp.suffix.go(s, Mp.SLf{})>:
  match s:
    case SNil{}: PendingKind{{==}}
    case SCon{Chr{+c}, t}: pair_kind(U32.is_eq(c, 10))

def choose_kind(dash: Bool, pad: Bool, cr: Bool, +s: String, tail: Unit -> SuffixKind<Mp.suffix(s, False{})>) ->
    SuffixKind<Mp.suffix.go(s, Suffix.stage(dash, pad, cr))>:
  match dash pad cr:
    case True{} _ _: dash_kind(s)
    case False{} True{} _: tail(Unit{})
    case False{} False{} True{}: lf_kind(s)
    case False{} False{} False{}: DataKind{Suffix.at_data(s)}

def kind(s: String, +first: Bool) -> SuffixKind<Mp.suffix(s, first)>:
  match s first:
    case SNil{} True{}: PendingKind{{==}}
    case SNil{} False{}: PendingKind{{==}}
    case SCon{Chr{+c}, +t} True{}:
      choose_kind(U32.is_eq(c, 45), Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), U32.is_eq(c, 13), t,
        u => kind(t, False{}))
    case SCon{Chr{+c}, +t} False{}:
      choose_kind(False{}, Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9)), U32.is_eq(c, 13), t,
        u => kind(t, False{}))

def clipped_kind(clipped: Bool, +k: U32, h: SuffixKind<k>) -> SuffixKind<Bool.pick(U32, clipped, 1, k)>:
  match clipped:
    case True{}: DataKind{{==}}
    case False{}: h

def full_kind(short: Bool, +k: U32, +s: String, h: SuffixKind<k>) -> SuffixKind<Mp.suffix.full(short, k, s)>:
  match short:
    case False{}: h
    case True{}: clipped_kind(U32.is_eq(B.count(s, 0), 64), k, h)

def window_kind(+s: String) -> SuffixKind<Mp.suffix.win(s)>:
  +k = Mp.suffix(s, True{})
  full_kind(U32.is_eq(k, 2), k, s, kind(s, True{}))
