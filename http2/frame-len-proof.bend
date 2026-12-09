# A length the encoder accepts is below 2^24, so its top byte is zero.
# The power stays folded: the bound is the literal 16777215, not Lemmas.pow2(24n).
import Base
import ../bits/field-proof.bend as Field

def High(k: Nat, n: Nat, w: Word(n)) -> Type:
  match k n w:
    case 0n 0n WNil{}:
      Unit
    case 1n+q 0n WNil{}:
      Unit
    case 0n 1n+p WCon{b, t}:
      {b == False{} : Bool} & High(0n, p, t)
    case 1n+q 1n+p WCon{b, t}:
      High(q, p, t)

def bool_disc(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def false_ne_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : bool_disc(_)
  Unit{}

def cmp_disc(c: Cmp) -> Type:
  match c:
    case GT{}:
      Empty
    case LT{}:
      Unit
    case EQ{}:
      Unit

def lt_ne_gt(e: {LT{} == GT{} : Cmp}) -> Empty:
  %e : cmp_disc(_)
  Unit{}

def eq_ne_gt(e: {EQ{} == GT{} : Cmp}) -> Empty:
  %e : cmp_disc(_)
  Unit{}

def cmp_false(c: Cmp, h: {Cmp.is_gt(c) == False{} : Bool}) -> {c != GT{} : Cmp}:
  match c:
    case GT{}:
      e => false_ne_true(Equal.sym(Bool, True{}, False{}, h))
    case LT{}:
      lt_ne_gt
    case EQ{}:
      eq_ne_gt

def not_gt_word(+a: U32, +b: U32, h: {U32.is_gt(a, b) == False{} : Bool}) ->
    {Word.cmp(32n, Field.word(a), Field.word(b)) != GT{} : Cmp}:
  match a b:
    case U32{wa} U32{wb}:
      cmp_false(Word.cmp(32n, wa, wb), h)

def open_cmp(p: Nat, +ab: Bool, at: Word(p), +bb: Bool, bt: Word(p)) ->
    {Word.cmp(1n+p, WCon{ab, at}, WCon{bb, bt}) == Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)) : Cmp}:
  {==}

def ng_open(p: Nat, +ab: Bool, at: Word(p), +bb: Bool, bt: Word(p),
    ng: {Word.cmp(1n+p, WCon{ab, at}, WCon{bb, bt}) != GT{} : Cmp}) ->
    {Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)) != GT{} : Cmp}:
  %open_cmp(p, ab, at, bb, bt) : {_ != GT{} : Cmp}
  ng

def fin_tail(+ab: Bool, +bb: Bool, t: Cmp, e: {t == GT{} : Cmp}) -> {Word.cmp.fin(ab, bb, t) == GT{} : Cmp}:
  %Equal.sym(Cmp, t, GT{}, e) : {Word.cmp.fin(ab, bb, _) == GT{} : Cmp}
  {==}

def tail_ng(+ab: Bool, +bb: Bool, t: Cmp, ng: {Word.cmp.fin(ab, bb, t) != GT{} : Cmp}) -> {t != GT{} : Cmp}:
  e => ng(fin_tail(ab, bb, t, e))

def zero_word(n: Nat, w: Word(n), h: High(0n, n, w)) -> {w == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      (hb, ht) = h
      %Equal.sym(Bool, b, False{}, hb) : {WCon{_, t} == Word.zero(1n+p) : Word(1n+p)}
      %Equal.sym(Word(p), t, Word.zero(p), zero_word(p, t, ht)) : {WCon{False{}, _} == Word.zero(1n+p) : Word(1n+p)}
      {==}

def high_zero_word(n: Nat) -> High(0n, n, Word.zero(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, high_zero_word(p))

def high_of_eq(n: Nat, a: Word(n), e: {a == Word.zero(n) : Word(n)}) -> High(0n, n, a):
  %Equal.sym(Word(n), a, Word.zero(n), e) : High(0n, n, _)
  high_zero_word(n)

def fin_eq(+ab: Bool, +bb: Bool) -> {Word.cmp.fin(ab, bb, EQ{}) == Bool.cmp(ab, bb) : Cmp}:
  {==}

def fin_same(+b: Bool) -> {Word.cmp.fin(b, b, EQ{}) == EQ{} : Cmp}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, cmp_refl(p, t)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
          fin_same(b)

def eq_cmp(+p: Nat, at: Word(p), e: {at == Word.zero(p) : Word(p)}) -> {Word.cmp(p, at, Word.zero(p)) == EQ{} : Cmp}:
  %Equal.sym(Word(p), at, Word.zero(p), e) : {Word.cmp(p, _, Word.zero(p)) == EQ{} : Cmp}
  cmp_refl(p, Word.zero(p))

def to_bool_cmp(+ab: Bool, +p: Nat, +at: Word(p), e: {at == Word.zero(p) : Word(p)},
    ng: {Word.cmp(1n+p, WCon{ab, at}, Word.zero(1n+p)) != GT{} : Cmp}) ->
    {Bool.cmp(ab, False{}) != GT{} : Cmp}:
  %fin_eq(ab, False{}) : {_ != GT{} : Cmp}
  %eq_cmp(p, at, e) : {Word.cmp.fin(ab, False{}, _) != GT{} : Cmp}
  %open_cmp(p, ab, at, False{}, Word.zero(p)) : {_ != GT{} : Cmp}
  ng

def head_false(+ab: Bool, ng: {Bool.cmp(ab, False{}) != GT{} : Cmp}) -> {ab == False{} : Bool}:
  match ab:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, ng({==}))

def cmp_disc_lt(c: Cmp) -> Type:
  match c:
    case LT{}:
      Empty
    case EQ{}:
      Unit
    case GT{}:
      Unit

def eq_ne_lt(e: {EQ{} == LT{} : Cmp}) -> Empty:
  %e : cmp_disc_lt(_)
  Unit{}

def gt_ne_lt(e: {GT{} == LT{} : Cmp}) -> Empty:
  %e : cmp_disc_lt(_)
  Unit{}

def bool_not_lt(+b: Bool) -> {Bool.cmp(b, False{}) != LT{} : Cmp}:
  match b:
    case False{}:
      eq_ne_lt
    case True{}:
      gt_ne_lt

def fin_eq_lt(+b: Bool, e: {Word.cmp.fin(b, False{}, EQ{}) == LT{} : Cmp}) -> {Bool.cmp(b, False{}) == LT{} : Cmp}:
  %fin_eq(b, False{}) : {_ == LT{} : Cmp}
  e

def fin_not_lt(+b: Bool, t: Cmp, e: {Word.cmp.fin(b, False{}, t) == LT{} : Cmp}) -> {t == LT{} : Cmp}:
  match t:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({EQ{} == LT{} : Cmp}, bool_not_lt(b)(fin_eq_lt(b, e)))
    case GT{}:
      Empty.absurd({GT{} == LT{} : Cmp}, gt_ne_lt(e))

def open_to_fin(+p: Nat, +b: Bool, t: Word(p), e: {Word.cmp(1n+p, WCon{b, t}, Word.zero(1n+p)) == LT{} : Cmp}) ->
    {Word.cmp.fin(b, False{}, Word.cmp(p, t, Word.zero(p))) == LT{} : Cmp}:
  %open_cmp(p, b, t, False{}, Word.zero(p)) : {_ == LT{} : Cmp}
  e

def not_lt_zero(n: Nat, w: Word(n)) -> {Word.cmp(n, w, Word.zero(n)) != LT{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          eq_ne_lt
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          e => not_lt_zero(p, t)(fin_not_lt(b, Word.cmp(p, t, Word.zero(p)), open_to_fin(p, b, t, e)))

def lt_same(+p: Nat, +at: Word(p), same: {LT{} == Word.cmp(p, at, Word.zero(p)) : Cmp}) -> {Word.cmp(p, at, Word.zero(p)) == LT{} : Cmp}:
  Equal.sym(Cmp, LT{}, Word.cmp(p, at, Word.zero(p)), same)

def eq_tail(+p: Nat, +at: Word(p), same: {EQ{} == Word.cmp(p, at, Word.zero(p)) : Cmp}) -> {Word.cmp(p, at, Word.zero(p)) != GT{} : Cmp}:
  e => eq_ne_gt(Equal.trans(Cmp, EQ{}, Word.cmp(p, at, Word.zero(p)), GT{}, same, e))

def eq_head(+ab: Bool, ng: {Word.cmp.fin(ab, False{}, EQ{}) != GT{} : Cmp}) -> {Bool.cmp(ab, False{}) != GT{} : Cmp}:
  e => ng(Equal.trans(Cmp, Word.cmp.fin(ab, False{}, EQ{}), Bool.cmp(ab, False{}), GT{}, fin_eq(ab, False{}), e))

def cmp_disc_eq(c: Cmp) -> Type:
  match c:
    case EQ{}:
      Empty
    case LT{}:
      Unit
    case GT{}:
      Unit

def lt_ne_eq(e: {LT{} == EQ{} : Cmp}) -> Empty:
  %e : cmp_disc_eq(_)
  Unit{}

def gt_ne_eq(e: {GT{} == EQ{} : Cmp}) -> Empty:
  %e : cmp_disc_eq(_)
  Unit{}

def bits_of(+ab: Bool, +bb: Bool, e: {Bool.cmp(ab, bb) == EQ{} : Cmp}) -> {ab == bb : Bool}:
  match ab bb:
    case False{} False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, lt_ne_eq(e))
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, gt_ne_eq(e))

def split_eq(tc: Cmp, +ab: Bool, +bb: Bool, e: {Word.cmp.fin(ab, bb, tc) == EQ{} : Cmp}) -> {ab == bb : Bool} & {tc == EQ{} : Cmp}:
  match tc:
    case EQ{}:
      (bits_of(ab, bb, e), {==})
    case LT{}:
      Empty.absurd({ab == bb : Bool} & {LT{} == EQ{} : Cmp}, lt_ne_eq(e))
    case GT{}:
      Empty.absurd({ab == bb : Bool} & {GT{} == EQ{} : Cmp}, gt_ne_eq(e))

def opened_eq(+p: Nat, +ab: Bool, at: Word(p), +bb: Bool, bt: Word(p), e: {Word.cmp(1n+p, WCon{ab, at}, WCon{bb, bt}) == EQ{} : Cmp}) ->
    {Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)) == EQ{} : Cmp}:
  %open_cmp(p, ab, at, bb, bt) : {_ == EQ{} : Cmp}
  e

def split_bits(tc: Cmp, +ab: Bool, +bb: Bool, e: {Word.cmp.fin(ab, bb, tc) == EQ{} : Cmp}) -> {ab == bb : Bool}:
  match tc:
    case EQ{}:
      bits_of(ab, bb, e)
    case LT{}:
      Empty.absurd({ab == bb : Bool}, lt_ne_eq(e))
    case GT{}:
      Empty.absurd({ab == bb : Bool}, gt_ne_eq(e))

def split_tail(tc: Cmp, +ab: Bool, +bb: Bool, e: {Word.cmp.fin(ab, bb, tc) == EQ{} : Cmp}) -> {tc == EQ{} : Cmp}:
  match tc:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, lt_ne_eq(e))
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, gt_ne_eq(e))

def cmp_eq(n: Nat, a: Word(n), b: Word(n), e: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +oe = opened_eq(p, ab, at, bb, bt, e)
          %Equal.sym(Bool, ab, bb, split_bits(Word.cmp(p, at, bt), ab, bb, oe)) : {WCon{_, at} == WCon{bb, bt} : Word(1n+p)}
          %Equal.sym(Word(p), at, bt, cmp_eq(p, at, bt, split_tail(Word.cmp(p, at, bt), ab, bb, oe))) : {WCon{bb, _} == WCon{bb, bt} : Word(1n+p)}
          {==}

def from_tail(tc: Cmp, +p: Nat, +ab: Bool, +at: Word(p), ng: {Word.cmp.fin(ab, False{}, tc) != GT{} : Cmp},
    same: {tc == Word.cmp(p, at, Word.zero(p)) : Cmp}) -> {WCon{ab, at} == Word.zero(1n+p) : Word(1n+p)}:
  match tc:
    case GT{}:
      Empty.absurd({WCon{ab, at} == Word.zero(1n+p) : Word(1n+p)}, ng({==}))
    case LT{}:
      Empty.absurd({WCon{ab, at} == Word.zero(1n+p) : Word(1n+p)}, not_lt_zero(p, at)(lt_same(p, at, same)))
    case EQ{}:
      +ez = cmp_eq(p, at, Word.zero(p), Equal.sym(Cmp, EQ{}, Word.cmp(p, at, Word.zero(p)), same))
      %Equal.sym(Word(p), at, Word.zero(p), ez) : {WCon{ab, _} == Word.zero(1n+p) : Word(1n+p)}
      %Equal.sym(Bool, ab, False{}, head_false(ab, eq_head(ab, ng))) : {WCon{_, Word.zero(p)} == Word.zero(1n+p) : Word(1n+p)}
      {==}

def not_gt_zero(n: Nat, a: Word(n), ng: {Word.cmp(n, a, Word.zero(n)) != GT{} : Cmp}) -> {a == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n++p:
      match a:
        case WCon{+ab, +at}:
          from_tail(Word.cmp(p, at, Word.zero(p)), p, ab, at, ng_open(p, ab, at, False{}, Word.zero(p), ng), {==})

def ng_zero(+p: Nat, +ab: Bool, +at: Word(p), +bb: Bool, +bt: Word(p),
    bz: {WCon{bb, bt} == Word.zero(1n+p) : Word(1n+p)},
    ng: {Word.cmp(1n+p, WCon{ab, at}, WCon{bb, bt}) != GT{} : Cmp}) ->
    {Word.cmp(1n+p, WCon{ab, at}, Word.zero(1n+p)) != GT{} : Cmp}:
  %bz : {Word.cmp(1n+p, WCon{ab, at}, _) != GT{} : Cmp}
  ng

def high_nil(k: Nat, a: Word(0n)) -> High(k, 0n, a):
  match k a:
    case 0n WNil{}:
      Unit{}
    case 1n+q WNil{}:
      Unit{}

def keep(k: Nat, n: Nat, a: Word(n), b: Word(n), hb: High(k, n, b), ng: {Word.cmp(n, a, b) != GT{} : Cmp}) -> High(k, n, a):
  match k n:
    case 0n 0n:
      high_nil(0n, a)
    case 1n+q 0n:
      high_nil(1n+q, a)
    case 0n 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          high_of_eq(1n+p, WCon{ab, at}, not_gt_zero(1n+p, WCon{ab, at}, ng_zero(p, ab, at, bb, bt, zero_word(1n+p, WCon{bb, bt}, hb), ng)))
    case 1n+q 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          keep(q, p, at, bt, hb, tail_ng(ab, bb, Word.cmp(p, at, bt), ng_open(p, ab, at, bb, bt, ng)))

def wshr_high(k: Nat, n: Nat, w: Word(n), h: High(k, n, w)) -> {Field.wshr(k, n, w) == Word.zero(n) : Word(n)}:
  match k:
    case 0n:
      %Equal.sym(Word(n), w, Word.zero(n), zero_word(n, w, h)) : {_ == Word.zero(n) : Word(n)}
      {==}
    case 1n++q:
      match n:
        case 0n:
          match w:
            case WNil{}:
              Field.wshr_zero(1n+q, 0n)
        case 1n++p:
          match w:
            case WCon{+b, +t}:
              %Equal.sym(Word(1n+p), Field.wshr(1n+q, 1n+p, WCon{b, t}), Word.shr.pad(p, Field.wshr(q, p, t)), Field.wshr_con(q, p, b, t)) :
                {_ == Word.zero(1n+p) : Word(1n+p)}
              %Equal.sym(Word(p), Field.wshr(q, p, t), Word.zero(p), wshr_high(q, p, t, h)) :
                {Word.shr.pad(p, _) == Word.zero(1n+p) : Word(1n+p)}
              Field.pad_zero(p)

def high_at(k: Nat, n: Nat, w: Word(n)) -> Bool:
  match k n w:
    case 0n 0n WNil{}:
      True{}
    case 1n+q 0n WNil{}:
      True{}
    case 0n 1n+p WCon{b, t}:
      Bool.and(Bool.not(b), high_at(0n, p, t))
    case 1n+q 1n+p WCon{b, t}:
      high_at(q, p, t)

def bound_clear() -> {high_at(24n, 32n, Field.word(16777215)) == True{} : Bool}:
  {==}

def bound_high() -> High(24n, 32n, Field.word(16777215)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))


def zero_u32() -> {U32{Word.zero(32n)} == 0 : U32}:
  {==}

def top_zero(+v: U32, h: {U32.is_gt(v, 16777215) == False{} : Bool}, bh: High(24n, 32n, Field.word(16777215))) ->
    {U32.shrn(v, 24n) == 0 : U32}:
  match v:
    case U32{+w}:
      %Equal.sym(U32, U32.shrn(U32{w}, 24n), U32{Field.wshr(24n, 32n, w)}, Field.shrn_word(24n, U32{w})) :
        {_ == 0 : U32}
      %Equal.sym(Word(32n), Field.wshr(24n, 32n, w), Word.zero(32n),
        wshr_high(24n, 32n, w, keep(24n, 32n, w, Field.word(16777215), bh, not_gt_word(U32{w}, 16777215, h)))) :
        {U32{_} == 0 : U32}
      zero_u32()

def shr24_zero(+v: U32, h: {U32.is_gt(v, 16777215) == False{} : Bool}) -> {U32.shrn(v, 24n) == 0 : U32}:
  top_zero(v, h, bound_high())