import Base
import ./regex.bend as R

# An anchored derivation reports exactly the consumed prefix. Assertions see
# the surrounding text, not just that prefix. Fuel bounds the derivation height.
def prior(s: String, prev: Maybe<&2, Char>) -> Maybe<&2, Char>:
  match s:
    case SNil{}:
      prev
    case SCon{c, tail}:
      prior(tail, Some{c})

def Accepts(fuel: Nat, n: R.Node, +text: String, +prev: Maybe<&2, Char>, +tail: String) -> Data:
  match fuel:
    case 0n:
      Empty
    case 1n+f:
      match n:
        case R.NEmpty{}:
          {text == SNil{} : String}
        case R.NSet{neg, items}:
          +Sigma<U32, c => +Sigma<{text == SCon{Chr{c}, SNil{}} : String}, _ =>
            {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>>
        case R.NAssert{k}:
          +Sigma<{text == SNil{} : String}, _ => {R.assert.ok(k, prev, String.get(tail, 0n)) == True{} : Bool}>
        case R.NCat{a, b}:
          +Sigma<String, x => +Sigma<String, y => +Sigma<{text == x ++ y : String}, _ =>
            +Sigma<Accepts(f, a, x, prev, y ++ tail), _ => Accepts(f, b, y, prior(x, prev), tail)>>>>
        case R.NAlt{a, b}:
          +Sigma<Bool, left => Bool.pick(Data, left, Accepts(f, a, text, prev, tail), Accepts(f, b, text, prev, tail))>
        case R.NPlus{g, +a}:
          +Sigma<String, x => +Sigma<String, y => +Sigma<{text == x ++ y : String}, _ =>
            +Sigma<Accepts(f, a, x, prev, y ++ tail), _ => +Sigma<Bool, more =>
              Bool.pick(Data, more, Accepts(f, R.NPlus{g, a}, y, prior(x, prev), tail), {y == SNil{} : String})>>>>>
        case R.NQuest{_, a}:
          +Sigma<Bool, take => Bool.pick(Data, take, Accepts(f, a, text, prev, tail), {text == SNil{} : String})>
        case R.NGroup{_, a}:
          Accepts(f, a, text, prev, tail)
