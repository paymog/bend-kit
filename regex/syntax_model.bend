import Base
import ./regex.bend as R

# The token grammar has no AST or captures. A sequence may be empty;
# a quantifier needs an atom or closed group immediately before it.
type Prev is Data:
  Start{}
  Atom{}
  Quantified{}

type State is Data:
  Dead{}
  Live{depth: Nat, prev: Prev}

def close(depth: Nat) -> State:
  match depth:
    case 0n:
      Dead{}
    case 1n+d:
      Live{d, Atom{}}

def counts(+min: U32, max: Maybe<&2, U32>) -> Bool:
  match max:
    case None{}:
      U32.is_le(min, 1000)
    case Some{+m}:
      U32.is_le(m, 1000) && U32.is_le(min, m)

def quant(ok: Bool, prev: Prev, depth: Nat) -> State:
  match ok prev:
    case True{} Atom{}:
      Live{depth, Quantified{}}
    case _ _:
      Dead{}

def token(tok: R.Tok, +depth: Nat, prev: Prev) -> State:
  match tok:
    case R.TAtom{_}:
      Live{depth, Atom{}}
    case R.TOpen{_}:
      Live{1n+depth, Start{}}
    case R.TClose{}:
      close(depth)
    case R.TBar{}:
      Live{depth, Start{}}
    case R.TRep{min, max, _}:
      quant(counts(min, max), prev, depth)

def step(st: State, tok: R.Tok) -> State:
  match st:
    case Dead{}:
      Dead{}
    case Live{depth, prev}:
      token(tok, depth, prev)

def scan(toks: List<&2, R.Tok>, st: State) -> State:
  match toks:
    case Nil{}:
      st
    case Con{h, t}:
      scan(t, step(st, h))

def balanced(st: State) -> Bool:
  match st:
    case Live{0n, _}:
      True{}
    case _:
      False{}

def accepts(ts: Maybe<&2, List<&2, R.Tok>>) -> Bool:
  match ts:
    case None{}:
      False{}
    case Some{toks}:
      balanced(scan(toks, Live{0n, Start{}}))

# Tokenization determines escapes, classes, and the leading fold flag.
# Starting at its output, syntax is just balanced groups and legal quantifiers.
def well_formed(pat: String) -> Bool:
  accepts(R.lex.tokens(pat))
