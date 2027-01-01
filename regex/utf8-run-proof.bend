import Base
import ./regex.bend as R
import ./capture-proof.bend as Capture
import ../encoding/utf8-arithmetic-proof.bend as Arith
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Cursor evidence contains only decoded characters, the preserved input, and
# offset arithmetic. It says nothing about the matcher or its result.
def Cursor(+whole: String, s: String, -a: Array<U32>, +len: U32, +p: U32, +i: U32, +d: R.Dc) -> Type:
  match s:
    case SNil{}:
      {d == R.DEnd{} : R.Dc}
    case SCon{Chr{+c}, +t}:
      &w: U32 -> {d == R.Dc{c, w} : R.Dc} &
        {(i + w : U32) == Capture.offset(whole, (p + 1 : U32)) : U32} &
        &next: R.Dc -> {R.dec(a, len, (i + w : U32)) == (a, next) : Array<U32> & R.Dc} &
          {R.Dc.char(next) == String.get(t, 0n) : Maybe<&2, Char>} &
          Cursor(whole, t, a, len, (p + 1 : U32), (i + w : U32), next)

def end(+m: Capture.Projection, +sc: R.Sc) ->
    {Capture.best(m, R.run.end(sc)) == R.run.end(Capture.scan.state(m, sc)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Sc{_, _, _} = sc
  {==}

def run.empty(+f: Nat, +whole: String, -a: Array<U32>, +len: U32, +p: U32, +i: U32, +prog: R.Trie<R.Inst>,
    +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +st: R.Vm) ->
    {R.runb(1n+f, R.Rb{a, i, R.DEnd{}, Capture.vm.state(Capture.Utf8Offsets{whole}, st)}, len, prog, cfuel,
        Capture.caps(Capture.Utf8Offsets{whole}, init), start, None{}, any) ==
      (a, Capture.best(Capture.Utf8Offsets{whole}, R.run(1n+f, SNil{}, prog, cfuel, init, start, None{}, None{}, any, p, st))) :
      Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Vm{+xs, +m} = st
  +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
  +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
  +raw = R.scan(xs, prog, None{}, any, sc)
  %Capture.scan(xs, pr, prog, None{}, any, sc) :
    {(a, R.run.end(_)) == (a, Capture.best(pr, R.run.end(raw))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  Equal.cong(Maybe<&2, List<&2, Maybe<&2, U32>>>, Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>,
    x => (a, x), R.run.end(Capture.scan.state(pr, raw)), Capture.best(pr, R.run.end(raw)),
    Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, Capture.best(pr, R.run.end(raw)), R.run.end(Capture.scan.state(pr, raw)), end(pr, raw)))

def add.zero.bound(+p: U32, +cap: Nat, eqcap: {cap == L.pow2(32n) : Nat}, fit: N.lt(U32.to_nat(p), cap)) ->
    {U32.add(p, 0) == p : U32}:
  +k = U32.to_nat(p)
  +eq = N.add_zero(k)
  +bound : N.lt(Nat.add(k, 0n), cap) = (%Equal.sym(Nat, Nat.add(k, 0n), k, eq) : N.lt(_, cap); fit)
  +proof : {U32.to_nat(U32.add(p, 0)) == Nat.add(k, 0n) : Nat} = Arith.add.bounded(p, 0, cap, eqcap, bound)
  L.u32_to_nat_inj(U32.add(p, 0), p, Equal.trans(Nat, U32.to_nat(U32.add(p, 0)), Nat.add(k, 0n), k, proof, eq))

def add.zero(+p: U32) -> {U32.add(p, 0) == p : U32}:
  add.zero.bound(p, L.pow2(32n), {==}, L.u32_to_nat_lt(p))

def rb.step(+whole: String, +t: String, -a: Array<U32>, +i: U32, +p: U32, +d: R.Dc, +c: U32, +st: R.Vm,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool,
    off: {i == Capture.offset(whole, p) : U32}, head: {R.Dc.char(d) == String.get(t, 0n) : Maybe<&2, Char>}) ->
    {R.rb.step((a, d), i, Capture.vm.state(Capture.Utf8Offsets{whole}, st), c, prog, cfuel, Capture.offsets(whole, init), start, any) ==
      R.Rb{a, i, d, Capture.vm.state(Capture.Utf8Offsets{whole}, R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n)))} : R.Rb}:
  +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
  %head :
    {R.rb.step((a, d), i, Capture.vm.state(pr, st), c, prog, cfuel, Capture.offsets(whole, init), start, any) ==
      R.Rb{a, i, d, Capture.vm.state(pr, R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, _))} : R.Rb}
  %Equal.sym(U32, i, Capture.offset(whole, p), off) :
    {R.Rb{a, i, d, R.run.step(Capture.vm.state(pr, st), prog, cfuel, Capture.offsets(whole, init), start, any, _, Chr{c}, R.Dc.char(d))} ==
      R.Rb{a, i, d, Capture.vm.state(pr, R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, R.Dc.char(d)))} : R.Rb}
  +lhs = Capture.vm.state(pr, R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, R.Dc.char(d)))
  +rhs = R.run.step(Capture.vm.state(pr, st), prog, cfuel, Capture.offsets(whole, init), start, any, Capture.offset(whole, p), Chr{c}, R.Dc.char(d))
  Equal.cong(R.Vm, R.Rb, x => R.Rb{a, i, d, x}, rhs, lhs,
    Equal.sym(R.Vm, lhs, rhs, Capture.run.step(pr, st, prog, cfuel, init, start, any, p, 0, Chr{c}, R.Dc.char(d))))

def run.next(+f: Nat, +whole: String, +t: String, -a: Array<U32>, +len: U32, +i: U32, +p: U32, +d: R.Dc, +c: U32, +st: R.Vm,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool,
    off: {i == Capture.offset(whole, p) : U32}, decoded: {R.dec(a, len, i) == (a, d) : Array<U32> & R.Dc},
    head: {R.Dc.char(d) == String.get(t, 0n) : Maybe<&2, Char>},
    tail: {R.runb(f, R.Rb{a, i, d, Capture.vm.state(Capture.Utf8Offsets{whole}, R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n)))},
        len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
      (a, Capture.best(Capture.Utf8Offsets{whole}, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, p,
        R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n))))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}) ->
    {R.runb(f, R.rb.step(R.dec(a, len, i), i, Capture.vm.state(Capture.Utf8Offsets{whole}, st), c, prog, cfuel, Capture.offsets(whole, init), start, any),
        len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
      (a, Capture.best(Capture.Utf8Offsets{whole}, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, p,
        R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n))))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
  +st2 = R.run.step(st, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n))
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, i), (a, d), decoded) :
    {R.runb(f, R.rb.step(_, i, Capture.vm.state(pr, st), c, prog, cfuel, Capture.offsets(whole, init), start, any), len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
      (a, Capture.best(pr, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, p, st2))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(R.Rb, R.rb.step((a, d), i, Capture.vm.state(pr, st), c, prog, cfuel, Capture.offsets(whole, init), start, any),
      R.Rb{a, i, d, Capture.vm.state(pr, st2)}, rb.step(whole, t, a, i, p, d, c, st, prog, cfuel, init, start, any, off, head)) :
    {R.runb(f, _, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
      (a, Capture.best(pr, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, p, st2))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  tail

# The actual Pike loops agree in the absence of idle skipping.
def run(fuel: Nat, +whole: String, +s: String, -a: Array<U32>, +len: U32, +p: U32, +i: U32, +d: R.Dc,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +st: R.Vm,
    cursor: Cursor(whole, s, a, len, p, i, d)) ->
    {R.runb(fuel, R.Rb{a, i, d, Capture.vm.state(Capture.Utf8Offsets{whole}, st)}, len, prog, cfuel,
        Capture.offsets(whole, init), start, None{}, any) ==
      (a, Capture.best(Capture.Utf8Offsets{whole}, R.run(fuel, s, prog, cfuel, init, start, None{}, None{}, any, p, st))) :
      Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match fuel:
    case 0n:
      {==}
    case 1n+ +f:
      match s:
        case SNil{}:
          +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
          %Equal.sym(R.Dc, d, R.DEnd{}, cursor) :
            {R.runb(1n+f, R.Rb{a, i, _, Capture.vm.state(pr, st)}, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
              (a, Capture.best(pr, R.run(1n+f, SNil{}, prog, cfuel, init, start, None{}, None{}, any, p, st))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
          run.empty(f, whole, a, len, p, i, prog, cfuel, init, start, any, st)
        case SCon{Chr{+c}, +t}:
          match st:
            case R.Vm{Nil{}, Some{+b}}:
              (+w, (here, _)) = cursor
              +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
              %Equal.sym(R.Dc, d, R.Dc{c, w}, here) :
                {R.runb(1n+f, R.Rb{a, i, _, Capture.vm.state(pr, R.Vm{Nil{}, Some{b}})}, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
                  (a, Capture.best(pr, Some{b})) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
              {==}
            case R.Vm{Nil{}, None{}}:
              (+w, (here, (off, (+d2, (read, (head, tail)))))) = cursor
              +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
              +p2 = (p + 1 : U32)
              +i2 = (i + w : U32)
              +empty = {R.Vm{Nil{}, None{}} : R.Vm}
              %Equal.sym(R.Dc, d, R.Dc{c, w}, here) :
                {R.runb(1n+f, R.Rb{a, i, _, empty}, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
                  (a, Capture.best(pr, R.run(1n+f, SCon{Chr{c}, t}, prog, cfuel, init, start, None{}, None{}, any, p, empty))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
              %Equal.sym(U32, U32.add(p2, 0), p2, add.zero(p2)) :
                {R.runb(1n+f, R.Rb{a, i, R.Dc{c, w}, empty}, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
                  (a, Capture.best(pr, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, _,
                    R.run.step(empty, prog, cfuel, init, start, any, _, Chr{c}, String.get(t, 0n))))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
              +st2 = R.run.step(empty, prog, cfuel, init, start, any, p2, Chr{c}, String.get(t, 0n))
              run.next(f, whole, t, a, len, i2, p2, d2, c, empty, prog, cfuel, init, start, any, off, read, head,
                run(f, whole, t, a, len, p2, i2, d2, prog, cfuel, init, start, any, st2, tail))
            case R.Vm{Con{+h, +xs}, +m}:
              (+w, (here, (off, (+d2, (read, (head, tail)))))) = cursor
              +pr = {Capture.Utf8Offsets{whole} : Capture.Projection}
              +p2 = (p + 1 : U32)
              +i2 = (i + w : U32)
              +st0 = {R.Vm{Con{h, xs}, m} : R.Vm}
              +st2 = R.run.step(st0, prog, cfuel, init, start, any, p2, Chr{c}, String.get(t, 0n))
              %Equal.sym(R.Dc, d, R.Dc{c, w}, here) :
                {R.runb(1n+f, R.Rb{a, i, _, Capture.vm.state(pr, st0)}, len, prog, cfuel, Capture.offsets(whole, init), start, None{}, any) ==
                  (a, Capture.best(pr, R.run(f, t, prog, cfuel, init, start, None{}, None{}, any, p2, st2))) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
              run.next(f, whole, t, a, len, i2, p2, d2, c, st0, prog, cfuel, init, start, any, off, read, head,
                run(f, whole, t, a, len, p2, i2, d2, prog, cfuel, init, start, any, st2, tail))
