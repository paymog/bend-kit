import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as MB
import ./pure.bend as Stream
import ./copy-model.bend as M
import ./copy-list-proof.bend as ListP
import ./copy-control-proof.bend as Control
import ./copy-step-proof.bend as Step

def nothing(n: Nat) -> {M.expected(n, Nil{}) == M.Copied{Nil{}, False{}} : M.Copy}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def empty(+f: Nat, +chunk: U32, +cap: U32) ->
    {M.run(1n+f, chunk, cap, Nil{}) == M.expected(U32.to_nat(cap), Nil{}) : M.Copy}:
  +req = U32.to_nat(Stream.request(chunk, cap))
  %Equal.sym(M.Octets(), M.take(Nil{}, req), Nil{}, ListP.take_nil(req)) :
    {M.decide(Stream.read.action(U32.from_nat(M.size(_)), cap), _, Nil{}, req, tail => M.run(f, chunk, U32.sub(cap, U32.from_nat(M.size(_))), tail)) == M.expected(U32.to_nat(cap), Nil{}) : M.Copy}
  Equal.sym(M.Copy, M.expected(U32.to_nat(cap), Nil{}), M.Copied{Nil{}, False{}}, nothing(U32.to_nat(cap)))

def capped(+f: Nat, +chunk: U32, xs: M.Octets()) -> {M.run(1n+f, chunk, 0, xs) == M.expected(0n, xs) : M.Copy}:
  match xs:
    case Nil{}: empty(f, chunk, 0)
    case Con{+b, +more}:
      %Equal.sym(M.Octets(), M.take(more, 0n), Nil{}, ListP.take_zero(more)) :
        {M.decide(Stream.read.action(U32.from_nat(M.size(Con{b, _})), 0), Con{b, _}, Con{b, more}, 1n, tail => M.run(f, chunk, U32.sub(0, U32.from_nat(M.size(Con{b, _}))), tail)) == M.expected(0n, Con{b, more}) : M.Copy}
      {==}

def forward(+f: Nat, +chunk: U32, +cap: U32, +src: M.Octets(), +lim: Nat, +word: {L.pow2(32n) == lim : Nat},
    fuel: N.le(U32.to_nat(cap), f), hc: N.lt(0n, U32.to_nat(chunk)), +hr: N.lt(0n, U32.to_nat(cap)), hs: N.lt(0n, M.size(src)),
    recur: @+c: U32 -> @+tail: M.Octets() -> N.le(1n+U32.to_nat(c), f) -> {M.run(f, chunk, c, tail) == M.expected(U32.to_nat(c), tail) : M.Copy}) ->
    {M.run(1n+f, chunk, cap, src) == M.expected(U32.to_nat(cap), src) : M.Copy}:
  +req = U32.to_nat(Stream.request(chunk, cap))
  +out = M.take(src, req)
  +tail = M.drop(src, req)
  +n = M.size(out)
  +r = U32.to_nat(cap)
  +read = U32.from_nat(n)
  +next = U32.sub(cap, read)
  +after = U32.to_nat(next)
  +read_fit = N.le_trans(n, req, r, ListP.take_bound(req, src), Control.req_bound(chunk, cap, hr))
  +read_pos = ListP.positivity(req, src, Control.req_pos(chunk, cap, hc, hr), hs)
  +word_n = Control.room(n, lim, word, cap, read_fit)
  hp : N.lt(0n, U32.to_nat(read)) = (%Equal.sym(Nat, U32.to_nat(read), n, word_n) : N.lt(0n, _); read_pos)
  hsub : N.le(U32.to_nat(read), r) = (%Equal.sym(Nat, U32.to_nat(read), n, word_n) : N.le(_, r); read_fit)
  nexact : {after == Nat.sub(r, n) : Nat} =
    (%word_n : {after == Nat.sub(r, _) : Nat}; L.u32_sub_nat(cap, read, hsub))
  +cs : {Nat.add(n, after) == r : Nat} =
    (%Equal.sym(Nat, after, Nat.sub(r, n), nexact) : {Nat.add(n, _) == r : Nat}; N.add_sub_of_le(n, r, read_fit))
  fuel_next = Step.fuel_left(n, after, f, read_pos, (%Equal.sym(Nat, Nat.add(n, after), r, cs) : N.le(_, f); fuel))
  %Equal.sym(Stream.ReadAction, Stream.read.action(read, cap), Stream.Forward{}, Control.forwards(read, cap, hp, hr)) :
    {M.decide(_, out, src, req, rest => M.run(f, chunk, next, rest)) == M.expected(r, src) : M.Copy}
  %Equal.sym(M.Copy, M.run(f, chunk, next, tail), M.expected(after, tail), recur(next, tail, fuel_next)) :
    {M.prepend(out, _) == M.expected(r, src) : M.Copy}
  Step.result(after, r, src, out, tail, cs, ListP.split_at(req, src))

def nonempty(n: Nat, +f: Nat, +chunk: U32, +cap: U32, +b: Word(8n), +src: M.Octets(), +lim: Nat, +word: {L.pow2(32n) == lim : Nat},
    e: {U32.to_nat(cap) == n : Nat}, fuel: N.le(U32.to_nat(cap), f), hc: N.lt(0n, U32.to_nat(chunk)),
    recur: @+c: U32 -> @+tail: M.Octets() -> N.le(1n+U32.to_nat(c), f) -> {M.run(f, chunk, c, tail) == M.expected(U32.to_nat(c), tail) : M.Copy}) ->
    {M.run(1n+f, chunk, cap, Con{b, src}) == M.expected(U32.to_nat(cap), Con{b, src}) : M.Copy}:
  match n:
    case 0n:
      %Equal.sym(U32, cap, 0, L.u32_to_nat_inj(cap, 0, e)) : {M.run(1n+f, chunk, _, Con{b, src}) == M.expected(U32.to_nat(_), Con{b, src}) : M.Copy}
      capped(f, chunk, Con{b, src})
    case 1n+ +p:
      forward(f, chunk, cap, Con{b, src}, lim, word, fuel, hc, (%Equal.sym(Nat, U32.to_nat(cap), 1n+p, e) : N.lt(0n, _); {==}), {==}, recur)

def exact(f: Nat, +chunk: U32, +cap: U32, src: M.Octets(), +lim: Nat, +word: {L.pow2(32n) == lim : Nat},
    enough: N.le(1n+U32.to_nat(cap), f), +hc: N.lt(0n, U32.to_nat(chunk))) ->
    {M.run(f, chunk, cap, src) == M.expected(U32.to_nat(cap), src) : M.Copy}:
  match f:
    case 0n:
      Empty.absurd({M.run(0n, chunk, cap, src) == M.expected(U32.to_nat(cap), src) : M.Copy}, MB.false_ne_true()(enough))
    case 1n+ +p:
      match src:
        case Nil{}: empty(p, chunk, cap)
        case Con{b, rest}:
          nonempty(U32.to_nat(cap), p, chunk, cap, b, rest, lim, word, {==}, enough, hc,
            next => tail => room => exact(p, chunk, next, tail, lim, word, room, hc))
