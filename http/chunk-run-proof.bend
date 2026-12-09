# Reading a data run in bulk performs the same transitions as feeding its bytes.
import Base
import ./pure.bend as Http
import ./chunk-proof.bend as Chunk
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def phase(left: Nat, k: U32) -> Http.Dc:
  match left:
    case 0n:
      Http.DcDataCr{}
    case 1n+p:
      Http.DcData{k}

def le_sum(n: Nat, +left: Nat) -> {Nat.is_le(Nat.add(n, left), n) == Nat.is_le(left, 0n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_sum(p, left)

def pick_phase(left: Nat, +diff: U32) ->
    {Bool.pick(Http.Dc, Nat.is_le(left, 0n), Http.DcDataCr{}, Http.DcData{diff}) == phase(left, diff) : Http.Dc}:
  match left:
    case 0n:
      {==}
    case 1n+p:
      {==}

def data_phase(+k: U32, +m: U32, +left: Nat, e: {U32.to_nat(k) == Nat.add(U32.to_nat(m), left) : Nat}) ->
    {Http.dc.data(k, m) == phase(left, U32.sub(k, m)) : Http.Dc}:
  +mn = U32.to_nat(m)
  +kn = U32.to_nat(k)
  +diff = U32.sub(k, m)
  %Equal.sym(Bool, U32.is_le(k, m), Nat.is_le(kn, mn), Lemmas.u32_is_le_nat(k, m)) :
    {Bool.pick(Http.Dc, _, Http.DcDataCr{}, Http.DcData{diff}) == phase(left, diff) : Http.Dc}
  %Equal.sym(Nat, kn, Nat.add(mn, left), e) :
    {Bool.pick(Http.Dc, Nat.is_le(_, mn), Http.DcDataCr{}, Http.DcData{diff}) == phase(left, diff) : Http.Dc}
  %Equal.sym(Bool, Nat.is_le(Nat.add(mn, left), mn), Nat.is_le(left, 0n), le_sum(mn, left)) :
    {Bool.pick(Http.Dc, _, Http.DcDataCr{}, Http.DcData{diff}) == phase(left, diff) : Http.Dc}
  pick_phase(left, diff)

def diff_nat(+k: U32, +m: U32, +left: Nat, +e: {U32.to_nat(k) == Nat.add(U32.to_nat(m), left) : Nat}) ->
    {U32.to_nat(U32.sub(k, m)) == left : Nat}:
  +kn = U32.to_nat(k)
  +mn = U32.to_nat(m)
  +le : MNat.le(mn, kn) = (%Equal.sym(Nat, kn, Nat.add(mn, left), e) : MNat.le(mn, _); MNat.le_add_right(mn, left))
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, m)), Nat.sub(kn, mn), Lemmas.u32_sub_nat(k, m, le)) : {_ == left : Nat}
  %Equal.sym(Nat, kn, Nat.add(mn, left), e) : {Nat.sub(_, mn) == left : Nat}
  %MNat.add_comm(left, mn) : {Nat.sub(_, mn) == left : Nat}
  MNat.add_sub_cancel(left, mn)

def same_diff(+k: U32, +m: U32, +k1: U32, +m1: U32, +left: Nat,
    e: {U32.to_nat(k) == Nat.add(U32.to_nat(m), left) : Nat}, e1: {U32.to_nat(k1) == Nat.add(U32.to_nat(m1), left) : Nat}) ->
    {U32.sub(k1, m1) == U32.sub(k, m) : U32}:
  +a = U32.sub(k1, m1)
  +b = U32.sub(k, m)
  Lemmas.u32_to_nat_inj(a, b, Equal.trans(Nat, U32.to_nat(a), left, U32.to_nat(b), diff_nat(k1, m1, left, e1),
    Equal.sym(Nat, U32.to_nat(b), left, diff_nat(k, m, left, e))))

def run(+s: String, -rest: String, -acc: String, +k: U32, +m: U32, +left: Nat,
    +size: {U32.to_nat(m) == String.length(s) : Nat}, +room: {U32.to_nat(k) == Nat.add(U32.to_nat(m), left) : Nat}) ->
    {Http.dc.feed(s ++ rest, phase(Nat.add(String.length(s), left), k), acc) ==
      Http.dc.feed(rest, phase(left, U32.sub(k, m)), String.reverse.go(s, acc)) : Http.Dco}:
  match s:
    case SNil{}:
      +d = U32.sub(k, m)
      +e = diff_nat(k, m, left, room)
      +ke : {U32.to_nat(k) == left : Nat} = (%size : {U32.to_nat(k) == Nat.add(_, left) : Nat}; room)
      %Lemmas.u32_to_nat_inj(k, d, Equal.trans(Nat, U32.to_nat(k), left, U32.to_nat(d), ke, Equal.sym(Nat, U32.to_nat(d), left, e))) :
        {Http.dc.feed(rest, phase(left, k), acc) == Http.dc.feed(rest, phase(left, _), acc) : Http.Dco}
      {==}
    case SCon{h, +tail}:
      +n = String.length(tail)
      +k1 = U32.sub(k, 1)
      +m1 = U32.sub(m, 1)
      -a : String = SCon{h, acc}
      +kn : {U32.to_nat(k) == 1n+Nat.add(n, left) : Nat} = (%size : {U32.to_nat(k) == Nat.add(_, left) : Nat}; room)
      +ms = Chunk.remaining(m, n, size)
      +ks = Chunk.remaining(k, Nat.add(n, left), kn)
      +r : {U32.to_nat(k1) == Nat.add(U32.to_nat(m1), left) : Nat} = (%Equal.sym(Nat, U32.to_nat(m1), n, ms) : {U32.to_nat(k1) == Nat.add(_, left) : Nat}; ks)
      +step : {Http.dc.data(k, 1) == phase(Nat.add(n, left), k1) : Http.Dc} = data_phase(k, 1, Nat.add(n, left), kn)
      %Equal.sym(Http.Dc, Http.dc.data(k, 1), phase(Nat.add(n, left), k1), step) :
        {Http.dc.feed(tail ++ rest, _, a) == Http.dc.feed(rest, phase(left, U32.sub(k, m)), String.reverse.go(tail, a)) : Http.Dco}
      %same_diff(k, m, k1, m1, left, room, r) :
        {Http.dc.feed(tail ++ rest, phase(Nat.add(n, left), k1), a) ==
          Http.dc.feed(rest, phase(left, _), String.reverse.go(tail, a)) : Http.Dco}
      run(tail, rest, a, k1, m1, left, ms, r)

def before(+s: String, +left: Nat, +k: U32, nonempty: MNat.lt(0n, String.length(s))) ->
    {phase(Nat.add(String.length(s), left), k) == Http.DcData{k} : Http.Dc}:
  match s:
    case SNil{}:
      Empty.absurd({phase(left, k) == Http.DcData{k} : Http.Dc}, MNat.lt_irrefl(0n)(nonempty))
    case SCon{h, t}:
      {==}

def run_data(+s: String, -rest: String, -acc: String, +k: U32, +m: U32, +left: Nat,
    nonempty: MNat.lt(0n, String.length(s)), size: {U32.to_nat(m) == String.length(s) : Nat},
    +room: {U32.to_nat(k) == Nat.add(U32.to_nat(m), left) : Nat}) ->
    {Http.dc.feed(s ++ rest, Http.DcData{k}, acc) ==
      Http.dc.feed(rest, Http.dc.data(k, m), String.reverse.go(s, acc)) : Http.Dco}:
  %before(s, left, k, nonempty) :
    {Http.dc.feed(s ++ rest, _, acc) == Http.dc.feed(rest, Http.dc.data(k, m), String.reverse.go(s, acc)) : Http.Dco}
  %Equal.sym(Http.Dc, Http.dc.data(k, m), phase(left, U32.sub(k, m)), data_phase(k, m, left, room)) :
    {Http.dc.feed(s ++ rest, phase(Nat.add(String.length(s), left), k), acc) ==
      Http.dc.feed(rest, _, String.reverse.go(s, acc)) : Http.Dco}
  run(s, rest, acc, k, m, left, size, room)
