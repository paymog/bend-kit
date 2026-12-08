# inflate's packed match copy on the byte-string model: it appends what the byte loop appends.
import Base
import ./zlib.bend as Z
import ./out-proof.bend as O
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the byte loop on strings

def cpy_add(a: Nat, +b: Nat, +d: Nat, +o: String) -> {O.cpy(Nat.add(a, b), d, o) == O.cpy(b, d, O.cpy(a, d, o)) : String}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cpy_add(p, b, d, O.snoc(o, BM.byte_at(o, Nat.sub(String.length(o), d))))

def cpy_byte(+P: String, +c: U32, +t: String, +d: Nat, +eS: {1n+String.length(t) == d : Nat}) -> {BM.byte_at(P ++ SCon{Chr{c}, t}, Nat.sub(String.length(P ++ SCon{Chr{c}, t}), d)) == c : U32}:
  +S = {SCon{Chr{c}, t} : String}
  +lp = String.length(P)
  +es : {Nat.sub(String.length(P ++ S), d) == lp : Nat} = (
    %Equal.sym(Nat, String.length(P ++ S), Nat.add(lp, String.length(S)), Packed.length_append(P, S)) : {Nat.sub(_, d) == lp : Nat}
    %Equal.sym(Nat, String.length(S), d, eS) : {Nat.sub(Nat.add(lp, _), d) == lp : Nat}
    MNat.add_sub_cancel(lp, d))
  %Equal.sym(Nat, Nat.sub(String.length(P ++ S), d), lp, es) : {BM.byte_at(P ++ S, _) == c : U32}
  %Equal.sym(U32, BM.byte_at(P ++ S, lp), BM.byte_at(S, Nat.sub(lp, lp)), BM.byte_at_right(P, S, lp, MNat.le_refl(lp))) : {_ == c : U32}
  %Equal.sym(Nat, Nat.sub(lp, lp), 0n, MNat.sub_self(lp)) : {BM.byte_at(S, _) == c : U32}
  {==}

# Without overlap, k bytes copied from d back are the k bytes starting d back.
def cpy_ps(k: Nat, +d: Nat, +P: String, S: String, +eS: {String.length(S) == d : Nat}, +hk: MNat.le(k, d)) -> {O.cpy(k, d, P ++ S) == P ++ (S ++ BM.take_s(k, S)) : String}:
  match k S:
    case 0n _:
      Equal.cong(String, String, r => P ++ r, S, S ++ SNil{}, Equal.sym(String, S ++ SNil{}, S, O.append_nil(S)))
    case 1n+p SNil{}:
      +h0 : MNat.le(1n+p, 0n) = (%Equal.sym(Nat, 0n, d, eS) : MNat.le(1n+p, _); hk)
      Empty.absurd({O.cpy(1n+p, d, P ++ SNil{}) == P ++ (SNil{} ++ BM.take_s(1n+p, SNil{})) : String}, MNat.internal_false_ne_true(h0))
    case 1n+ +p SCon{Chr{+c}, +t}:
      +C = {SCon{Chr{c}, SNil{}} : String}
      +S = {SCon{Chr{c}, t} : String}
      +x = BM.take_s(p, t)
      +R = {P ++ SCon{Chr{c}, t ++ SCon{Chr{c}, x}} : String}
      +e2 : {O.snoc(P ++ S, c) == (P ++ C) ++ (t ++ C) : String} = Equal.trans(String, (P ++ S) ++ C, P ++ (S ++ C), (P ++ C) ++ (t ++ C), Packed.append_assoc(P, S, C), Equal.sym(String, (P ++ C) ++ (t ++ C), P ++ (C ++ (t ++ C)), Packed.append_assoc(P, C, t ++ C)))
      +eS2 : {String.length(t ++ C) == d : Nat} = Equal.trans(Nat, String.length(O.snoc(t, c)), 1n+String.length(t), d, O.len_snoc(t, c), eS)
      +ht : MNat.le(p, String.length(t)) = (%Equal.sym(Nat, 1n+String.length(t), d, eS) : MNat.le(1n+p, _); hk)
      +ih = cpy_ps(p, d, P ++ C, t ++ C, eS2, MNat.le_trans(p, 1n+p, d, MNat.le_of_lt(p, 1n+p, MNat.lt_succ_self(p)), hk))
      +e3 : {(P ++ C) ++ ((t ++ C) ++ BM.take_s(p, t ++ C)) == R : String} = (
        %Equal.sym(String, BM.take_s(p, t ++ C), x, O.take_app_le(p, t, C, ht)) : {(P ++ C) ++ ((t ++ C) ++ _) == R : String}
        %Equal.sym(String, (t ++ C) ++ x, t ++ (C ++ x), Packed.append_assoc(t, C, x)) : {(P ++ C) ++ _ == R : String}
        Packed.append_assoc(P, C, t ++ SCon{Chr{c}, x}))
      %Equal.sym(U32, BM.byte_at(P ++ S, Nat.sub(String.length(P ++ S), d)), c, cpy_byte(P, c, t, d, eS)) : {O.cpy(p, d, O.snoc(P ++ S, _)) == R : String}
      %Equal.sym(String, O.snoc(P ++ S, c), (P ++ C) ++ (t ++ C), e2) : {O.cpy(p, d, _) == R : String}
      Equal.trans(String, O.cpy(p, d, (P ++ C) ++ (t ++ C)), (P ++ C) ++ ((t ++ C) ++ BM.take_s(p, t ++ C)), R, ih, e3)

# The same, for the string as it stands: the k bytes from d back are appended.
def cpy_sl(+k: Nat, +d: Nat, +o: String, +hd: MNat.le(d, String.length(o)), +hk: MNat.le(k, d)) -> {O.cpy(k, d, o) == o ++ BM.take_s(k, Lane.drop_s(Nat.sub(String.length(o), d), o)) : String}:
  +m = Nat.sub(String.length(o), d)
  +P = BM.take_s(m, o)
  +S = Lane.drop_s(m, o)
  +eS : {String.length(S) == d : Nat} = (
    %Equal.sym(Nat, String.length(S), Nat.sub(String.length(o), m), BM.length_drop(m, o)) : {_ == d : Nat}
    MNat.sub_sub_self(String.length(o), d, hd))
  +T = BM.take_s(k, S)
  %BM.take_drop(m, o) : {O.cpy(k, d, _) == _ ++ T : String}
  %Equal.sym(String, (P ++ S) ++ T, P ++ (S ++ T), Packed.append_assoc(P, S, T)) : {O.cpy(k, d, P ++ S) == _ : String}
  cpy_ps(k, d, P, S, eS, hk)
