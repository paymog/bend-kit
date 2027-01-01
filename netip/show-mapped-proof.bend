import Base
import ./netip.bend as Netip
import ./show-v4-proof.bend as V4
import ./show-string-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L


def text(+w: U32) -> String:
  "::ffff:" ++ Netip.v4.show(w)

def start() -> Netip.Walk:
  Netip.Walk{1n, Some{1n}, Netip.Slots{65535, 0, 0, 0, 0, 0, 0, 0}}

def parse(+w: U32) -> {Netip.parse(text(w)) == Some{Netip.V6{0, 0, 65535, w}} : Maybe<&2, Netip.Addr>}:
  Equal.trans(Maybe<&2, Netip.Addr>, V4.scan(Netip.v4.show(w), start()), Netip.dotted(start(), w), Some{Netip.V6{0, 0, 65535, w}}, V4.word(w, start()),
    Equal.cong(U32, Maybe<&2, Netip.Addr>, d => Some{Netip.V6{0, 0, 65535, d}}, U32.add(U32.mul(U32.div(w, 65536), 65536), U32.mod(w, 65536)), w,
      L.u32_div_mul_add_mod(w, 65536, {==})))

def clean(+w: U32) -> S.Clean(Chr{47}, text(w)):
  S.append.clean(Chr{47}, "::ffff:", Netip.v4.show(w), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), V4.slash(w))