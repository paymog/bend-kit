import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./LAWS.bend as Laws
import ./copy-model.bend as M
import ./copy-control-proof.bend as Control
import ./copy-loop-proof.bend as Loop

def Laws.copy_prefix(chunk, cap, src, valid):
  +fuel : Nat = 1n+U32.to_nat(cap)
  Loop.exact(fuel, chunk, cap, M.flatten(src), L.pow2(32n), {==}, N.le_refl(fuel), Control.valid_chunk(chunk, valid))

def Laws.request_bounds(chunk, remaining, valid, positive):
  (Control.req_pos(chunk, remaining, Control.valid_chunk(chunk, valid), positive),
    Control.req_chunk(chunk, remaining, positive), Control.req_bound(chunk, remaining, positive))
