import Base
import ./LAWS.bend as Laws
import ./archive-entries-proof.bend as Entry
import ./archive-hop-proof.bend as Hop
import ./archive-roundtrip-proof.bend as Round
import ./bounds-proof.bend as Bounds

def Laws.decoded_payloads_fit(b, es, accepted):
  Bounds.accepted(b, es, accepted)

def Laws.roundtrip(es, b, canonical, accepted):
  Round.native(~(e => a => dst => c => g => eq => Hop.hop(e, a, dst, c, g, eq)), es, b, Entry.snapshot(es), canonical, accepted)
