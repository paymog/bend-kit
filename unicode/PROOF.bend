import Base
import ./LAWS.bend as Laws
import ./graphemes-proof.bend as Graphemes
import ./fold-proof.bend as Fold
import ./fold-certificate.bend as FoldTable
import ./normalization-nfd-proof.bend as Nfd
import ./normalization-compose-proof.bend as Nfc

def Laws.fold_idempotent(s):
  Fold.idempotent(~FoldTable.outputs, s)

def Laws.graphemes_reconstruct(s):
  Graphemes.exact(s)

def Laws.nfd_idempotent(s):
  Nfd.idempotent(s)

def Laws.nfc_after_nfd(s):
  Nfc.after_nfd(s, Nfd.idempotent(s))

def Laws.nfd_after_nfc(s):
  Nfc.preserves(s)

def Laws.nfc_idempotent(s):
  Nfc.idempotent(s)
