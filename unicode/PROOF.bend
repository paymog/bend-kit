import Base
import ./LAWS.bend as Laws
import ./graphemes-proof.bend as Graphemes
import ./fold-proof.bend as Fold
import ./fold-certificate.bend as FoldTable
import ./normalization-nfd-proof.bend as Nfd
import ./normalization-compose-proof.bend as Nfc

def Laws.fold_ascii():
  {==}

def Laws.fold_sharp_s():
  {==}

def Laws.fold_dotted_i():
  {==}

def Laws.fold_sigma():
  {==}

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

def Laws.nfc_part0():
  {==}

def Laws.nfd_part0():
  {==}

def Laws.nfc_part0_order():
  {==}

def Laws.nfd_part0_order():
  {==}

def Laws.nfc_exclusion():
  {==}

def Laws.nfd_exclusion():
  {==}

def Laws.nfc_hangul():
  {==}

def Laws.nfd_hangul():
  {==}

def Laws.nfc_part2_order():
  {==}

def Laws.nfd_part2_order():
  {==}

def Laws.nfc_part3():
  {==}

def Laws.nfd_part3():
  {==}

def Laws.nfc_part4():
  {==}

def Laws.nfd_part4():
  {==}

def Laws.nfc_part5():
  {==}

def Laws.nfd_part5():
  {==}

def Laws.graphemes_crlf():
  {==}

def Laws.graphemes_hangul():
  {==}

def Laws.graphemes_flags():
  {==}

def Laws.graphemes_emoji_zwj():
  {==}

def Laws.graphemes_conjunct():
  {==}

def Laws.graphemes_conjunct_break():
  {==}
