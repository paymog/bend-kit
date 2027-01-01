import Base
import ./unicode.bend as U
import ./graphemes-proof.bend as Graphemes

law fold_idempotent:
  for s: String
  {U.fold(U.fold(s)) == U.fold(s) : String}

# Segmentation may introduce boundaries but never changes any code point.
law graphemes_reconstruct:
  for s: String
  {Graphemes.concat(U.graphemes(s)) == s : String}

law nfd_idempotent:
  for s: String
  {U.nfd(U.nfd(s)) == U.nfd(s) : String}

law nfc_after_nfd:
  for +s: String
  {U.nfc(U.nfd(s)) == U.nfc(s) : String}

law nfd_after_nfc:
  for s: String
  {U.nfd(U.nfc(s)) == U.nfd(s) : String}

law nfc_idempotent:
  for s: String
  {U.nfc(U.nfc(s)) == U.nfc(s) : String}
