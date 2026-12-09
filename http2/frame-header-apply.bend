# Written header bytes are what the frame reader rebuilds.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as PackedRead
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-round-proof.bend as Round
import ./frame-len-proof.bend as Len
import ./frame-len-header.bend as Read
import ./frame-header-proof.bend as Head
import ./frame-octet-proof.bend as Octet
import ./frame-id-ugo.bend as Ugo
import ./frame-id-read.bend as Id
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def b8(+x: U32) -> {Local.b8(x) == Bytes.b8(x) : U32}:
  {==}

def len0(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 0) == Bytes.b8(U32.shrn(len, 16n)) : U32}:
  %b8(U32.shrn(len, 16n)) : {Packed.peek(Round.t9(n, len, kind, flags, id), 0) == _ : U32}
  Round.peek0(n, len, kind, flags, id, lim, b, h, room)

def len1(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 1) == Bytes.b8(U32.shrn(len, 8n)) : U32}:
  %b8(U32.shrn(len, 8n)) : {Packed.peek(Round.t9(n, len, kind, flags, id), 1) == _ : U32}
  Round.peek1(n, len, kind, flags, id, lim, b, h, room)

def len2(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 2) == Bytes.b8(len) : U32}:
  %b8(len) : {Packed.peek(Round.t9(n, len, kind, flags, id), 2) == _ : U32}
  Round.peek2(n, len, kind, flags, id, lim, b, h, room)

def read_len(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +nz: {U32.is_gt(len, 16777215) == False{} : Bool}) ->
    {Head.read(Round.t9(n, len, kind, flags, id), 0, 3) == len : U32}:
  Read.header_len(Round.t9(n, len, kind, flags, id), len,
    len0(n, len, kind, flags, id, lim, b, h, room),
    len1(n, len, kind, flags, id, lim, b, h, room),
    len2(n, len, kind, flags, id, lim, b, h, room),
    Len.shr24_zero(len, nz))

def byte3(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 3) == Bytes.b8(kind) : U32}:
  %b8(kind) : {Packed.peek(Round.t9(n, len, kind, flags, id), 3) == _ : U32}
  Round.peek3(n, len, kind, flags, id, lim, b, h, room)

def read_kind(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +small: {U32.is_gt(kind, 255) == False{} : Bool}) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 3) == kind : U32}:
  %Octet.octet(kind, small) : {Packed.peek(Round.t9(n, len, kind, flags, id), 3) == _ : U32}
  byte3(n, len, kind, flags, id, lim, b, h, room)

def byte4(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 4) == Bytes.b8(flags) : U32}:
  %b8(flags) : {Packed.peek(Round.t9(n, len, kind, flags, id), 4) == _ : U32}
  Round.peek4(n, len, kind, flags, id, lim, b, h, room)

def read_flags(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +small: {U32.is_gt(flags, 255) == False{} : Bool}) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 4) == flags : U32}:
  %Octet.octet(flags, small) : {Packed.peek(Round.t9(n, len, kind, flags, id), 4) == _ : U32}
  byte4(n, len, kind, flags, id, lim, b, h, room)

def id5(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 5) == Bytes.b8(U32.shrn(id, 24n)) : U32}:
  %b8(U32.shrn(id, 24n)) : {Packed.peek(Round.t9(n, len, kind, flags, id), 5) == _ : U32}
  Round.peek5(n, len, kind, flags, id)

def id6(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 6) == Bytes.b8(U32.shrn(id, 16n)) : U32}:
  %b8(U32.shrn(id, 16n)) : {Packed.peek(Round.t9(n, len, kind, flags, id), 6) == _ : U32}
  Round.peek6(n, len, kind, flags, id, lim, b, h, room)

def id7(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 7) == Bytes.b8(U32.shrn(id, 8n)) : U32}:
  %b8(U32.shrn(id, 8n)) : {Packed.peek(Round.t9(n, len, kind, flags, id), 7) == _ : U32}
  Round.peek7(n, len, kind, flags, id, lim, b, h, room)

def id8(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Round.t9(n, len, kind, flags, id), 8) == Bytes.b8(id) : U32}:
  %b8(id) : {Packed.peek(Round.t9(n, len, kind, flags, id), 8) == _ : U32}
  Round.peek8(n, len, kind, flags, id, lim, b, h, room)

def read_open(+t: Tree.Tree<U32>) ->
    {Head.read(t, 5, 4) == PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)) : U32}:
  {==}

def read_id(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Head.read(Round.t9(n, len, kind, flags, id), 5, 4) == id : U32}:
  +t = Round.t9(n, len, kind, flags, id)
  %Equal.sym(U32, Head.read(t, 5, 4), PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)), read_open(t)) :
    {_ == id : U32}
  %Equal.sym(U32, PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)),
    Ugo.join4(Packed.peek(t, 5), Packed.peek(t, 6), Packed.peek(t, 7), Packed.peek(t, 8)), Ugo.ugo4(t)) :
    {_ == id : U32}
  %Equal.sym(U32, Packed.peek(t, 5), Bytes.b8(U32.shrn(id, 24n)), id5(n, len, kind, flags, id)) :
    {Ugo.join4(_, Packed.peek(t, 6), Packed.peek(t, 7), Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 6), Bytes.b8(U32.shrn(id, 16n)), id6(n, len, kind, flags, id, lim, b, h, room)) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), _, Packed.peek(t, 7), Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 7), Bytes.b8(U32.shrn(id, 8n)), id7(n, len, kind, flags, id, lim, b, h, room)) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), Bytes.b8(U32.shrn(id, 16n)), _, Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 8), Bytes.b8(id), id8(n, len, kind, flags, id, lim, b, h, room)) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), Bytes.b8(U32.shrn(id, 16n)), Bytes.b8(U32.shrn(id, 8n)), _) == id : U32}
  Id.id_back(id)
