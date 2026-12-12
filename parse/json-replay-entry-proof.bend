import Base
import ./json.bend as J
import ./json-recursive-driver-proof.bend as Driver
import ./json-root-proof.bend as Root
import ./json-input-cursor-proof.bend as Input
import ./json-parser-context-proof.bend as State
import ./json-key-transition-proof.bend as Cursor
import ./json-recursive-budget-proof.bend as Budget
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def le_equal(+a: Nat,+b: Nat,eq: {a == b : Nat}) -> N.le(a,b):
  %Equal.sym(Nat,a,b,eq) : N.le(_,b)
  N.le_refl(b)

def initial_budget(+len: Nat,+n: U32,exact: {len == U32.to_nat(n) : Nat}) ->
    N.le(Budget.budget(len),Space.fuel(n)):
  +m = U32.to_nat(n)
  +eq = Equal.cong(Nat,Nat,k => Budget.budget(k),len,m,exact)
  le_equal(Budget.budget(len),Space.fuel(n),Equal.trans(Nat,Budget.budget(len),Budget.budget(m),Space.fuel(n),eq,
    Equal.cong(Nat,Nat,k => Nat.add(k,4n),Nat.mul(4n,m),Nat.mul(m,4n),N.mul_comm(4n,m))))

def size_at(+a: Nat,+b: Nat,+lim: Nat,eq: {a == b : Nat},fits: N.lt(Nat.add(a,3n),lim)) -> N.lt(Nat.add(b,3n),lim):
  %eq : N.lt(Nat.add(_,3n),lim)
  fits

def at(+s: String,+lim: Nat,+t: Tree.Tree<U32>,+n: U32,+cap: N.le(lim,L.pow2(32n)),
    +scalar: Utf8.scalars(s),+fits: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim),
    +cur: Scan.Cur(Wire.bytes(s),t,n,0)) -> State.State<String.length(s)>:
  +m = String.length(s)
  +g = Space.fuel(n)
  +len = Scan.len(Wire.bytes(s))
  +exact : {len == U32.to_nat(n) : Nat} =
    (%N.add_zero(len) : {_ == U32.to_nat(n) : Nat}; Scan.cur.len(Wire.bytes(s),t,n,0,cur))
  +byte_size : {String.length(Utf8.encode(s)) == U32.to_nat(n) : Nat} =
    Equal.trans(Nat,String.length(Utf8.encode(s)),len,U32.to_nat(n),
      Equal.sym(Nat,len,String.length(Utf8.encode(s)),Input.code_count(Utf8.encode(s))),exact)
  State.State{s,0,0,t,n,lim,g,1n+m,g,State.Value{},State.Top{},{==},Cursor.SourceAt{(scalar,fits),Root.char_fits(s,lim,fits),cur},cap,
    size_at(String.length(Utf8.encode(s)),U32.to_nat(n),lim,byte_size,fits),Space.enough(U32.to_nat(n)),N.le_refl(1n+m),initial_budget(len,n,exact),{==}}

def start(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+scalar: Utf8.scalars(s),
    +fits: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim)) -> State.State<String.length(s)>:
  at(s,lim,Input.tree(s),Input.count(s),cap,scalar,fits,Input.cursor(s,lim,cap,(scalar,fits)))

def text(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+scalar: Utf8.scalars(s),+fits: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim)) ->
    {State.text(String.length(s),start(s,lim,cap,scalar,fits)) == J.parse(s) : Maybe<&2,J.Val>}:
  Driver.root(s)

def packed(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+scalar: Utf8.scalars(s),+fits: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim)) ->
    {Ref.parse.bytes(Ref.utf8(s)) == State.packed(String.length(s),start(s,lim,cap,scalar,fits)) : Maybe<&1,Ref.Val>}:
  Equal.cong(Bytes.Bytes,Maybe<&1,Ref.Val>,Ref.parse.bytes,Ref.utf8(s),Bytes.Bytes{Input.count(s),Tree.reify(U32,Input.tree(s))},Input.bytes(s,lim,cap,(scalar,fits)))
