import Base
import ./decimal-reader-align-proof.bend as Align
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent(+bd: U32,+bs: U32,+m: U32) -> U32:
  U32.sub(U32.sub(U32.add(5169,bd),m),bs)

def total(+a: Nat,+b: Nat,+m: Nat,+fit: N.le(Nat.add(b,m),a)) ->
    {Nat.add(Nat.add(Nat.sub(Nat.sub(a,m),b),m),b) == a : Nat}:
  +u = Nat.sub(a,m)
  +x = Nat.sub(u,b)
  +b_fit = Sub.remain(m,a,b,(%Equal.sym(Nat,Nat.add(m,b),Nat.add(b,m),N.add_comm(m,b)) : N.le(_,a); fit))
  +m_fit = N.le_trans(m,Nat.add(b,m),a,N.le_add_left(m,b),fit)
  +shuffle = Equal.trans(Nat,Nat.add(Nat.add(x,m),b),Nat.add(x,Nat.add(m,b)),Nat.add(x,Nat.add(b,m)),
    N.add_assoc(x,m,b),Equal.cong(Nat,Nat,t => Nat.add(x,t),Nat.add(m,b),Nat.add(b,m),N.add_comm(m,b)))
  Equal.trans(Nat,Nat.add(Nat.add(x,m),b),Nat.add(x,Nat.add(b,m)),a,shuffle,
    Equal.trans(Nat,Nat.add(x,Nat.add(b,m)),Nat.add(Nat.add(x,b),m),a,
      Equal.sym(Nat,Nat.add(Nat.add(x,b),m),Nat.add(x,Nat.add(b,m)),N.add_assoc(x,b,m)),
      (%Equal.sym(Nat,Nat.add(x,b),u,N.sub_add_cancel(u,b,b_fit)) : {Nat.add(_,m) == a : Nat}; N.sub_add_cancel(a,m,m_fit))))

def sub_nat(+a: U32,+b: U32,+n: Nat,+m: Nat,+ae: {U32.to_nat(a) == n : Nat},+be: {U32.to_nat(b) == m : Nat},fit: N.le(m,n)) ->
    {U32.to_nat(U32.sub(a,b)) == Nat.sub(n,m) : Nat}:
  +ok : N.le(U32.to_nat(b),U32.to_nat(a)) = (%Equal.sym(Nat,U32.to_nat(a),n,ae) : N.le(U32.to_nat(b),_); %Equal.sym(Nat,U32.to_nat(b),m,be) : N.le(_,n); fit)
  Equal.trans(Nat,U32.to_nat(U32.sub(a,b)),Nat.sub(U32.to_nat(a),U32.to_nat(b)),Nat.sub(n,m),L.u32_sub_nat(a,b,ok),
    (%Equal.sym(Nat,U32.to_nat(a),n,ae) : {Nat.sub(_,U32.to_nat(b)) == Nat.sub(n,m) : Nat};
     %Equal.sym(Nat,U32.to_nat(b),m,be) : {Nat.sub(n,_) == Nat.sub(n,m) : Nat}; {==}))

def index(+bd: U32,+bs: U32,+m: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    room: N.lt(Nat.add(5169n,U32.to_nat(bd)),cap),
    +fit: N.le(Nat.add(U32.to_nat(bs),U32.to_nat(m)),Nat.add(5169n,U32.to_nat(bd)))) ->
    {U32.to_nat(exponent(bd,bs,m)) == Nat.sub(Nat.sub(Nat.add(5169n,U32.to_nat(bd)),U32.to_nat(m)),U32.to_nat(bs)) : Nat}:
  +b = U32.to_nat(bs)
  +k = U32.to_nat(m)
  +a = Nat.add(5169n,U32.to_nat(bd))
  +x = U32.add(5169,bd)
  +u = U32.sub(x,m)
  +x_eq = Align.add_width(5169,bd,5169n,U32.to_nat(bd),cap,word,{==},{==},room)
  +m_fit = N.le_trans(k,Nat.add(b,k),a,N.le_add_left(k,b),fit)
  +b_fit = Sub.remain(k,a,b,(%Equal.sym(Nat,Nat.add(k,b),Nat.add(b,k),N.add_comm(k,b)) : N.le(_,a); fit))
  +e = U32.sub(u,bs)
  +rank = Nat.sub(Nat.sub(a,k),b)
  Equal.trans(Nat,U32.to_nat(exponent(bd,bs,m)),U32.to_nat(e),rank,
    Equal.cong(U32,Nat,U32.to_nat,exponent(bd,bs,m),e,{==}),
    sub_nat(u,bs,Nat.sub(a,k),b,sub_nat(x,m,a,k,x_eq,{==},m_fit),{==},b_fit))

def swapped(+x: Nat,+a: Nat,+b: Nat) -> {Nat.add(Nat.add(x,a),b) == Nat.add(Nat.add(x,b),a) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(x,a),b),Nat.add(x,Nat.add(a,b)),Nat.add(Nat.add(x,b),a),N.add_assoc(x,a,b),
    Equal.trans(Nat,Nat.add(x,Nat.add(a,b)),Nat.add(x,Nat.add(b,a)),Nat.add(Nat.add(x,b),a),
      Equal.cong(Nat,Nat,t => Nat.add(x,t),Nat.add(a,b),Nat.add(b,a),N.add_comm(a,b)),
      Equal.sym(Nat,Nat.add(Nat.add(x,b),a),Nat.add(x,Nat.add(b,a)),N.add_assoc(x,b,a))))

def left_total(+bd: Nat,+bs: Nat,+m: Nat,+x: Nat,+k: Nat,aligned: {Nat.add(bd,k) == Nat.add(bs,66n) : Nat},
    exp: {Nat.add(Nat.add(x,m),bs) == Nat.add(5169n,bd) : Nat}) -> {Nat.add(Nat.add(x,k),m) == 5235n : Nat}:
  +p = Nat.add(x,m)
  +q = Nat.add(p,k)
  +side : {Nat.add(q,bs) == Nat.add(5235n,bs) : Nat} =
    Equal.trans(Nat,Nat.add(q,bs),Nat.add(Nat.add(p,bs),k),Nat.add(5235n,bs),swapped(p,k,bs),
      (%Equal.sym(Nat,Nat.add(p,bs),Nat.add(5169n,bd),exp) : {Nat.add(_,k) == Nat.add(5235n,bs) : Nat};
       Equal.trans(Nat,Nat.add(Nat.add(5169n,bd),k),Nat.add(5169n,Nat.add(bd,k)),Nat.add(5235n,bs),N.add_assoc(5169n,bd,k),
         (%Equal.sym(Nat,Nat.add(bd,k),Nat.add(bs,66n),aligned) : {Nat.add(5169n,_) == Nat.add(5235n,bs) : Nat};
          Equal.trans(Nat,Nat.add(5169n,Nat.add(bs,66n)),Nat.add(Nat.add(5169n,bs),66n),Nat.add(5235n,bs),
            Equal.sym(Nat,Nat.add(Nat.add(5169n,bs),66n),Nat.add(5169n,Nat.add(bs,66n)),N.add_assoc(5169n,bs,66n)),swapped(5169n,bs,66n))))))
  Equal.trans(Nat,Nat.add(Nat.add(x,k),m),q,5235n,swapped(x,k,m),N.add_right_cancel(q,bs,5235n,side))

def right_total(+bd: Nat,+bs: Nat,+m: Nat,+x: Nat,+k: Nat,aligned: {bd == Nat.add(Nat.add(bs,k),66n) : Nat},
    exp: {Nat.add(Nat.add(x,m),bs) == Nat.add(5169n,bd) : Nat}) -> {Nat.add(x,m) == Nat.add(5235n,k) : Nat}:
  +p = Nat.add(x,m)
  +q = Nat.add(5235n,k)
  N.add_right_cancel(p,bs,q,
    Equal.trans(Nat,Nat.add(p,bs),Nat.add(5169n,bd),Nat.add(q,bs),exp,
      (%Equal.sym(Nat,bd,Nat.add(Nat.add(bs,k),66n),aligned) : {Nat.add(5169n,_) == Nat.add(q,bs) : Nat};
       Equal.trans(Nat,Nat.add(5169n,Nat.add(Nat.add(bs,k),66n)),Nat.add(Nat.add(5169n,Nat.add(bs,k)),66n),Nat.add(q,bs),
         Equal.sym(Nat,Nat.add(Nat.add(5169n,Nat.add(bs,k)),66n),Nat.add(5169n,Nat.add(Nat.add(bs,k),66n)),N.add_assoc(5169n,Nat.add(bs,k),66n)),
         Equal.trans(Nat,Nat.add(Nat.add(5169n,Nat.add(bs,k)),66n),Nat.add(5235n,Nat.add(bs,k)),Nat.add(q,bs),swapped(5169n,Nat.add(bs,k),66n),
           Equal.trans(Nat,Nat.add(5235n,Nat.add(bs,k)),Nat.add(Nat.add(5235n,bs),k),Nat.add(q,bs),
             Equal.sym(Nat,Nat.add(Nat.add(5235n,bs),k),Nat.add(5235n,Nat.add(bs,k)),N.add_assoc(5235n,bs,k)),swapped(5235n,bs,k)))))))

def native_total(+bd: U32,+bs: U32,+m: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    room: N.lt(Nat.add(5169n,U32.to_nat(bd)),cap),
    +fit: N.le(Nat.add(U32.to_nat(bs),U32.to_nat(m)),Nat.add(5169n,U32.to_nat(bd)))) ->
    {Nat.add(Nat.add(U32.to_nat(exponent(bd,bs,m)),U32.to_nat(m)),U32.to_nat(bs)) == Nat.add(5169n,U32.to_nat(bd)) : Nat}:
  +b = U32.to_nat(bs)
  +k = U32.to_nat(m)
  +a = Nat.add(5169n,U32.to_nat(bd))
  %Equal.sym(Nat,U32.to_nat(exponent(bd,bs,m)),Nat.sub(Nat.sub(a,k),b),index(bd,bs,m,cap,word,room,fit)) :
    {Nat.add(Nat.add(_,k),b) == a : Nat}
  total(a,b,k,fit)

type Scale<-left: Bool,-bd: U32,-bs: U32,-m: U32> is Type:
  Scale{exact: Bool.pick(Type,left,
    {Nat.add(Nat.add(U32.to_nat(exponent(bd,bs,m)),U32.to_nat(Align.offset(True{},bd,bs))),U32.to_nat(m)) == 5235n : Nat},
    {Nat.add(U32.to_nat(exponent(bd,bs,m)),U32.to_nat(m)) == Nat.add(5235n,U32.to_nat(Align.offset(False{},bd,bs))) : Nat})}

def left_gap(+bd: U32,+bs: U32,+n: Nat,+s: Nat,+k: Nat,
    ed: {U32.to_nat(bd) == 1n+n : Nat},es: {U32.to_nat(bs) == 1n+s : Nat},
    offset: {U32.to_nat(Align.offset(True{},bd,bs)) == k : Nat},align: {Nat.add(n,k) == Nat.add(s,66n) : Nat}) ->
    {Nat.add(U32.to_nat(bd),U32.to_nat(Align.offset(True{},bd,bs))) == Nat.add(U32.to_nat(bs),66n) : Nat}:
  %Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : {Nat.add(_,U32.to_nat(Align.offset(True{},bd,bs))) == Nat.add(U32.to_nat(bs),66n) : Nat}
  %Equal.sym(Nat,U32.to_nat(bs),1n+s,es) : {Nat.add(1n+n,U32.to_nat(Align.offset(True{},bd,bs))) == Nat.add(_,66n) : Nat}
  %Equal.sym(Nat,U32.to_nat(Align.offset(True{},bd,bs)),k,offset) : {Nat.add(1n+n,_) == Nat.add(1n+s,66n) : Nat}
  Equal.cong(Nat,Nat,t => 1n+t,Nat.add(n,k),Nat.add(s,66n),align)

def right_gap(+bd: U32,+bs: U32,+n: Nat,+s: Nat,+k: Nat,
    ed: {U32.to_nat(bd) == 1n+n : Nat},es: {U32.to_nat(bs) == 1n+s : Nat},
    offset: {U32.to_nat(Align.offset(False{},bd,bs)) == k : Nat},align: {n == Nat.add(Nat.add(s,k),66n) : Nat}) ->
    {U32.to_nat(bd) == Nat.add(Nat.add(U32.to_nat(bs),U32.to_nat(Align.offset(False{},bd,bs))),66n) : Nat}:
  %Equal.sym(Nat,U32.to_nat(bd),1n+n,ed) : {_ == Nat.add(Nat.add(U32.to_nat(bs),U32.to_nat(Align.offset(False{},bd,bs))),66n) : Nat}
  %Equal.sym(Nat,U32.to_nat(bs),1n+s,es) : {1n+n == Nat.add(Nat.add(_,U32.to_nat(Align.offset(False{},bd,bs))),66n) : Nat}
  %Equal.sym(Nat,U32.to_nat(Align.offset(False{},bd,bs)),k,offset) : {1n+n == Nat.add(Nat.add(1n+s,_),66n) : Nat}
  Equal.cong(Nat,Nat,t => 1n+t,n,Nat.add(Nat.add(s,k),66n),align)

def from_gap(left: Bool,+bd: U32,+bs: U32,+m: U32,+n: Nat,+s: Nat,
    ed: {U32.to_nat(bd) == 1n+n : Nat},es: {U32.to_nat(bs) == 1n+s : Nat},gap: Align.Gap<left,bd,bs,n,s>,
    exp: {Nat.add(Nat.add(U32.to_nat(exponent(bd,bs,m)),U32.to_nat(m)),U32.to_nat(bs)) == Nat.add(5169n,U32.to_nat(bd)) : Nat}) ->
    Scale<left,bd,bs,m>:
  match left gap:
    case True{} Align.Gap{+k,offset,aligned}:
      Scale{left_total(U32.to_nat(bd),U32.to_nat(bs),U32.to_nat(m),U32.to_nat(exponent(bd,bs,m)),U32.to_nat(Align.offset(True{},bd,bs)),
        left_gap(bd,bs,n,s,k,ed,es,offset,aligned),exp)}
    case False{} Align.Gap{+k,offset,aligned}:
      Scale{right_total(U32.to_nat(bd),U32.to_nat(bs),U32.to_nat(m),U32.to_nat(exponent(bd,bs,m)),U32.to_nat(Align.offset(False{},bd,bs)),
        right_gap(bd,bs,n,s,k,ed,es,offset,aligned),exp)}
