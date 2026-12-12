import Base
import ./decimal-reader-negative-scale-proof.bend as Scale
import bend-mathlib@0.8.0.0/nat.bend as N

def offset_sum(+a: Nat,+physical: Nat,+bc: Nat,+bias: Nat,+be: Nat,+q: Nat,+delta: Nat,
    center: {Nat.add(a,bc) == Nat.add(be,q) : Nat},rest: {Nat.add(bc,delta) == Nat.add(physical,bias) : Nat}) ->
    {Nat.add(Nat.add(physical,a),bias) == Nat.add(Nat.add(be,delta),q) : Nat}:
  +sum = Nat.add(physical,bias)
  +p = Nat.add(a,bc)
  +t = Nat.add(be,q)
  +u = Nat.add(Nat.add(physical,a),bias)
  +v = Nat.add(Nat.add(be,delta),q)
  Equal.trans(Nat,u,Nat.add(a,sum),v,
    Equal.trans(Nat,u,Nat.add(Nat.add(a,physical),bias),Nat.add(a,sum),
      Equal.cong(Nat,Nat,w => Nat.add(w,bias),Nat.add(physical,a),Nat.add(a,physical),N.add_comm(physical,a)),N.add_assoc(a,physical,bias)),
    (%rest : {Nat.add(a,_) == v : Nat};
     Equal.trans(Nat,Nat.add(a,Nat.add(bc,delta)),Nat.add(p,delta),v,
       Equal.sym(Nat,Nat.add(p,delta),Nat.add(a,Nat.add(bc,delta)),N.add_assoc(a,bc,delta)),
       Equal.trans(Nat,Nat.add(p,delta),Nat.add(t,delta),v,Equal.cong(Nat,Nat,w => Nat.add(w,delta),p,t,center),Scale.swapped(be,q,delta)))))

def unbiased(+top: Nat,+x: Nat,+q: Nat,+a: Nat,+physical: Nat,+bias: Nat,+print_bias: Nat,+be: Nat,+delta: Nat,
    center: {Nat.add(a,print_bias) == Nat.add(be,q) : Nat},rest: {Nat.add(print_bias,delta) == Nat.add(physical,bias) : Nat},
    measured: {Nat.add(top,Nat.add(x,q)) == Nat.add(Nat.add(physical,a),bias) : Nat}) ->
    {Nat.add(top,x) == Nat.add(be,delta) : Nat}:
  +u = Nat.add(top,x)
  +v = Nat.add(be,delta)
  +w = Nat.add(Nat.add(physical,a),bias)
  N.add_right_cancel(u,q,v,Equal.trans(Nat,Nat.add(u,q),Nat.add(top,Nat.add(x,q)),Nat.add(v,q),N.add_assoc(top,x,q),
    Equal.trans(Nat,Nat.add(top,Nat.add(x,q)),w,Nat.add(v,q),measured,offset_sum(a,physical,print_bias,bias,be,q,delta,center,rest))))

def left_exact(+x: Nat,+top: Nat,+adj: Nat,+need: Nat,+target: Nat,
    floor: {Nat.add(top,need) == target : Nat},index: {Nat.add(top,x) == Nat.add(target,adj) : Nat}) ->
    {x == Nat.add(need,adj) : Nat}:
  N.add_left_cancel(top,x,Nat.add(need,adj),
    Equal.trans(Nat,Nat.add(top,x),Nat.add(target,adj),Nat.add(top,Nat.add(need,adj)),index,
      (%floor : {Nat.add(_,adj) == Nat.add(top,Nat.add(need,adj)) : Nat}; N.add_assoc(top,need,adj))))

def right_exact(+x: Nat,+top: Nat,+adj: Nat,+sh: Nat,+target: Nat,
    floor: {Nat.add(sh,target) == top : Nat},index: {Nat.add(top,x) == Nat.add(target,adj) : Nat}) ->
    {Nat.add(x,sh) == adj : Nat}:
  N.add_left_cancel(target,Nat.add(x,sh),adj,
    Equal.trans(Nat,Nat.add(target,Nat.add(x,sh)),Nat.add(Nat.add(target,sh),x),Nat.add(target,adj),
      Equal.trans(Nat,Nat.add(target,Nat.add(x,sh)),Nat.add(Nat.add(target,x),sh),Nat.add(Nat.add(target,sh),x),
        Equal.sym(Nat,Nat.add(Nat.add(target,x),sh),Nat.add(target,Nat.add(x,sh)),N.add_assoc(target,x,sh)),Scale.swapped(target,x,sh)),
      Equal.trans(Nat,Nat.add(Nat.add(target,sh),x),Nat.add(Nat.add(sh,target),x),Nat.add(target,adj),
        Equal.cong(Nat,Nat,w => Nat.add(w,x),Nat.add(target,sh),Nat.add(sh,target),N.add_comm(target,sh)),
        (%Equal.sym(Nat,Nat.add(sh,target),top,floor) : {Nat.add(_,x) == Nat.add(target,adj) : Nat}; index))))
