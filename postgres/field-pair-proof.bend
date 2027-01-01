import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as J
import ../lemmas/array.bend as Tree

def field(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<C.Field,la,a,ae,lb,b,be,C.field(K.cur(la,a,i,ae,ok)),C.field(K.cur(lb,b,j,be,ok))>:
  J.cstr(C.Field,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,C.fd.a,i0 => j0 => s0 => ok0 => name => v0 =>
    J.uint(C.Field,la,a,i0,ae,lb,b,j0,be,ok0,4,s0,lim,stores,v0,C.fd.b(name),i1 => j1 => s1 => ok1 => tb => v1 =>
      J.uint(C.Field,la,a,i1,ae,lb,b,j1,be,ok1,2,s1,lim,stores,v1,C.fd.c(name,tb),i2 => j2 => s2 => ok2 => col => v2 =>
        J.uint(C.Field,la,a,i2,ae,lb,b,j2,be,ok2,4,s2,lim,stores,v2,C.fd.d(name,tb,col),i3 => j3 => s3 => ok3 => oid => v3 =>
          J.uint(C.Field,la,a,i3,ae,lb,b,j3,be,ok3,2,s3,lim,stores,v3,C.fd.e(name,tb,col,oid),i4 => j4 => s4 => ok4 => sz => v4 =>
            J.uint(C.Field,la,a,i4,ae,lb,b,j4,be,ok4,4,s4,lim,stores,v4,C.fd.f(name,tb,col,oid,sz),i5 => j5 => s5 => ok5 => md => v5 =>
              J.uint(C.Field,la,a,i5,ae,lb,b,j5,be,ok5,2,s5,lim,stores,v5,C.fd.g(name,tb,col,oid,sz,md),i6 => j6 => s6 => ok6 => fmt => v6 =>
                J.same(C.Field,la,a,i6,ae,lb,b,j6,be,ok6,s6,C.Field{name,tb,col,oid,sz,md,fmt},v6))))))))
