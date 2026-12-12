import Base
import ./codec.bend as C
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B

type Scan<-A: Type,-enc: List<&1,A> -> List<&1,B.Bytes>,-l: U32,-t: T.Tree<U32>,-e: U32,-s: String,-lim: Nat,-acc: List<&1,A>,-out: C.Cur & List<&1,A>> is Type:
  Broken{fault: Fault.Fault<List<&1,A>,out>}
  Scanned{values: List<&1,A>,prefix: String,tail: String,wire: {s == prefix ++ tail : String},
    read: D.Read<List<&1,A>,l,t,e,True{},out,List.reverse.go(&1,A,acc,values),tail>,pieces: I.Pieces<enc(values),prefix,lim>}
