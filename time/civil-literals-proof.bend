import Base
import ./civil-constant-proof.bend as C
import ./civil-era-decode-proof.bend as E
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Succinct literal arithmetic via checked bounded reductions (bendlang/bend#1071).
def twice(+k: Nat,+n: Nat,+v: Nat,+out: Nat,h: {Nat.mul(k,n) == v : Nat},e: {Nat.double(v) == out : Nat}) -> {Nat.mul(Nat.double(k),n) == out : Nat}:
  Equal.trans(Nat,Nat.mul(Nat.double(k),n),Nat.double(Nat.mul(k,n)),out,N.double_mul_sym(k,n),
    Equal.trans(Nat,Nat.double(Nat.mul(k,n)),Nat.double(v),out,Equal.cong(Nat,Nat,Nat.double,Nat.mul(k,n),v,h),e))

def double.n1024() -> {Nat.double(1024n) == 2048n : Nat}:
  mid = C.stretch(0n,0n,512n,1024n,512n,1024n,{==},{==},{==},{==})
  C.stretch(512n,1024n,512n,1024n,1024n,2048n,mid,{==},{==},{==})

def double.n2048() -> {Nat.double(2048n) == 4096n : Nat}:
  mid = C.stretch(1024n,2048n,512n,1024n,1536n,3072n,double.n1024(),{==},{==},{==})
  C.stretch(1536n,3072n,512n,1024n,2048n,4096n,mid,{==},{==},{==})

def double.n3072() -> {Nat.double(3072n) == 6144n : Nat}:
  mid = C.stretch(2048n,4096n,512n,1024n,2560n,5120n,double.n2048(),{==},{==},{==})
  C.stretch(2560n,5120n,512n,1024n,3072n,6144n,mid,{==},{==},{==})

def double.n4096() -> {Nat.double(4096n) == 8192n : Nat}:
  mid = C.stretch(3072n,6144n,512n,1024n,3584n,7168n,double.n3072(),{==},{==},{==})
  C.stretch(3584n,7168n,512n,1024n,4096n,8192n,mid,{==},{==},{==})

def double.n5120() -> {Nat.double(5120n) == 10240n : Nat}:
  mid = C.stretch(4096n,8192n,512n,1024n,4608n,9216n,double.n4096(),{==},{==},{==})
  C.stretch(4608n,9216n,512n,1024n,5120n,10240n,mid,{==},{==},{==})

def double.n6144() -> {Nat.double(6144n) == 12288n : Nat}:
  mid = C.stretch(5120n,10240n,512n,1024n,5632n,11264n,double.n5120(),{==},{==},{==})
  C.stretch(5632n,11264n,512n,1024n,6144n,12288n,mid,{==},{==},{==})

def double.n7168() -> {Nat.double(7168n) == 14336n : Nat}:
  mid = C.stretch(6144n,12288n,512n,1024n,6656n,13312n,double.n6144(),{==},{==},{==})
  C.stretch(6656n,13312n,512n,1024n,7168n,14336n,mid,{==},{==},{==})

def double.n8192() -> {Nat.double(8192n) == 16384n : Nat}:
  mid = C.stretch(7168n,14336n,512n,1024n,7680n,15360n,double.n7168(),{==},{==},{==})
  C.stretch(7680n,15360n,512n,1024n,8192n,16384n,mid,{==},{==},{==})

def double.n9216() -> {Nat.double(9216n) == 18432n : Nat}:
  mid = C.stretch(8192n,16384n,512n,1024n,8704n,17408n,double.n8192(),{==},{==},{==})
  C.stretch(8704n,17408n,512n,1024n,9216n,18432n,mid,{==},{==},{==})

def double.n10240() -> {Nat.double(10240n) == 20480n : Nat}:
  mid = C.stretch(9216n,18432n,512n,1024n,9728n,19456n,double.n9216(),{==},{==},{==})
  C.stretch(9728n,19456n,512n,1024n,10240n,20480n,mid,{==},{==},{==})

def double.n11264() -> {Nat.double(11264n) == 22528n : Nat}:
  mid = C.stretch(10240n,20480n,512n,1024n,10752n,21504n,double.n10240(),{==},{==},{==})
  C.stretch(10752n,21504n,512n,1024n,11264n,22528n,mid,{==},{==},{==})

def double.n12288() -> {Nat.double(12288n) == 24576n : Nat}:
  mid = C.stretch(11264n,22528n,512n,1024n,11776n,23552n,double.n11264(),{==},{==},{==})
  C.stretch(11776n,23552n,512n,1024n,12288n,24576n,mid,{==},{==},{==})

def double.n13312() -> {Nat.double(13312n) == 26624n : Nat}:
  mid = C.stretch(12288n,24576n,512n,1024n,12800n,25600n,double.n12288(),{==},{==},{==})
  C.stretch(12800n,25600n,512n,1024n,13312n,26624n,mid,{==},{==},{==})

def double.n14336() -> {Nat.double(14336n) == 28672n : Nat}:
  mid = C.stretch(13312n,26624n,512n,1024n,13824n,27648n,double.n13312(),{==},{==},{==})
  C.stretch(13824n,27648n,512n,1024n,14336n,28672n,mid,{==},{==},{==})

def double.n15360() -> {Nat.double(15360n) == 30720n : Nat}:
  mid = C.stretch(14336n,28672n,512n,1024n,14848n,29696n,double.n14336(),{==},{==},{==})
  C.stretch(14848n,29696n,512n,1024n,15360n,30720n,mid,{==},{==},{==})

def double.n16384() -> {Nat.double(16384n) == 32768n : Nat}:
  mid = C.stretch(15360n,30720n,512n,1024n,15872n,31744n,double.n15360(),{==},{==},{==})
  C.stretch(15872n,31744n,512n,1024n,16384n,32768n,mid,{==},{==},{==})

def double.n17408() -> {Nat.double(17408n) == 34816n : Nat}:
  mid = C.stretch(16384n,32768n,512n,1024n,16896n,33792n,double.n16384(),{==},{==},{==})
  C.stretch(16896n,33792n,512n,1024n,17408n,34816n,mid,{==},{==},{==})

def double.n18432() -> {Nat.double(18432n) == 36864n : Nat}:
  mid = C.stretch(17408n,34816n,512n,1024n,17920n,35840n,double.n17408(),{==},{==},{==})
  C.stretch(17920n,35840n,512n,1024n,18432n,36864n,mid,{==},{==},{==})

def double.n19456() -> {Nat.double(19456n) == 38912n : Nat}:
  mid = C.stretch(18432n,36864n,512n,1024n,18944n,37888n,double.n18432(),{==},{==},{==})
  C.stretch(18944n,37888n,512n,1024n,19456n,38912n,mid,{==},{==},{==})

def double.n20480() -> {Nat.double(20480n) == 40960n : Nat}:
  mid = C.stretch(19456n,38912n,512n,1024n,19968n,39936n,double.n19456(),{==},{==},{==})
  C.stretch(19968n,39936n,512n,1024n,20480n,40960n,mid,{==},{==},{==})

def double.n21504() -> {Nat.double(21504n) == 43008n : Nat}:
  mid = C.stretch(20480n,40960n,512n,1024n,20992n,41984n,double.n20480(),{==},{==},{==})
  C.stretch(20992n,41984n,512n,1024n,21504n,43008n,mid,{==},{==},{==})

def double.n22528() -> {Nat.double(22528n) == 45056n : Nat}:
  mid = C.stretch(21504n,43008n,512n,1024n,22016n,44032n,double.n21504(),{==},{==},{==})
  C.stretch(22016n,44032n,512n,1024n,22528n,45056n,mid,{==},{==},{==})

def double.n23552() -> {Nat.double(23552n) == 47104n : Nat}:
  mid = C.stretch(22528n,45056n,512n,1024n,23040n,46080n,double.n22528(),{==},{==},{==})
  C.stretch(23040n,46080n,512n,1024n,23552n,47104n,mid,{==},{==},{==})

def double.n24576() -> {Nat.double(24576n) == 49152n : Nat}:
  mid = C.stretch(23552n,47104n,512n,1024n,24064n,48128n,double.n23552(),{==},{==},{==})
  C.stretch(24064n,48128n,512n,1024n,24576n,49152n,mid,{==},{==},{==})

def double.n25600() -> {Nat.double(25600n) == 51200n : Nat}:
  mid = C.stretch(24576n,49152n,512n,1024n,25088n,50176n,double.n24576(),{==},{==},{==})
  C.stretch(25088n,50176n,512n,1024n,25600n,51200n,mid,{==},{==},{==})

def double.n26624() -> {Nat.double(26624n) == 53248n : Nat}:
  mid = C.stretch(25600n,51200n,512n,1024n,26112n,52224n,double.n25600(),{==},{==},{==})
  C.stretch(26112n,52224n,512n,1024n,26624n,53248n,mid,{==},{==},{==})

def double.n27648() -> {Nat.double(27648n) == 55296n : Nat}:
  mid = C.stretch(26624n,53248n,512n,1024n,27136n,54272n,double.n26624(),{==},{==},{==})
  C.stretch(27136n,54272n,512n,1024n,27648n,55296n,mid,{==},{==},{==})

def double.n28672() -> {Nat.double(28672n) == 57344n : Nat}:
  mid = C.stretch(27648n,55296n,512n,1024n,28160n,56320n,double.n27648(),{==},{==},{==})
  C.stretch(28160n,56320n,512n,1024n,28672n,57344n,mid,{==},{==},{==})

def double.n29696() -> {Nat.double(29696n) == 59392n : Nat}:
  mid = C.stretch(28672n,57344n,512n,1024n,29184n,58368n,double.n28672(),{==},{==},{==})
  C.stretch(29184n,58368n,512n,1024n,29696n,59392n,mid,{==},{==},{==})

def double.n30720() -> {Nat.double(30720n) == 61440n : Nat}:
  mid = C.stretch(29696n,59392n,512n,1024n,30208n,60416n,double.n29696(),{==},{==},{==})
  C.stretch(30208n,60416n,512n,1024n,30720n,61440n,mid,{==},{==},{==})

def double.n31744() -> {Nat.double(31744n) == 63488n : Nat}:
  mid = C.stretch(30720n,61440n,512n,1024n,31232n,62464n,double.n30720(),{==},{==},{==})
  C.stretch(31232n,62464n,512n,1024n,31744n,63488n,mid,{==},{==},{==})

def double.n32768() -> {Nat.double(32768n) == 65536n : Nat}:
  mid = C.stretch(31744n,63488n,512n,1024n,32256n,64512n,double.n31744(),{==},{==},{==})
  C.stretch(32256n,64512n,512n,1024n,32768n,65536n,mid,{==},{==},{==})

def double.n33792() -> {Nat.double(33792n) == 67584n : Nat}:
  mid = C.stretch(32768n,65536n,512n,1024n,33280n,66560n,double.n32768(),{==},{==},{==})
  C.stretch(33280n,66560n,512n,1024n,33792n,67584n,mid,{==},{==},{==})

def double.n34816() -> {Nat.double(34816n) == 69632n : Nat}:
  mid = C.stretch(33792n,67584n,512n,1024n,34304n,68608n,double.n33792(),{==},{==},{==})
  C.stretch(34304n,68608n,512n,1024n,34816n,69632n,mid,{==},{==},{==})

def double.n35840() -> {Nat.double(35840n) == 71680n : Nat}:
  mid = C.stretch(34816n,69632n,512n,1024n,35328n,70656n,double.n34816(),{==},{==},{==})
  C.stretch(35328n,70656n,512n,1024n,35840n,71680n,mid,{==},{==},{==})

def double.n36864() -> {Nat.double(36864n) == 73728n : Nat}:
  mid = C.stretch(35840n,71680n,512n,1024n,36352n,72704n,double.n35840(),{==},{==},{==})
  C.stretch(36352n,72704n,512n,1024n,36864n,73728n,mid,{==},{==},{==})

def double.n37888() -> {Nat.double(37888n) == 75776n : Nat}:
  mid = C.stretch(36864n,73728n,512n,1024n,37376n,74752n,double.n36864(),{==},{==},{==})
  C.stretch(37376n,74752n,512n,1024n,37888n,75776n,mid,{==},{==},{==})

def double.n38912() -> {Nat.double(38912n) == 77824n : Nat}:
  mid = C.stretch(37888n,75776n,512n,1024n,38400n,76800n,double.n37888(),{==},{==},{==})
  C.stretch(38400n,76800n,512n,1024n,38912n,77824n,mid,{==},{==},{==})

def double.n39936() -> {Nat.double(39936n) == 79872n : Nat}:
  mid = C.stretch(38912n,77824n,512n,1024n,39424n,78848n,double.n38912(),{==},{==},{==})
  C.stretch(39424n,78848n,512n,1024n,39936n,79872n,mid,{==},{==},{==})

def double.n40960() -> {Nat.double(40960n) == 81920n : Nat}:
  mid = C.stretch(39936n,79872n,512n,1024n,40448n,80896n,double.n39936(),{==},{==},{==})
  C.stretch(40448n,80896n,512n,1024n,40960n,81920n,mid,{==},{==},{==})

def double.n41984() -> {Nat.double(41984n) == 83968n : Nat}:
  mid = C.stretch(40960n,81920n,512n,1024n,41472n,82944n,double.n40960(),{==},{==},{==})
  C.stretch(41472n,82944n,512n,1024n,41984n,83968n,mid,{==},{==},{==})

def double.n43008() -> {Nat.double(43008n) == 86016n : Nat}:
  mid = C.stretch(41984n,83968n,512n,1024n,42496n,84992n,double.n41984(),{==},{==},{==})
  C.stretch(42496n,84992n,512n,1024n,43008n,86016n,mid,{==},{==},{==})

def double.n44032() -> {Nat.double(44032n) == 88064n : Nat}:
  mid = C.stretch(43008n,86016n,512n,1024n,43520n,87040n,double.n43008(),{==},{==},{==})
  C.stretch(43520n,87040n,512n,1024n,44032n,88064n,mid,{==},{==},{==})

def double.n45056() -> {Nat.double(45056n) == 90112n : Nat}:
  mid = C.stretch(44032n,88064n,512n,1024n,44544n,89088n,double.n44032(),{==},{==},{==})
  C.stretch(44544n,89088n,512n,1024n,45056n,90112n,mid,{==},{==},{==})

def double.n46080() -> {Nat.double(46080n) == 92160n : Nat}:
  mid = C.stretch(45056n,90112n,512n,1024n,45568n,91136n,double.n45056(),{==},{==},{==})
  C.stretch(45568n,91136n,512n,1024n,46080n,92160n,mid,{==},{==},{==})

def double.n47104() -> {Nat.double(47104n) == 94208n : Nat}:
  mid = C.stretch(46080n,92160n,512n,1024n,46592n,93184n,double.n46080(),{==},{==},{==})
  C.stretch(46592n,93184n,512n,1024n,47104n,94208n,mid,{==},{==},{==})

def double.n48128() -> {Nat.double(48128n) == 96256n : Nat}:
  mid = C.stretch(47104n,94208n,512n,1024n,47616n,95232n,double.n47104(),{==},{==},{==})
  C.stretch(47616n,95232n,512n,1024n,48128n,96256n,mid,{==},{==},{==})

def double.n49152() -> {Nat.double(49152n) == 98304n : Nat}:
  mid = C.stretch(48128n,96256n,512n,1024n,48640n,97280n,double.n48128(),{==},{==},{==})
  C.stretch(48640n,97280n,512n,1024n,49152n,98304n,mid,{==},{==},{==})

def double.n50176() -> {Nat.double(50176n) == 100352n : Nat}:
  mid = C.stretch(49152n,98304n,512n,1024n,49664n,99328n,double.n49152(),{==},{==},{==})
  C.stretch(49664n,99328n,512n,1024n,50176n,100352n,mid,{==},{==},{==})

def double.n51200() -> {Nat.double(51200n) == 102400n : Nat}:
  mid = C.stretch(50176n,100352n,512n,1024n,50688n,101376n,double.n50176(),{==},{==},{==})
  C.stretch(50688n,101376n,512n,1024n,51200n,102400n,mid,{==},{==},{==})

def double.n52224() -> {Nat.double(52224n) == 104448n : Nat}:
  mid = C.stretch(51200n,102400n,512n,1024n,51712n,103424n,double.n51200(),{==},{==},{==})
  C.stretch(51712n,103424n,512n,1024n,52224n,104448n,mid,{==},{==},{==})

def double.n53248() -> {Nat.double(53248n) == 106496n : Nat}:
  mid = C.stretch(52224n,104448n,512n,1024n,52736n,105472n,double.n52224(),{==},{==},{==})
  C.stretch(52736n,105472n,512n,1024n,53248n,106496n,mid,{==},{==},{==})

def double.n54272() -> {Nat.double(54272n) == 108544n : Nat}:
  mid = C.stretch(53248n,106496n,512n,1024n,53760n,107520n,double.n53248(),{==},{==},{==})
  C.stretch(53760n,107520n,512n,1024n,54272n,108544n,mid,{==},{==},{==})

def double.n55296() -> {Nat.double(55296n) == 110592n : Nat}:
  mid = C.stretch(54272n,108544n,512n,1024n,54784n,109568n,double.n54272(),{==},{==},{==})
  C.stretch(54784n,109568n,512n,1024n,55296n,110592n,mid,{==},{==},{==})

def double.n56320() -> {Nat.double(56320n) == 112640n : Nat}:
  mid = C.stretch(55296n,110592n,512n,1024n,55808n,111616n,double.n55296(),{==},{==},{==})
  C.stretch(55808n,111616n,512n,1024n,56320n,112640n,mid,{==},{==},{==})

def double.n57344() -> {Nat.double(57344n) == 114688n : Nat}:
  mid = C.stretch(56320n,112640n,512n,1024n,56832n,113664n,double.n56320(),{==},{==},{==})
  C.stretch(56832n,113664n,512n,1024n,57344n,114688n,mid,{==},{==},{==})

def double.n58368() -> {Nat.double(58368n) == 116736n : Nat}:
  mid = C.stretch(57344n,114688n,512n,1024n,57856n,115712n,double.n57344(),{==},{==},{==})
  C.stretch(57856n,115712n,512n,1024n,58368n,116736n,mid,{==},{==},{==})

def double.n59392() -> {Nat.double(59392n) == 118784n : Nat}:
  mid = C.stretch(58368n,116736n,512n,1024n,58880n,117760n,double.n58368(),{==},{==},{==})
  C.stretch(58880n,117760n,512n,1024n,59392n,118784n,mid,{==},{==},{==})

def double.n60416() -> {Nat.double(60416n) == 120832n : Nat}:
  mid = C.stretch(59392n,118784n,512n,1024n,59904n,119808n,double.n59392(),{==},{==},{==})
  C.stretch(59904n,119808n,512n,1024n,60416n,120832n,mid,{==},{==},{==})

def double.n61440() -> {Nat.double(61440n) == 122880n : Nat}:
  mid = C.stretch(60416n,120832n,512n,1024n,60928n,121856n,double.n60416(),{==},{==},{==})
  C.stretch(60928n,121856n,512n,1024n,61440n,122880n,mid,{==},{==},{==})

def double.n62464() -> {Nat.double(62464n) == 124928n : Nat}:
  mid = C.stretch(61440n,122880n,512n,1024n,61952n,123904n,double.n61440(),{==},{==},{==})
  C.stretch(61952n,123904n,512n,1024n,62464n,124928n,mid,{==},{==},{==})

def double.n63488() -> {Nat.double(63488n) == 126976n : Nat}:
  mid = C.stretch(62464n,124928n,512n,1024n,62976n,125952n,double.n62464(),{==},{==},{==})
  C.stretch(62976n,125952n,512n,1024n,63488n,126976n,mid,{==},{==},{==})

def double.n64512() -> {Nat.double(64512n) == 129024n : Nat}:
  mid = C.stretch(63488n,126976n,512n,1024n,64000n,128000n,double.n63488(),{==},{==},{==})
  C.stretch(64000n,128000n,512n,1024n,64512n,129024n,mid,{==},{==},{==})

def double.n65536() -> {Nat.double(65536n) == 131072n : Nat}:
  mid = C.stretch(64512n,129024n,512n,1024n,65024n,130048n,double.n64512(),{==},{==},{==})
  C.stretch(65024n,130048n,512n,1024n,65536n,131072n,mid,{==},{==},{==})

def double.n66560() -> {Nat.double(66560n) == 133120n : Nat}:
  mid = C.stretch(65536n,131072n,512n,1024n,66048n,132096n,double.n65536(),{==},{==},{==})
  C.stretch(66048n,132096n,512n,1024n,66560n,133120n,mid,{==},{==},{==})

def double.n67584() -> {Nat.double(67584n) == 135168n : Nat}:
  mid = C.stretch(66560n,133120n,512n,1024n,67072n,134144n,double.n66560(),{==},{==},{==})
  C.stretch(67072n,134144n,512n,1024n,67584n,135168n,mid,{==},{==},{==})

def double.n68608() -> {Nat.double(68608n) == 137216n : Nat}:
  mid = C.stretch(67584n,135168n,512n,1024n,68096n,136192n,double.n67584(),{==},{==},{==})
  C.stretch(68096n,136192n,512n,1024n,68608n,137216n,mid,{==},{==},{==})

def double.n69632() -> {Nat.double(69632n) == 139264n : Nat}:
  mid = C.stretch(68608n,137216n,512n,1024n,69120n,138240n,double.n68608(),{==},{==},{==})
  C.stretch(69120n,138240n,512n,1024n,69632n,139264n,mid,{==},{==},{==})

def double.n70656() -> {Nat.double(70656n) == 141312n : Nat}:
  mid = C.stretch(69632n,139264n,512n,1024n,70144n,140288n,double.n69632(),{==},{==},{==})
  C.stretch(70144n,140288n,512n,1024n,70656n,141312n,mid,{==},{==},{==})

def double.n71680() -> {Nat.double(71680n) == 143360n : Nat}:
  mid = C.stretch(70656n,141312n,512n,1024n,71168n,142336n,double.n70656(),{==},{==},{==})
  C.stretch(71168n,142336n,512n,1024n,71680n,143360n,mid,{==},{==},{==})

def double.n72704() -> {Nat.double(72704n) == 145408n : Nat}:
  mid = C.stretch(71680n,143360n,512n,1024n,72192n,144384n,double.n71680(),{==},{==},{==})
  C.stretch(72192n,144384n,512n,1024n,72704n,145408n,mid,{==},{==},{==})

def double.n1140() -> {Nat.double(1140n) == 2280n : Nat}:
  C.stretch(1024n,2048n,116n,232n,1140n,2280n,double.n1024(),{==},{==},{==})

def double.n1141() -> {Nat.double(1141n) == 2282n : Nat}:
  C.stretch(1024n,2048n,117n,234n,1141n,2282n,double.n1024(),{==},{==},{==})

def double.n2281() -> {Nat.double(2281n) == 4562n : Nat}:
  C.stretch(2048n,4096n,233n,466n,2281n,4562n,double.n2048(),{==},{==},{==})

def double.n2282() -> {Nat.double(2282n) == 4564n : Nat}:
  C.stretch(2048n,4096n,234n,468n,2282n,4564n,double.n2048(),{==},{==},{==})

def double.n4383() -> {Nat.double(4383n) == 8766n : Nat}:
  C.stretch(4096n,8192n,287n,574n,4383n,8766n,double.n4096(),{==},{==},{==})

def double.n4563() -> {Nat.double(4563n) == 9126n : Nat}:
  C.stretch(4096n,8192n,467n,934n,4563n,9126n,double.n4096(),{==},{==},{==})

def double.n4565() -> {Nat.double(4565n) == 9130n : Nat}:
  C.stretch(4096n,8192n,469n,938n,4565n,9130n,double.n4096(),{==},{==},{==})

def double.n8766() -> {Nat.double(8766n) == 17532n : Nat}:
  mid = C.stretch(8192n,16384n,512n,1024n,8704n,17408n,double.n8192(),{==},{==},{==})
  C.stretch(8704n,17408n,62n,124n,8766n,17532n,mid,{==},{==},{==})

def double.n9127() -> {Nat.double(9127n) == 18254n : Nat}:
  mid = C.stretch(8192n,16384n,512n,1024n,8704n,17408n,double.n8192(),{==},{==},{==})
  C.stretch(8704n,17408n,423n,846n,9127n,18254n,mid,{==},{==},{==})

def double.n9131() -> {Nat.double(9131n) == 18262n : Nat}:
  mid = C.stretch(8192n,16384n,512n,1024n,8704n,17408n,double.n8192(),{==},{==},{==})
  C.stretch(8704n,17408n,427n,854n,9131n,18262n,mid,{==},{==},{==})

def double.n17532() -> {Nat.double(17532n) == 35064n : Nat}:
  C.stretch(17408n,34816n,124n,248n,17532n,35064n,double.n17408(),{==},{==},{==})

def double.n18254() -> {Nat.double(18254n) == 36508n : Nat}:
  mid = C.stretch(17408n,34816n,512n,1024n,17920n,35840n,double.n17408(),{==},{==},{==})
  C.stretch(17920n,35840n,334n,668n,18254n,36508n,mid,{==},{==},{==})

def double.n18262() -> {Nat.double(18262n) == 36524n : Nat}:
  mid = C.stretch(17408n,34816n,512n,1024n,17920n,35840n,double.n17408(),{==},{==},{==})
  C.stretch(17920n,35840n,342n,684n,18262n,36524n,mid,{==},{==},{==})

def double.n36509() -> {Nat.double(36509n) == 73018n : Nat}:
  mid = C.stretch(35840n,71680n,512n,1024n,36352n,72704n,double.n35840(),{==},{==},{==})
  C.stretch(36352n,72704n,157n,314n,36509n,73018n,mid,{==},{==},{==})

def double.n36524() -> {Nat.double(36524n) == 73048n : Nat}:
  mid = C.stretch(35840n,71680n,512n,1024n,36352n,72704n,double.n35840(),{==},{==},{==})
  C.stretch(36352n,72704n,172n,344n,36524n,73048n,mid,{==},{==},{==})

def double.n73018() -> {Nat.double(73018n) == 146036n : Nat}:
  C.stretch(72704n,145408n,314n,628n,73018n,146036n,double.n72704(),{==},{==},{==})

def double.n73048() -> {Nat.double(73048n) == 146096n : Nat}:
  C.stretch(72704n,145408n,344n,688n,73048n,146096n,double.n72704(),{==},{==},{==})

def word.n36524() -> {U32.to_nat(36524) == 36524n : Nat}:
  +w0 : Word(16n) = Word.zero(16n)
  +e0 = L.word_zero_nat(16n)
  +w1 : Word(17n) = WCon{True{},w0}
  +e1 : {Word.to_nat(17n,w1) == 1n : Nat} = C.odd(16n,w0,0n,0n,e0,{==})
  +w2 : Word(18n) = WCon{False{},w1}
  +e2 : {Word.to_nat(18n,w2) == 2n : Nat} = C.even(17n,w1,1n,2n,e1,{==})
  +w3 : Word(19n) = WCon{False{},w2}
  +e3 : {Word.to_nat(19n,w3) == 4n : Nat} = C.even(18n,w2,2n,4n,e2,{==})
  +w4 : Word(20n) = WCon{False{},w3}
  +e4 : {Word.to_nat(20n,w4) == 8n : Nat} = C.even(19n,w3,4n,8n,e3,{==})
  +w5 : Word(21n) = WCon{True{},w4}
  +e5 : {Word.to_nat(21n,w5) == 17n : Nat} = C.odd(20n,w4,8n,16n,e4,{==})
  +w6 : Word(22n) = WCon{True{},w5}
  +e6 : {Word.to_nat(22n,w6) == 35n : Nat} = C.odd(21n,w5,17n,34n,e5,{==})
  +w7 : Word(23n) = WCon{True{},w6}
  +e7 : {Word.to_nat(23n,w7) == 71n : Nat} = C.odd(22n,w6,35n,70n,e6,{==})
  +w8 : Word(24n) = WCon{False{},w7}
  +e8 : {Word.to_nat(24n,w8) == 142n : Nat} = C.even(23n,w7,71n,142n,e7,{==})
  +w9 : Word(25n) = WCon{True{},w8}
  +e9 : {Word.to_nat(25n,w9) == 285n : Nat} = C.odd(24n,w8,142n,284n,e8,{==})
  +w10 : Word(26n) = WCon{False{},w9}
  +e10 : {Word.to_nat(26n,w10) == 570n : Nat} = C.even(25n,w9,285n,570n,e9,{==})
  +w11 : Word(27n) = WCon{True{},w10}
  +e11 : {Word.to_nat(27n,w11) == 1141n : Nat} = C.odd(26n,w10,570n,1140n,e10,{==})
  +w12 : Word(28n) = WCon{False{},w11}
  +e12 : {Word.to_nat(28n,w12) == 2282n : Nat} = C.even(27n,w11,1141n,2282n,e11,double.n1141())
  +w13 : Word(29n) = WCon{True{},w12}
  +e13 : {Word.to_nat(29n,w13) == 4565n : Nat} = C.odd(28n,w12,2282n,4564n,e12,double.n2282())
  +w14 : Word(30n) = WCon{True{},w13}
  +e14 : {Word.to_nat(30n,w14) == 9131n : Nat} = C.odd(29n,w13,4565n,9130n,e13,double.n4565())
  +w15 : Word(31n) = WCon{False{},w14}
  +e15 : {Word.to_nat(31n,w15) == 18262n : Nat} = C.even(30n,w14,9131n,18262n,e14,double.n9131())
  +w16 : Word(32n) = WCon{False{},w15}
  +e16 : {Word.to_nat(32n,w16) == 36524n : Nat} = C.even(31n,w15,18262n,36524n,e15,double.n18262())
  C.value(36524,w16,36524n,{==},e16)

def word.n146037() -> {U32.to_nat(146037) == 146037n : Nat}:
  +w0 : Word(14n) = Word.zero(14n)
  +e0 = L.word_zero_nat(14n)
  +w1 : Word(15n) = WCon{True{},w0}
  +e1 : {Word.to_nat(15n,w1) == 1n : Nat} = C.odd(14n,w0,0n,0n,e0,{==})
  +w2 : Word(16n) = WCon{False{},w1}
  +e2 : {Word.to_nat(16n,w2) == 2n : Nat} = C.even(15n,w1,1n,2n,e1,{==})
  +w3 : Word(17n) = WCon{False{},w2}
  +e3 : {Word.to_nat(17n,w3) == 4n : Nat} = C.even(16n,w2,2n,4n,e2,{==})
  +w4 : Word(18n) = WCon{False{},w3}
  +e4 : {Word.to_nat(18n,w4) == 8n : Nat} = C.even(17n,w3,4n,8n,e3,{==})
  +w5 : Word(19n) = WCon{True{},w4}
  +e5 : {Word.to_nat(19n,w5) == 17n : Nat} = C.odd(18n,w4,8n,16n,e4,{==})
  +w6 : Word(20n) = WCon{True{},w5}
  +e6 : {Word.to_nat(20n,w6) == 35n : Nat} = C.odd(19n,w5,17n,34n,e5,{==})
  +w7 : Word(21n) = WCon{True{},w6}
  +e7 : {Word.to_nat(21n,w7) == 71n : Nat} = C.odd(20n,w6,35n,70n,e6,{==})
  +w8 : Word(22n) = WCon{False{},w7}
  +e8 : {Word.to_nat(22n,w8) == 142n : Nat} = C.even(21n,w7,71n,142n,e7,{==})
  +w9 : Word(23n) = WCon{True{},w8}
  +e9 : {Word.to_nat(23n,w9) == 285n : Nat} = C.odd(22n,w8,142n,284n,e8,{==})
  +w10 : Word(24n) = WCon{False{},w9}
  +e10 : {Word.to_nat(24n,w10) == 570n : Nat} = C.even(23n,w9,285n,570n,e9,{==})
  +w11 : Word(25n) = WCon{False{},w10}
  +e11 : {Word.to_nat(25n,w11) == 1140n : Nat} = C.even(24n,w10,570n,1140n,e10,{==})
  +w12 : Word(26n) = WCon{True{},w11}
  +e12 : {Word.to_nat(26n,w12) == 2281n : Nat} = C.odd(25n,w11,1140n,2280n,e11,double.n1140())
  +w13 : Word(27n) = WCon{True{},w12}
  +e13 : {Word.to_nat(27n,w13) == 4563n : Nat} = C.odd(26n,w12,2281n,4562n,e12,double.n2281())
  +w14 : Word(28n) = WCon{True{},w13}
  +e14 : {Word.to_nat(28n,w14) == 9127n : Nat} = C.odd(27n,w13,4563n,9126n,e13,double.n4563())
  +w15 : Word(29n) = WCon{False{},w14}
  +e15 : {Word.to_nat(29n,w15) == 18254n : Nat} = C.even(28n,w14,9127n,18254n,e14,double.n9127())
  +w16 : Word(30n) = WCon{True{},w15}
  +e16 : {Word.to_nat(30n,w16) == 36509n : Nat} = C.odd(29n,w15,18254n,36508n,e15,double.n18254())
  +w17 : Word(31n) = WCon{False{},w16}
  +e17 : {Word.to_nat(31n,w17) == 73018n : Nat} = C.even(30n,w16,36509n,73018n,e16,double.n36509())
  +w18 : Word(32n) = WCon{True{},w17}
  +e18 : {Word.to_nat(32n,w18) == 146037n : Nat} = C.odd(31n,w17,73018n,146036n,e17,double.n73018())
  C.value(146037,w18,146037n,{==},e18)

def word.n146096() -> {U32.to_nat(146096) == 146096n : Nat}:
  +w0 : Word(14n) = Word.zero(14n)
  +e0 = L.word_zero_nat(14n)
  +w1 : Word(15n) = WCon{True{},w0}
  +e1 : {Word.to_nat(15n,w1) == 1n : Nat} = C.odd(14n,w0,0n,0n,e0,{==})
  +w2 : Word(16n) = WCon{False{},w1}
  +e2 : {Word.to_nat(16n,w2) == 2n : Nat} = C.even(15n,w1,1n,2n,e1,{==})
  +w3 : Word(17n) = WCon{False{},w2}
  +e3 : {Word.to_nat(17n,w3) == 4n : Nat} = C.even(16n,w2,2n,4n,e2,{==})
  +w4 : Word(18n) = WCon{False{},w3}
  +e4 : {Word.to_nat(18n,w4) == 8n : Nat} = C.even(17n,w3,4n,8n,e3,{==})
  +w5 : Word(19n) = WCon{True{},w4}
  +e5 : {Word.to_nat(19n,w5) == 17n : Nat} = C.odd(18n,w4,8n,16n,e4,{==})
  +w6 : Word(20n) = WCon{True{},w5}
  +e6 : {Word.to_nat(20n,w6) == 35n : Nat} = C.odd(19n,w5,17n,34n,e5,{==})
  +w7 : Word(21n) = WCon{True{},w6}
  +e7 : {Word.to_nat(21n,w7) == 71n : Nat} = C.odd(20n,w6,35n,70n,e6,{==})
  +w8 : Word(22n) = WCon{False{},w7}
  +e8 : {Word.to_nat(22n,w8) == 142n : Nat} = C.even(21n,w7,71n,142n,e7,{==})
  +w9 : Word(23n) = WCon{True{},w8}
  +e9 : {Word.to_nat(23n,w9) == 285n : Nat} = C.odd(22n,w8,142n,284n,e8,{==})
  +w10 : Word(24n) = WCon{False{},w9}
  +e10 : {Word.to_nat(24n,w10) == 570n : Nat} = C.even(23n,w9,285n,570n,e9,{==})
  +w11 : Word(25n) = WCon{True{},w10}
  +e11 : {Word.to_nat(25n,w11) == 1141n : Nat} = C.odd(24n,w10,570n,1140n,e10,{==})
  +w12 : Word(26n) = WCon{False{},w11}
  +e12 : {Word.to_nat(26n,w12) == 2282n : Nat} = C.even(25n,w11,1141n,2282n,e11,double.n1141())
  +w13 : Word(27n) = WCon{True{},w12}
  +e13 : {Word.to_nat(27n,w13) == 4565n : Nat} = C.odd(26n,w12,2282n,4564n,e12,double.n2282())
  +w14 : Word(28n) = WCon{True{},w13}
  +e14 : {Word.to_nat(28n,w14) == 9131n : Nat} = C.odd(27n,w13,4565n,9130n,e13,double.n4565())
  +w15 : Word(29n) = WCon{False{},w14}
  +e15 : {Word.to_nat(29n,w15) == 18262n : Nat} = C.even(28n,w14,9131n,18262n,e14,double.n9131())
  +w16 : Word(30n) = WCon{False{},w15}
  +e16 : {Word.to_nat(30n,w16) == 36524n : Nat} = C.even(29n,w15,18262n,36524n,e15,double.n18262())
  +w17 : Word(31n) = WCon{False{},w16}
  +e17 : {Word.to_nat(31n,w17) == 73048n : Nat} = C.even(30n,w16,36524n,73048n,e16,double.n36524())
  +w18 : Word(32n) = WCon{False{},w17}
  +e18 : {Word.to_nat(32n,w18) == 146096n : Nat} = C.even(31n,w17,73048n,146096n,e17,double.n73048())
  C.value(146096,w18,146096n,{==},e18)

def word.n146097() -> {U32.to_nat(146097) == 146097n : Nat}:
  +w0 : Word(14n) = Word.zero(14n)
  +e0 = L.word_zero_nat(14n)
  +w1 : Word(15n) = WCon{True{},w0}
  +e1 : {Word.to_nat(15n,w1) == 1n : Nat} = C.odd(14n,w0,0n,0n,e0,{==})
  +w2 : Word(16n) = WCon{False{},w1}
  +e2 : {Word.to_nat(16n,w2) == 2n : Nat} = C.even(15n,w1,1n,2n,e1,{==})
  +w3 : Word(17n) = WCon{False{},w2}
  +e3 : {Word.to_nat(17n,w3) == 4n : Nat} = C.even(16n,w2,2n,4n,e2,{==})
  +w4 : Word(18n) = WCon{False{},w3}
  +e4 : {Word.to_nat(18n,w4) == 8n : Nat} = C.even(17n,w3,4n,8n,e3,{==})
  +w5 : Word(19n) = WCon{True{},w4}
  +e5 : {Word.to_nat(19n,w5) == 17n : Nat} = C.odd(18n,w4,8n,16n,e4,{==})
  +w6 : Word(20n) = WCon{True{},w5}
  +e6 : {Word.to_nat(20n,w6) == 35n : Nat} = C.odd(19n,w5,17n,34n,e5,{==})
  +w7 : Word(21n) = WCon{True{},w6}
  +e7 : {Word.to_nat(21n,w7) == 71n : Nat} = C.odd(20n,w6,35n,70n,e6,{==})
  +w8 : Word(22n) = WCon{False{},w7}
  +e8 : {Word.to_nat(22n,w8) == 142n : Nat} = C.even(21n,w7,71n,142n,e7,{==})
  +w9 : Word(23n) = WCon{True{},w8}
  +e9 : {Word.to_nat(23n,w9) == 285n : Nat} = C.odd(22n,w8,142n,284n,e8,{==})
  +w10 : Word(24n) = WCon{False{},w9}
  +e10 : {Word.to_nat(24n,w10) == 570n : Nat} = C.even(23n,w9,285n,570n,e9,{==})
  +w11 : Word(25n) = WCon{True{},w10}
  +e11 : {Word.to_nat(25n,w11) == 1141n : Nat} = C.odd(24n,w10,570n,1140n,e10,{==})
  +w12 : Word(26n) = WCon{False{},w11}
  +e12 : {Word.to_nat(26n,w12) == 2282n : Nat} = C.even(25n,w11,1141n,2282n,e11,double.n1141())
  +w13 : Word(27n) = WCon{True{},w12}
  +e13 : {Word.to_nat(27n,w13) == 4565n : Nat} = C.odd(26n,w12,2282n,4564n,e12,double.n2282())
  +w14 : Word(28n) = WCon{True{},w13}
  +e14 : {Word.to_nat(28n,w14) == 9131n : Nat} = C.odd(27n,w13,4565n,9130n,e13,double.n4565())
  +w15 : Word(29n) = WCon{False{},w14}
  +e15 : {Word.to_nat(29n,w15) == 18262n : Nat} = C.even(28n,w14,9131n,18262n,e14,double.n9131())
  +w16 : Word(30n) = WCon{False{},w15}
  +e16 : {Word.to_nat(30n,w16) == 36524n : Nat} = C.even(29n,w15,18262n,36524n,e15,double.n18262())
  +w17 : Word(31n) = WCon{False{},w16}
  +e17 : {Word.to_nat(31n,w17) == 73048n : Nat} = C.even(30n,w16,36524n,73048n,e16,double.n36524())
  +w18 : Word(32n) = WCon{True{},w17}
  +e18 : {Word.to_nat(32n,w18) == 146097n : Nat} = C.odd(31n,w17,73048n,146096n,e17,double.n73048())
  C.value(146097,w18,146097n,{==},e18)

def double.n1461() -> {Nat.double(1461n) == 2922n : Nat}:
  C.stretch(1024n,2048n,437n,874n,1461n,2922n,double.n1024(),{==},{==},{==})

def triple(+a: Nat,+d: Nat,+t: Nat,e: {Nat.double(a) == d : Nat},h: {Nat.add(a,d) == t : Nat}) -> {Nat.mul(3n,a) == t : Nat}:
  +p = Nat.mul(2n,a)
  +eq = Equal.trans(Nat,p,Nat.double(a),d,N.double_eq_two_mul_sym(a),e)
  Equal.trans(Nat,Nat.add(a,p),Nat.add(a,d),t,Equal.cong(Nat,Nat,v => Nat.add(a,v),p,d,eq),h)

def times24.compose(+n: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,init: {Nat.mul(3n,n) == a : Nat},
  q1: {Nat.double(a) == b : Nat},q2: {Nat.double(b) == c : Nat},q3: {Nat.double(c) == d : Nat}) -> {Nat.mul(n,24n) == d : Nat}:
  +e1 : {Nat.mul(6n,n) == b : Nat} = twice(3n,n,a,b,init,q1)
  +e2 : {Nat.mul(12n,n) == c : Nat} = twice(6n,n,b,c,e1,q2)
  +e3 : {Nat.mul(24n,n) == d : Nat} = twice(12n,n,c,d,e2,q3)
  Equal.trans(Nat,Nat.mul(n,24n),Nat.mul(24n,n),d,N.mul_comm(n,24n),e3)

def times24() -> {Nat.mul(1461n,24n) == 35064n : Nat}:
  times24.compose(1461n,4383n,8766n,17532n,35064n,triple(1461n,2922n,4383n,double.n1461(),{==}),
    double.n4383(),double.n8766(),double.n17532())

def translated(+a: Nat,+b: Nat,+d: Nat,e: {a == b : Nat}) -> {Nat.add(a,d) == Nat.add(d,b) : Nat}:
  Equal.trans(Nat,Nat.add(a,d),Nat.add(b,d),Nat.add(d,b),
    Equal.cong(Nat,Nat,v => Nat.add(v,d),a,b,e),N.add_comm(b,d))

def from24(+delta: Nat,a: {Nat.mul(1461n,24n) == 35064n : Nat}) ->
  {Nat.add(Nat.mul(1461n,24n),delta) == Nat.add(delta,35064n) : Nat}:
  translated(Nat.mul(1461n,24n),35064n,delta,a)

def times4(+n: Nat,+two: Nat,+four: Nat,a: {Nat.double(n) == two : Nat},b: {Nat.double(two) == four : Nat}) -> {Nat.mul(n,4n) == four : Nat}:
  +e = twice(1n,n,n,two,N.one_mul(n),a)
  Equal.trans(Nat,Nat.mul(n,4n),Nat.mul(4n,n),four,N.mul_comm(n,4n),twice(2n,n,two,four,e,b))

def end() -> {Nat.mul(36524n,4n) == 146096n : Nat}:
  times4(36524n,73048n,146096n,double.n36524(),double.n73048())

def scale(+base: Nat,+prior: Nat,+out: Nat,e: {Nat.add(Nat.mul(base,24n),base) == prior : Nat},f: {prior == out : Nat}) ->
  {Nat.mul(base,25n) == out : Nat}:
  Equal.trans(Nat,Nat.mul(base,25n),Nat.add(Nat.mul(base,24n),base),out,N.mul_succ(base,24n),
    Equal.trans(Nat,Nat.add(Nat.mul(base,24n),base),prior,out,e,f))

def offset.closed(+p: Nat,+d: Nat,+q: Nat,+out: Nat,e: {Nat.add(p,d) == q : Nat},f: {q == out : Nat}) ->
  {Nat.add(p,d) == out : Nat}:
  Equal.trans(Nat,Nat.add(p,d),q,out,e,f)

def constants() -> E.Constants:
  E.Constants{scale(1461n,Nat.add(1461n,35064n),36525n,from24(1461n,times24()),{==}),
    offset.closed(Nat.mul(1461n,24n),1460n,Nat.add(1460n,35064n),36524n,from24(1460n,times24()),{==}),end()}

def twice1200() -> {Nat.double(1200n) == 2400n : Nat}:
  C.stretch(1024n,2048n,176n,352n,1200n,2400n,double.n1024(),{==},{==},{==})

def twice2400() -> {Nat.double(2400n) == 4800n : Nat}:
  C.stretch(2048n,4096n,352n,704n,2400n,4800n,double.n2048(),{==},{==},{==})

def twice4800() -> {Nat.double(4800n) == 9600n : Nat}:
  mid = C.stretch(4096n,8192n,512n,1024n,4608n,9216n,double.n4096(),{==},{==},{==})
  C.stretch(4608n,9216n,192n,384n,4800n,9600n,mid,{==},{==},{==})

def times400() -> {Nat.mul(400n,25n) == 10000n : Nat}:
  +e = times24.compose(400n,1200n,2400n,4800n,9600n,{==},twice1200(),twice2400(),twice4800())
  scale(400n,Nat.add(400n,9600n),10000n,translated(Nat.mul(400n,24n),9600n,400n,e),{==})

def next_factor(+b: Nat,+q: Nat,+a: Nat,+out: Nat,e: {Nat.mul(b,q) == a : Nat},f: {Nat.add(b,a) == out : Nat}) ->
  {Nat.mul(1n+q,b) == out : Nat}:
  Equal.trans(Nat,Nat.mul(1n+q,b),Nat.mul(b,1n+q),out,N.mul_comm(1n+q,b),
    Equal.trans(Nat,Nat.mul(b,1n+q),Nat.add(Nat.mul(b,q),b),out,N.mul_succ(b,q),
      Equal.trans(Nat,Nat.add(Nat.mul(b,q),b),Nat.add(b,a),out,translated(Nat.mul(b,q),a,b,e),f)))

def era_capacity() -> {Nat.mul(26n,400n) == 10400n : Nat}:
  next_factor(400n,25n,10000n,10400n,times400(),{==})
