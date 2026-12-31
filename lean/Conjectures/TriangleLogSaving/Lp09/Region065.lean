import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9750 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000000,(leaf [35580361710])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x410c08a2c010060456268d6a0421e50c,(branchAt 357 (branchAt 153 (branchAt 50 (branchAt 40 (leaf [25564055896,157583862258,207537642]) (leaf [30021584037,100627424307,47071111317])) (branchAt 107 (leaf [6935153448,7985712976,13260884455]) (leaf [50840061413,28499329913,11854755775]))) (branchAt 185 (branchAt 170 (leaf [12864508529,111734804000,180251861016]) (leaf [207223915976,49801630131,118297051576])) (branchAt 327 (leaf [59059564197,9709909851,12767294566]) (leaf [17489349765,73489316588,40232938770])))) (branchAt 777 (branchAt 570 (branchAt 414 (leaf [81803121051,18844798233,13261278993]) (leaf [12710467438,92071465862,264063587003])) (branchAt 582 (leaf [9769419799,19121964525,292611297912]) (leaf [9284817136,48241495946,160260731684]))) (branchAt 876 (branchAt 836 (leaf [56923585782,10033311672,9873330682,19980276772]) (leaf [121096587873,7882106086])) (branchAt 1065 (leaf [10747421893,98267856800,42390991221]) (leaf [68342890148,11807778138,27196953090,68390083619])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09750 : Verified 9750 9775 :=
  of_run (data := cuts9750) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9775 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000402000000100080000,(branchAt 451 (leaf [323061708385,35718831296]) (leaf [202146367689,12383684956,248766180362]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10100042000000000000008,(branchAt 188 (leaf [8954929104,111074112802]) (leaf [186310816779,31745828704,37778977121]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09775 : Verified 9775 9800 :=
  of_run (data := cuts9775) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9800 : List Cut := [
  (0x100100000000000000,(leaf [51217544450,15872199665])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000010002000000200,(branchAt 369 (leaf [25177411644,45640113484]) (leaf [31358300895,133679569285,17259443837]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x44000000040000000080800002000000,(branchAt 380 (leaf [7473123638,53085936391,10303857415]) (leaf [9797739340,212543158122,7529726950]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09800 : Verified 9800 9825 :=
  of_run (data := cuts9800) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9825 : List Cut := [
  (0x8001040000000040000000040001000,(branchAt 1372 (leaf [37345168350,88362234519,20103392283]) (leaf [97522933290,8193734231,76081425463]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000,(leaf [8624457225])),
  nil,
  nil,
  nil,
  nil,
  (0x40081000,(leaf [55177736525,56650559401,232182016669])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1001024030004408001000,(branchAt 415 (branchAt 62 (leaf [31821329833,48282351367]) (leaf [124664045969,205163524764,86245074292])) (branchAt 1195 (leaf [18769018515,8778823390]) (leaf [194134369827,98239929673,315785957950])))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09825 : Verified 9825 9850 :=
  of_run (data := cuts9825) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9850 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x603121030c81083914049d4b7b76224,(branchAt 340 (branchAt 145 (branchAt 76 (branchAt 23 (leaf [27539923774,211863681599,47326082063]) (leaf [7548575678,31531345704,6863049773,26907067433])) (branchAt 92 (leaf [9454491783,18042614802,31286307945]) (leaf [24337581209,7350323478,7957786591,87975711481]))) (branchAt 279 (branchAt 181 (leaf [275120990431,17080029427,68327434439]) (leaf [37794655016,39908613198,11911496471,27303489700])) (branchAt 297 (leaf [109403796641,17696719803,181620586749]) (leaf [19269575212,21176039215,163652519128])))) (branchAt 801 (branchAt 584 (branchAt 375 (leaf [95977975,150317262542,106157353522]) (leaf [13626169778,25271815155,82186962898,132260630938])) (branchAt 661 (leaf [36438894413,41393123393,33066876488]) (leaf [48034270705,14994292943,8222014833,36963859]))) (branchAt 1324 (branchAt 874 (leaf [19848552380,40899626709,12484016569]) (leaf [18826148676,28452154372,8948334677,169540648104])) (branchAt 1645 (leaf [236070130624,7325232344,10001903276]) (leaf [81557872301,279785771818,40581891236,164510973128])))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09850 : Verified 9850 9875 :=
  of_run (data := cuts9850) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9875 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000040000000c08000000000,(branchAt 359 (leaf [6934866000,63699515347]) (leaf [237098976813,101753494883,17919675202]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09875 : Verified 9875 9900 :=
  of_run (data := cuts9875) (by decide +kernel) (by decide +kernel)

theorem Region065 : Verified 9750 9900 :=
  (join (join band09750 (join band09775 band09800)) (join band09825 (join band09850 band09875)))

end LP09
